import PEqualNP.Defs
import PEqualNP.MetaComplexity.L32019
import PEqualNP.Outside.L_meta_24697
import PEqualNP.Outside.L_meta_6304
import PEqualNP.Outside.L_meta_29738

namespace PEqualNP.MetaComplexity.FourMissingPairs

open CircuitLowerBounds
open Represents (oneEach Represents RepSizeAtMost)
open MetaComplexity (Monotone2)

/-- Raw inputs outside the retained banks go to a wire beyond the whole new circuit.
Gate indices keep their offset from the end of the raw inputs. -/
private def wire (n m a b dead w : Nat) : Nat :=
  if w < n then (if w < a then w else dead)
  else if w < n + m then (if w - n < b then a + (w - n) else dead)
  else a + b + (w - (n + m))

private def rename (r : Nat → Nat) (g : Gate) : Gate := ⟨g.op, g.inputs.map r⟩

private def step (ws : List Bool) (g : Gate) : List Bool :=
  ws ++ [g.op.eval (g.inputs.map fun k => ws.getD k false)]

private theorem lengthInput {a b : Nat} (u : Fin a) (v : Fin b) : (oneEach u v).length = a + b := by
  simp [oneEach]

private theorem readInput {a b : Nat} (u : Fin a) (v : Fin b) (i : Nat) :
    (oneEach u v).getD i false = decide (i = u.val ∨ i = a + v.val) := by
  have hu := u.isLt
  have hv := v.isLt
  unfold oneEach
  by_cases hi : i < a
  · rw [List.getD_append _ _ _ _ (by simpa using hi)]
    simp [List.getD_eq_getElem?_getD, hi, Fin.ext_iff, show i ≠ a + v.val by omega]
  · rw [List.getD_append_right _ _ _ _ (by simp; omega), List.length_ofFn]
    by_cases hj : i - a < b
    · simp [List.getD_eq_getElem?_getD, hj, Fin.ext_iff, show i ≠ u.val by omega,
        show i - a = v.val ↔ i = a + v.val by omega]
    · rw [List.getD_eq_default _ _ (by simp; omega)]
      simp [show i ≠ u.val by omega, show i ≠ a + v.val by omega]

private theorem readPrefix {n m a b N : Nat} (ha : a ≤ n) (hb : b ≤ m)
    (u : Fin a) (v : Fin b) (tail : List Bool) (ht : tail.length ≤ N) (w : Nat) :
    (oneEach u v ++ tail).getD (wire n m a b (a + b + N) w) false =
    (oneEach (Fin.castLE ha u) (Fin.castLE hb v) ++ tail).getD w false := by
  have hu := u.isLt
  have hv := v.isLt
  by_cases raw : w < n + m
  · conv_rhs => rw [List.getD_append _ _ _ _ (by rwa [lengthInput]), readInput]
    simp only [Fin.val_castLE]
    by_cases left : w < n
    · by_cases kept : w < a
      · simp only [wire, if_pos left, if_pos kept]
        rw [List.getD_append _ _ _ _ (by rw [lengthInput]; omega), readInput]
        simp [show w ≠ a + v.val by omega, show w ≠ n + v.val by omega]
      · simp only [wire, if_pos left, if_neg kept]
        rw [List.getD_eq_default _ _ (by rw [List.length_append, lengthInput]; omega)]
        simp [show w ≠ u.val by omega, show w ≠ n + v.val by omega]
    · by_cases kept : w - n < b
      · simp only [wire, if_neg left, if_pos raw, if_pos kept]
        rw [List.getD_append _ _ _ _ (by rw [lengthInput]; omega), readInput]
        simp [show a + (w - n) ≠ u.val by omega, show w ≠ u.val by omega,
          show a + (w - n) = a + v.val ↔ w = n + v.val by omega] <;> omega
      · simp only [wire, if_neg left, if_pos raw, if_neg kept]
        rw [List.getD_eq_default _ _ (by rw [List.length_append, lengthInput]; omega)]
        simp [show w ≠ u.val by omega, show w ≠ n + v.val by omega]
  · simp only [wire, if_neg (show ¬ w < n by omega), if_neg raw]
    rw [List.getD_append_right _ _ _ _ (by rw [lengthInput]; omega),
      List.getD_append_right _ _ _ _ (by rw [lengthInput]; omega), lengthInput, lengthInput]
    congr 1
    omega

private theorem simulation {n m a b N : Nat} (ha : a ≤ n) (hb : b ≤ m)
    (u : Fin a) (v : Fin b) (gs : List Gate) (tail : List Bool) (h : tail.length + gs.length ≤ N) :
    let r := wire n m a b (a + b + N)
    ∃ out : List Bool, out.length ≤ N ∧
      (gs.map (rename r)).foldl step (oneEach u v ++ tail) = oneEach u v ++ out ∧
      gs.foldl step (oneEach (Fin.castLE ha u) (Fin.castLE hb v) ++ tail) =
        oneEach (Fin.castLE ha u) (Fin.castLE hb v) ++ out := by
  induction gs generalizing tail with
  | nil => exact ⟨tail, by simpa using h, rfl, rfl⟩
  | cons g rest ih =>
    let old := oneEach (Fin.castLE ha u) (Fin.castLE hb v) ++ tail
    let bit := g.op.eval (g.inputs.map fun k => old.getD k false)
    have ht : tail.length ≤ N := by omega
    have same : (rename (wire n m a b (a + b + N)) g).op.eval
        ((rename (wire n m a b (a + b + N)) g).inputs.map fun k =>
          (oneEach u v ++ tail).getD k false) = bit := by
      simp only [rename, List.map_map, Function.comp_def, readPrefix ha hb u v tail ht, bit, old]
    have bound : (tail ++ [bit]).length + rest.length ≤ N := by
      simp only [List.length_cons] at h
      simp; omega
    simpa only [List.map_cons, List.foldl_cons, step, same, List.append_assoc, bit, old]
      using ih (tail ++ [bit]) bound

/-- A prefix restriction keeps the gate list's operations and arities, including the NOT count. -/
private theorem restrictCircuit {n m a b : Nat} (ha : a ≤ n) (hb : b ≤ m)
    (A : Fin n → Fin m → Bool) (C : Circuit) (rep : Represents A C) :
    ∃ D : Circuit, D.size = C.size ∧
      (MetaComplexity.FanInTwo C → MetaComplexity.FanInTwo D) ∧
      (Monotone2 C → Monotone2 D) ∧ NotBracket.notCount D = NotBracket.notCount C ∧
      Represents (fun i j => A (Fin.castLE ha i) (Fin.castLE hb j)) D := by
  let r := wire n m a b (a + b + C.size)
  let D : Circuit := ⟨C.gates.map (rename r), r C.output⟩
  refine ⟨D, by simp [D, Circuit.size], ?_, ?_, ?_, ?_⟩
  · intro ops g hg
    obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hg
    simpa [rename] using ops f hf
  · intro mono g hg
    obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hg
    simpa [rename] using mono f hf
  · unfold NotBracket.notCount
    simp [D, List.filter_map, Function.comp_def, rename]
    congr 2
  · intro u v
    obtain ⟨out, len, hnew, hold⟩ :=
      simulation (N := C.size) ha hb u v C.gates [] (by simp [Circuit.size])
    simp only [List.append_nil] at hnew hold
    have val := rep (Fin.castLE ha u) (Fin.castLE hb v)
    change (C.gates.foldl step _).getD C.output false = _ at val
    change ((C.gates.map (rename r)).foldl step _).getD (r C.output) false = _
    rw [hnew, readPrefix ha hb u v out len, ← hold, val]

/-- Every pair except the four fixed holes is accepted, including all appended rows and columns. -/
private def fourMissing (u v : Nat) : Bool :=
  decide (¬ ((u = 3 ∧ (v = 2 ∨ v = 3)) ∨ (u = 1 ∧ v = 1) ∨ (u = 2 ∧ v = 3)))

/-- The first six gates recognize the four rejected pairs. The seventh negates that bit. -/
private def fourMissingCircuit (n m : Nat) : Circuit :=
  let N := n + m
  ⟨[⟨.or, [n + 2, n + 3]⟩, ⟨.and, [3, N]⟩, ⟨.and, [1, n + 1]⟩,
    ⟨.and, [2, n + 3]⟩, ⟨.or, [N + 1, N + 2]⟩, ⟨.or, [N + 4, N + 3]⟩,
    ⟨.not, [N + 5]⟩], N + 6⟩

private theorem fourMissingSeven {n m : Nat} (hn : 4 ≤ n) (hm : 4 ≤ m) :
    let C := fourMissingCircuit n m
    MetaComplexity.FanInTwo C ∧ C.size = 7 ∧ NotBracket.notCount C = 1 ∧
      Represents (fun (u : Fin n) (v : Fin m) => fourMissing u.val v.val) C := by
  refine ⟨?_, rfl, ?_, ?_⟩
  · simp [MetaComplexity.FanInTwo, fourMissingCircuit]
  · rfl
  · intro u v
    let x := oneEach u v
    have len : x.length = n + m := lengthInput u v
    have row (i : Nat) (hi : i < n) : x.getD i false = decide (i = u.val) := by
      rw [readInput]
      simp [show i ≠ n + v.val by omega]
    have col (j : Nat) (hj : j < m) : x.getD (n + j) false = decide (j = v.val) := by
      rw [readInput]
      have hu := u.isLt
      simp [show n + j ≠ u.val by omega]
    have raw (w : List Bool) (i : Nat) (hi : i < n + m) :
        (x ++ w).getD i false = x.getD i false :=
      List.getD_append _ _ _ _ (by omega)
    have gate (w : List Bool) (j : Nat) :
        (x ++ w).getD (n + m + j) false = w.getD j false := by
      rw [List.getD_append_right _ _ _ _ (by omega), len]
      congr 1
      omega
    have first (w : List Bool) : (x ++ w).getD (n + m) false = w.getD 0 false := gate w 0
    change ((fourMissingCircuit n m).wires x).getD (n + m + 6) false = _
    simp (disch := omega) only [fourMissingCircuit, Circuit.wires, GateOp.eval, List.foldl_cons,
      List.foldl_nil, List.map_cons, List.map_nil, List.any_cons, List.any_nil, List.all_cons,
      List.all_nil, List.headD_cons, id_eq, Bool.or_false, Bool.and_true, List.append_assoc,
      List.cons_append, List.nil_append, gate, first, raw, row, col]
    simp [fourMissing, eq_comm, Bool.and_assoc]

private theorem fourMissingNoSix {n m : Nat} (hn : 4 ≤ n) (hm : 4 ≤ m)
    (floor : ¬ ∃ C : Circuit, MetaComplexity.FanInTwo C ∧ C.size ≤ 6 ∧
      Represents (fun u v : Fin 4 => (14303 : Nat).testBit (4 * u.val + v.val)) C) :
    ¬ ∃ C : Circuit, MetaComplexity.FanInTwo C ∧ C.size ≤ 6 ∧
      Represents (fun (u : Fin n) (v : Fin m) => fourMissing u.val v.val) C := by
  rintro ⟨C, ops, size, rep⟩
  obtain ⟨D, same, keep, _, _, repD⟩ :=
    restrictCircuit hn hm (fun u v => fourMissing u.val v.val) C rep
  have core : ∀ u v : Fin 4, fourMissing u.val v.val =
      (14303 : Nat).testBit (4 * u.val + v.val) := by decide +kernel
  exact floor ⟨D, keep ops, same.trans_le size, fun u v => (repD u v).trans (core u v)⟩

/-- For every positive NOT allowance the exact gate budget is seven, at every size at least four a side. -/
private theorem fourMissingBudget {n m : Nat} (hn : 4 ≤ n) (hm : 4 ≤ m)
    (floor : ¬ ∃ C : Circuit, MetaComplexity.FanInTwo C ∧ C.size ≤ 6 ∧
      Represents (fun u v : Fin 4 => (14303 : Nat).testBit (4 * u.val + v.val)) C)
    (s k : Nat) (hk : 1 ≤ k) :
    (∃ C : Circuit, MetaComplexity.FanInTwo C ∧ C.size ≤ s ∧ NotBracket.notCount C ≤ k ∧
      Represents (fun (u : Fin n) (v : Fin m) => fourMissing u.val v.val) C) ↔ 7 ≤ s := by
  constructor
  · rintro ⟨C, ops, size, _, rep⟩
    by_contra! small
    exact fourMissingNoSix hn hm floor ⟨C, ops, by omega, rep⟩
  · intro enough
    obtain ⟨ops, size, count, rep⟩ := fourMissingSeven hn hm
    exact ⟨fourMissingCircuit n m, ops, size.trans_le enough, count.trans_le hk, rep⟩

/-- Exchanging indices zero and three puts the three nonfull lines first in each bank. -/
private def reorder (i : Nat) : Nat := if i = 0 then 3 else if i = 3 then 0 else i

private theorem reorder_twice (i : Nat) : reorder (reorder i) = i := by
  by_cases h0 : i = 0
  · simp [reorder, h0]
  by_cases h3 : i = 3
  · simp [reorder, h3]
  simp [reorder, h0, h3]

private def perm03 {n : Nat} (hn : 4 ≤ n) : Equiv.Perm (Fin n) where
  toFun i := ⟨reorder i.val, by have := i.isLt; unfold reorder; split_ifs <;> omega⟩
  invFun i := ⟨reorder i.val, by have := i.isLt; unfold reorder; split_ifs <;> omega⟩
  left_inv i := Fin.ext (reorder_twice i.val)
  right_inv i := Fin.ext (reorder_twice i.val)

private def coreOrder {n m : Nat} (u : Fin n) (v : Fin m) : Bool :=
  fourMissing (reorder u.val) (reorder v.val)

private abbrev PositiveRelabelling : Prop :=
  ∀ (n m : Nat) (A : Fin n → Fin m → Bool) (π : Equiv.Perm (Fin n))
    (ρ : Equiv.Perm (Fin m)) (s : Nat), RepSizeAtMost A s →
    RepSizeAtMost (fun u v => A (π u) (ρ v)) s

private theorem changeOrder (renamePos : PositiveRelabelling) {n m s : Nat}
    (hn : 4 ≤ n) (hm : 4 ≤ m) :
    RepSizeAtMost (fun (u : Fin n) (v : Fin m) => fourMissing u.val v.val) s ↔
      RepSizeAtMost (@coreOrder n m) s := by
  constructor
  · exact renamePos n m _ (perm03 hn) (perm03 hm) s
  · intro h
    have w := renamePos n m _ (perm03 hn) (perm03 hm) s h
    change RepSizeAtMost (fun (u : Fin n) (v : Fin m) =>
      fourMissing (reorder (reorder u.val)) (reorder (reorder v.val))) s at w
    simpa only [reorder_twice] using w

private abbrev FullBorder : Prop :=
  ∀ (a b p q s : Nat) (A : Fin a → Fin b → Bool),
    (∀ i, ∃ j, A i j = false) → (∀ j, ∃ i, A i j = false) → (∃ i j, A i j = true) →
    (RepSizeAtMost (fun (i : Fin (a+p)) (j : Fin (b+q)) =>
      if hi : i.val < a then
        if hj : j.val < b then A ⟨i.val,hi⟩ ⟨j.val,hj⟩ else true
      else true) s ↔ ∃ t, RepSizeAtMost A t ∧ t+p+q ≤ s)

private theorem borderedCore (border : FullBorder) (p q s : Nat) :
    RepSizeAtMost (@coreOrder (3+p) (3+q)) s ↔
      ∃ t, RepSizeAtMost (@coreOrder 3 3) t ∧ t+p+q ≤ s := by
  have h := border 3 3 p q s (@coreOrder 3 3) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
  have bigRow (u v : Nat) (hu : 3 ≤ u) : fourMissing (reorder u) (reorder v) = true := by
    by_cases h3 : u = 3
    · simp [fourMissing, reorder, h3]
    · simp [fourMissing, reorder, h3, show u ≠ 0 by omega, show u ≠ 1 by omega, show u ≠ 2 by omega]
  have bigCol (u v : Nat) (hv : 3 ≤ v) : fourMissing (reorder u) (reorder v) = true := by
    by_cases h3 : v = 3
    · simp [fourMissing, reorder, h3]
    · simp [fourMissing, reorder, h3, show v ≠ 0 by omega, show v ≠ 1 by omega, show v ≠ 2 by omega]
  have eq : @coreOrder (3+p) (3+q) = (fun (i : Fin (3+p)) (j : Fin (3+q)) =>
      if hi : i.val < 3 then
        if hj : j.val < 3 then @coreOrder 3 3 ⟨i.val, hi⟩ ⟨j.val, hj⟩ else true
      else true) := by
    funext u v
    split_ifs with hu hv
    · rfl
    · exact bigCol _ _ (by omega)
    · exact bigRow _ _ (by omega)
  rw [eq]
  exact h

/-- After moving the full lines last, the monotone calculation works from three names per side. -/
private theorem coreOrderBudget (renamePos : PositiveRelabelling) (border : FullBorder)
    (base : let A := fun u v : Fin 4 => (14303 : Nat).testBit (4 * u.val + v.val)
      RepSizeAtMost A 9 ∧ ¬ RepSizeAtMost A 8) (p q s : Nat) :
    RepSizeAtMost (@coreOrder (3+p) (3+q)) s ↔ 7+p+q ≤ s := by
  have eq : (fun u v : Fin 4 => fourMissing u.val v.val) =
      (fun u v : Fin 4 => (14303 : Nat).testBit (4 * u.val + v.val)) := by
    funext u v
    exact (by decide +kernel : ∀ i j : Fin 4,
      fourMissing i.val j.val = (14303 : Nat).testBit (4 * i.val + j.val)) u v
  have upper : RepSizeAtMost (@coreOrder 4 4) 9 :=
    (changeOrder renamePos (by decide) (by decide)).mp (eq ▸ base.1)
  have lower : ¬ RepSizeAtMost (@coreOrder 4 4) 8 := by
    intro h
    have w := (changeOrder renamePos (by decide) (by decide)).mpr h
    rw [eq] at w
    exact base.2 w
  obtain ⟨t, ⟨C, ops, size, rep⟩, room⟩ := (borderedCore border 1 1 9).mp upper
  have small : ¬ RepSizeAtMost (@coreOrder 3 3) 6 :=
    fun h => lower ((borderedCore border 1 1 8).mpr ⟨6, h, by decide⟩)
  rw [borderedCore border]
  constructor
  · rintro ⟨u, ⟨D, mono, bound, repD⟩, cap⟩
    by_contra! h
    exact small ⟨D, mono, by omega, repD⟩
  · intro h
    exact ⟨7, ⟨C, ops, by omega, rep⟩, h⟩

private theorem fourMissingMonotone (renamePos : PositiveRelabelling) (border : FullBorder)
    (base : let A := fun u v : Fin 4 => (14303 : Nat).testBit (4 * u.val + v.val)
      RepSizeAtMost A 9 ∧ ¬ RepSizeAtMost A 8) {n m : Nat} (hn : 4 ≤ n) (hm : 4 ≤ m) (s : Nat) :
    RepSizeAtMost (fun (u : Fin n) (v : Fin m) => fourMissing u.val v.val) s ↔ n+m+1 ≤ s := by
  rw [changeOrder renamePos hn hm]
  obtain ⟨p, rfl⟩ := Nat.exists_eq_add_of_le (show 3 ≤ n by omega)
  obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_le (show 3 ≤ m by omega)
  exact (coreOrderBudget renamePos border base p q s).trans (by omega)

end PEqualNP.MetaComplexity.FourMissingPairs

theorem PEqualNP.Outside.L_meta_32040 :
let G := fun {n m : Nat} (u : Fin n) (v : Fin m) => decide (¬ ((u.val = 3 ∧ (v.val = 2 ∨ v.val = 3)) ∨ (u.val = 1 ∧ v.val = 1) ∨ (u.val = 2 ∧ v.val = 3)))
∀ (n m s : Nat), 4 ≤ n → 4 ≤ m →
      (PEqualNP.Represents.RepSizeAtMost
        (@G n m) s ↔
        n + m + 1 ≤ s) ∧
      (∀ k : Nat, 1 ≤ k →
        ((∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧
          C.size ≤ s ∧ PEqualNP.NotBracket.notCount C ≤ k ∧ PEqualNP.Represents.Represents
            (@G n m) C)
          ↔ 7 ≤ s)) := by
  have monoRename : PEqualNP.MetaComplexity.FourMissingPairs.PositiveRelabelling := by
    rintro n m A π ρ s ⟨C, mono, size, rep⟩
    obtain ⟨D, same, _, keep, _, represents, _⟩ := PEqualNP.Outside.L_meta_24697 n m A π ρ C rep
    exact ⟨D, keep mono, same.trans_le size, represents⟩
  dsimp only
  intro n m s hn hm
  exact ⟨PEqualNP.MetaComplexity.FourMissingPairs.fourMissingMonotone monoRename PEqualNP.MetaComplexity.L32019 PEqualNP.Outside.L_meta_6304 hn hm s,
    fun k hk => PEqualNP.MetaComplexity.FourMissingPairs.fourMissingBudget hn hm PEqualNP.Outside.L_meta_29738 s k hk⟩
