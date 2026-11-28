import PEqualNP.Defs
import PEqualNP.Outside.L_meta_24613
import PEqualNP.Outside.L_meta_19453
import PEqualNP.Outside.L_meta_24695
import PEqualNP.Outside.L_meta_17187

namespace PEqualNP.FourthCell.Prefix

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


end PEqualNP.FourthCell.Prefix


namespace PEqualNP.FourthCell

open CircuitLowerBounds MetaComplexity
open PEqualNP.Represents (Represents RepSizeAtMost oneEach)

private def accept (i j : Nat) : Bool :=
  decide (¬ ((i = 0 ∧ (j = 0 ∨ j = 3)) ∨ (i = 1 ∧ j = 1) ∨ (i = 2 ∧ j = 2)))

private abbrev board (n m : Nat) (u : Fin n) (v : Fin m) := accept u.val v.val

/-- The additional hole is (0,3), beside the three diagonal holes. -/
private def witness (n m : Nat) : Circuit :=
  let N := n + m
  ⟨[⟨.or, [n, n+3]⟩, ⟨.and, [0,N]⟩, ⟨.and, [1,n+1]⟩, ⟨.and, [2,n+2]⟩,
    ⟨.or, [N+1,N+2]⟩, ⟨.or, [N+4,N+3]⟩, ⟨.not, [N+5]⟩], N+6⟩

private theorem upper {n m : Nat} (hn : 3 ≤ n) (hm : 4 ≤ m) :
    let C := witness n m
    FanInTwo C ∧ C.size = 7 ∧ NotBracket.notCount C = 1 ∧ Represents (board n m) C := by
  refine ⟨?_, rfl, rfl, ?_⟩
  · simp [FanInTwo, witness]
  · intro u v
    let x := oneEach u v
    have len : x.length = n + m := by simp [x, oneEach]
    have row (i : Nat) (hi : i < n) : x.getD i false = decide (i = u.val) := by
      dsimp [x, oneEach]
      rw [List.getD_append _ _ _ _ (by simpa using hi)]
      simp [List.getD_eq_getElem?_getD, hi, Fin.ext_iff]
    have col (j : Nat) (hj : j < m) : x.getD (n+j) false = decide (j = v.val) := by
      dsimp [x, oneEach]
      rw [List.getD_append_right _ _ _ _ (by simp)]
      simp [List.getD_eq_getElem?_getD, hj, Fin.ext_iff]
    have col0 : x.getD n false = decide (0 = v.val) := by simpa using col 0 (by omega)
    have raw (w : List Bool) (i : Nat) (hi : i < n+m) : (x++w).getD i false = x.getD i false :=
      List.getD_append _ _ _ _ (by omega)
    have gate (w : List Bool) (j : Nat) : (x++w).getD (n+m+j) false = w.getD j false := by
      rw [List.getD_append_right _ _ _ _ (by omega), len]
      congr 1
      omega
    have first (w : List Bool) : (x++w).getD (n+m) false = w.getD 0 false := gate w 0
    change ((witness n m).wires x).getD (n+m+6) false = _
    simp (disch := omega) only [witness, Circuit.wires, GateOp.eval, List.foldl_cons,
      List.foldl_nil, List.map_cons, List.map_nil, List.any_cons, List.any_nil, List.all_cons,
      List.all_nil, List.headD_cons, id_eq, Bool.or_false, Bool.and_true, List.append_assoc,
      List.cons_append, List.nil_append, gate, first, raw, row, col0, col]
    simp [board, accept, eq_comm, Bool.and_assoc]


section SharpWidth

variable (reduce : ∀ (n m : ℕ) (A : Fin n → Fin m → Bool) (C : PEqualNP.CircuitLowerBounds.Circuit), PEqualNP.MetaComplexity.FanInTwo C → PEqualNP.Represents.Represents A C → (∃ (u u2 : Fin n) (v v2 : Fin m), A u v ≠ A u2 v2) → ∃ D : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo D ∧ PEqualNP.Represents.Represents A D ∧ D.size ≤ C.size ∧ (((∀ g ∈ D.gates, ((g.op = PEqualNP.CircuitLowerBounds.GateOp.and ∨ g.op = PEqualNP.CircuitLowerBounds.GateOp.or) ∧ g.inputs.length = 2) ∨ (g.op = PEqualNP.CircuitLowerBounds.GateOp.not ∧ g.inputs.length = 1)) ∧ PEqualNP.MetaComplexity.NestedCover.ReadsBack (n + m) D ∧ 0 < D.size ∧ D.output + 1 = (n + m) + D.size ∧ (∀ j < D.size, (PEqualNP.MetaComplexity.NestedCover.readsIn D (Finset.range D.size) ((n + m) + j) = 0 ↔ j + 1 = D.size))) ∨ (D.size = 0 ∧ D.output < (n + m))) ∧ (∀ w < (n + m), ((∃ g ∈ D.gates, w ∈ g.inputs) ∨ D.output = w) → ((∃ g ∈ C.gates, ((g.op = PEqualNP.CircuitLowerBounds.GateOp.and ∨ g.op = PEqualNP.CircuitLowerBounds.GateOp.or) ∧ w ∈ g.inputs) ∨ (g.op = PEqualNP.CircuitLowerBounds.GateOp.not ∧ g.inputs.head? = some w)) ∨ C.output = w)) ∧ (D.size + 1 ≤ C.size ∨ ∀ w < (n + m), ((∃ g ∈ C.gates, ((g.op = PEqualNP.CircuitLowerBounds.GateOp.and ∨ g.op = PEqualNP.CircuitLowerBounds.GateOp.or) ∧ w ∈ g.inputs) ∨ (g.op = PEqualNP.CircuitLowerBounds.GateOp.not ∧ g.inputs.head? = some w)) ∨ C.output = w) → ((∃ g ∈ D.gates, w ∈ g.inputs) ∨ D.output = w)))
variable (unseen : ∀ (n m : ℕ) (A : Fin n → Fin m → Bool) (C : PEqualNP.CircuitLowerBounds.Circuit) (v v' : Fin m), PEqualNP.MetaComplexity.FanInTwo C → PEqualNP.Represents.Represents A C → (C.output ≠ (n + v.val) ∧ ∀ g < C.gates.length, (C.output = n + m + g ∨ (n + m ≤ C.output ∧ PEqualNP.EdgeOwnership.InCone (n + m) C g (C.output - (n + m)))) → (n + v.val) ∉ (C.gates.getD g ⟨PEqualNP.CircuitLowerBounds.GateOp.and, []⟩).inputs) → (C.output ≠ (n + v'.val) ∧ ∀ g < C.gates.length, (C.output = n + m + g ∨ (n + m ≤ C.output ∧ PEqualNP.EdgeOwnership.InCone (n + m) C g (C.output - (n + m)))) → (n + v'.val) ∉ (C.gates.getD g ⟨PEqualNP.CircuitLowerBounds.GateOp.and, []⟩).inputs) → ∀ u : Fin n, A u v = A u v')
variable (remove : ∀ (n m : ℕ) (A : Fin n → Fin (m + 1) → Bool) (k : Fin (m + 1)) (C : PEqualNP.CircuitLowerBounds.Circuit), PEqualNP.MetaComplexity.FanInTwo C → PEqualNP.Represents.Represents A C → ((∀ g ∈ C.gates, ((g.op = PEqualNP.CircuitLowerBounds.GateOp.and ∨ g.op = PEqualNP.CircuitLowerBounds.GateOp.or) ∧ g.inputs.length = 2) ∨ (g.op = PEqualNP.CircuitLowerBounds.GateOp.not ∧ g.inputs.length = 1)) ∧ PEqualNP.MetaComplexity.NestedCover.ReadsBack (n + (m + 1)) C ∧ 0 < C.size ∧ C.output + 1 = (n + (m + 1)) + C.size ∧ (∀ j < C.size, (PEqualNP.MetaComplexity.NestedCover.readsIn C (Finset.range C.size) ((n + (m + 1)) + j) = 0 ↔ j + 1 = C.size)) ∨ (C.size = 0 ∧ C.output < (n + (m + 1)))) → (∃ g ∈ C.gates, n + k.val ∈ g.inputs) → (∃ (u u2 : Fin n) (v v2 : Fin m), A u (k.succAbove v) ≠ A u2 (k.succAbove v2)) → ∃ C2 : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C2 ∧ PEqualNP.Represents.Represents (fun (u : Fin n) (v : Fin m) => A u (k.succAbove v)) C2 ∧ ((∀ g ∈ C2.gates, ((g.op = PEqualNP.CircuitLowerBounds.GateOp.and ∨ g.op = PEqualNP.CircuitLowerBounds.GateOp.or) ∧ g.inputs.length = 2) ∨ (g.op = PEqualNP.CircuitLowerBounds.GateOp.not ∧ g.inputs.length = 1)) ∧ PEqualNP.MetaComplexity.NestedCover.ReadsBack (n + m) C2 ∧ 0 < C2.size ∧ C2.output + 1 = (n + m) + C2.size ∧ (∀ j < C2.size, (PEqualNP.MetaComplexity.NestedCover.readsIn C2 (Finset.range C2.size) ((n + m) + j) = 0 ↔ j + 1 = C2.size)) ∨ (C2.size = 0 ∧ C2.output < (n + m))) ∧ C2.size + 1 ≤ C.size ∧ (∀ u : Fin n, ((∃ g ∈ C2.gates, u.val ∈ g.inputs) ∨ C2.output = u.val) → ((∃ g ∈ C.gates, u.val ∈ g.inputs) ∨ C.output = u.val)) ∧ (∀ v : Fin m, ((∃ g ∈ C2.gates, (n + v.val) ∈ g.inputs) ∨ C2.output = (n + v.val)) → ((∃ g ∈ C.gates, (n + (k.succAbove v).val) ∈ g.inputs) ∨ C.output = (n + (k.succAbove v).val))))
variable (crown : ∀ (N : ℕ), 3 ≤ N → ∀ (C : PEqualNP.CircuitLowerBounds.Circuit), PEqualNP.MetaComplexity.FanInTwo C → PEqualNP.Represents.Represents (fun u v : Fin N => decide (u ≠ v)) C → 2 * N ≤ C.size)

include reduce unseen remove crown in
private theorem noSixSharp {n m : Nat} (hn : 3 ≤ n) (hm : 5 ≤ m) :
    ¬ ∃ C : Circuit, FanInTwo C ∧ C.size ≤ 6 ∧ Represents (board n m) C := by
  rintro ⟨C, arity, size, rep⟩
  obtain ⟨S, same, fan, _, _, rs⟩ :=
    Prefix.restrictCircuit hn hm _ C rep
  have small : Represents (board 3 5) S := rs
  have diff : ∃ (i k : Fin 3) (j l : Fin 5), board 3 5 i j ≠ board 3 5 k l :=
    ⟨0, 0, 3, 4, by decide⟩
  obtain ⟨D, fd, rd, sd, shape, _, _⟩ := reduce 3 5 _ S (fan arity) small diff
  have base (A : Fin 3 → Fin 3 → Bool) (E : Circuit) (fe : FanInTwo E)
      (re : Represents A E) (cells : ∀ i j, A i j = decide (i ≠ j)) : 6 ≤ E.size :=
    crown 3 (by decide) E fe (fun i j => (re i j).trans (cells i j))
  have six : 6 ≤ D.size := by
    obtain ⟨D', eq, keep, _, _, rr⟩ :=
      Prefix.restrictCircuit (a := 3) (b := 3) (by decide) (by decide) _ D rd
    rw [← eq]
    exact base _ D' (keep fd) rr (by decide +kernel)
  have out : 8 ≤ D.output := by
    rcases shape with h | h
    · have last := h.2.2.2.1
      omega
    · omega
  have mentions (k : Fin 5) (absent : ¬ ∃ g ∈ D.gates, 3 + k.val ∈ g.inputs) :
      D.output ≠ 3 + k.val ∧ ∀ g < D.gates.length,
      (D.output = 3+5+g ∨ (3+5 ≤ D.output ∧ EdgeOwnership.InCone (3+5) D g (D.output-(3+5)))) →
        3+k.val ∉ (D.gates.getD g ⟨GateOp.and, []⟩).inputs := by
    refine ⟨by have := k.isLt; omega, ?_⟩
    intro g hg _ hit
    rw [List.getD_eq_getElem _ _ hg] at hit
    exact absent ⟨_, List.getElem_mem hg, hit⟩
  have use : (∃ g ∈ D.gates, 3 + (3 : Fin 5).val ∈ g.inputs) ∨
      (∃ g ∈ D.gates, 3 + (4 : Fin 5).val ∈ g.inputs) := by
    by_contra! neither
    have clash := unseen 3 5 _ D 3 4 fd rd (mentions 3 (by simpa using neither.1))
      (mentions 4 (by simpa using neither.2)) 0
    exact (by decide : board 3 5 0 3 ≠ board 3 5 0 4) clash
  have drop (k : Fin 5) (hk : k = 3 ∨ k = 4)
      (used : ∃ g ∈ D.gates, 3+k.val ∈ g.inputs) : False := by
    have varied : ∃ (u u' : Fin 3) (v v' : Fin 4),
        board 3 5 u (k.succAbove v) ≠ board 3 5 u' (k.succAbove v') := by
      rcases hk with rfl | rfl <;> exact ⟨0,0,0,1,by decide⟩
    obtain ⟨E, fe, re, _, cut, _, _⟩ := remove 3 4 _ k D fd rd shape used varied
    obtain ⟨T, eq, ft, _, _, rt⟩ :=
      Prefix.restrictCircuit (a := 3) (b := 3) (by decide) (by decide) _ E re
    have floor : 6 ≤ T.size := base _ T (ft fe) rt (by
      rcases hk with rfl | rfl <;> decide +kernel)
    omega
  exact use.elim (drop 3 (Or.inl rfl)) (drop 4 (Or.inr rfl))

end SharpWidth
end PEqualNP.FourthCell

theorem PEqualNP.Outside.L_meta_57314 :
∀ (n m : Nat), 3 ≤ n → 5 ≤ m →
  let A := fun (u : Fin n) (v : Fin m) =>
    decide (¬ ((u.val = 0 ∧ (v.val = 0 ∨ v.val = 3)) ∨
      (u.val = 1 ∧ v.val = 1) ∨ (u.val = 2 ∧ v.val = 2)))
  (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧
    C.size = 7 ∧ PEqualNP.NotBracket.notCount C = 1 ∧ PEqualNP.Represents.Represents A C) ∧
    ¬ ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧
      C.size ≤ 6 ∧ PEqualNP.Represents.Represents A C := by
  intro n m hn hm
  exact ⟨⟨PEqualNP.FourthCell.witness n m, PEqualNP.FourthCell.upper hn (by omega)⟩,
    PEqualNP.FourthCell.noSixSharp PEqualNP.Outside.L_meta_24613 PEqualNP.Outside.L_meta_19453 PEqualNP.Outside.L_meta_24695 PEqualNP.Outside.L_meta_17187 hn hm⟩
