import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_140478 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14699973486391101440 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4) := by
  exact ⟨⟨[⟨.or, [0, 5]⟩, ⟨.and, [1, 6]⟩, ⟨.and, [3, 6]⟩, ⟨.and, [7, 8]⟩], 9⟩, by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
