import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_141167 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12249790990742650880 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4) := by
  exact ⟨⟨[⟨.and, [0, 3]⟩, ⟨.not, [5]⟩, ⟨.or, [6, 7]⟩, ⟨.and, [4, 8]⟩], 9⟩, by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
