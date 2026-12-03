import Mathlib
import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

theorem PEqualNP.Outside.L_meta_134343 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (9838258005257277199 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12) := by
  refine ⟨⟨[⟨.or, [0, 3]⟩, ⟨.or, [2, 4]⟩, ⟨.and, [1, 5]⟩, ⟨.and, [6, 8]⟩, ⟨.or, [3, 9]⟩, ⟨.and, [0, 7]⟩, ⟨.not, [9]⟩, ⟨.not, [7]⟩, ⟨.and, [1, 10]⟩, ⟨.or, [13, 14]⟩, ⟨.or, [11, 12]⟩, ⟨.and, [15, 16]⟩], 17⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
