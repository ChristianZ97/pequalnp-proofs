import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_124668 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 15 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 21607782 (5 * i.val + j.val)) C) := by
  refine ⟨⟨[⟨.or, [1, 3]⟩, ⟨.or, [5, 6]⟩, ⟨.and, [10, 11]⟩, ⟨.or, [1, 2]⟩, ⟨.or, [5, 8]⟩, ⟨.and, [13, 14]⟩, ⟨.not, [10]⟩, ⟨.and, [16, 7]⟩, ⟨.and, [0, 6]⟩, ⟨.or, [3, 4]⟩, ⟨.and, [19, 9]⟩, ⟨.or, [12, 15]⟩, ⟨.or, [17, 18]⟩, ⟨.or, [21, 22]⟩, ⟨.or, [23, 20]⟩], 24⟩, ?_, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide
  · decide +kernel
