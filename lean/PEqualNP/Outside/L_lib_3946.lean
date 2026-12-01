import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_3946 :
    (¬ (let rel : Finset (Fin 7 → Bool) :=
  Finset.univ.filter (fun p => ((∑ i : Fin 7, if p i = true then 2 ^ (i : Nat) else 0 : Nat) ∈ ({0, 1, 2, 4, 6, 8, 9, 10, 24, 25, 36, 38, 52, 75, 89, 91, 102, 103, 117, 118, 119, 121, 123, 125, 126, 127} : Finset Nat) ↔ (1 : Nat) = 1))
let bit : (k : Nat) → Bool → ZMod k := fun k v => if v then 1 else 0
let InHull : (k : Nat) → Finset (Fin 7 → Bool) → (Fin 7 → Bool) → Prop := fun k R x =>
  ∃ c : (Fin 7 → Bool) → ZMod k,
    (∑ p ∈ R, c p) = 1 ∧ ∀ i, (∑ p ∈ R, c p * bit k (p i)) = bit k (x i)
let hull : (k : Nat) → Finset (Fin 7 → Bool) → Finset (Fin 7 → Bool) := fun k R =>
  @Finset.filter (Fin 7 → Bool) (fun x => InHull k R x) (fun x => Classical.propDecidable (InHull k R x))
    Finset.univ
hull 3 rel = rel)) := by
  intro h
  simp only [Finset.ext_iff, Finset.mem_filter, Finset.mem_univ, true_and] at h
  refine absurd ((h (![true, true, false, false, false, false, false] : Fin 7 → Bool)).mp ⟨fun p => (if p = (![false, false, false, false, false, false, false] : Fin 7 → Bool) then (2 : ZMod _) else 0) + (if p = (![true, false, false, false, false, false, false] : Fin 7 → Bool) then (1 : ZMod _) else 0) + (if p = (![false, true, false, false, false, false, false] : Fin 7 → Bool) then (1 : ZMod _) else 0), ?_, ?_⟩) ?_
  all_goals
    try simp only [add_mul, ite_mul, zero_mul, one_mul, Finset.sum_add_distrib, Finset.sum_ite_eq,
      Finset.sum_ite_eq', Finset.mem_filter, Finset.mem_univ, true_and]
    decide
