import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_3798 :
    (¬ (let rel : Finset (Fin 6 → Bool) :=
  Finset.univ.filter (fun p => ((∑ i : Fin 6, if p i = true then 2 ^ (i : Nat) else 0 : Nat) ∈ ({1, 9, 18, 19, 20, 21, 42, 43, 44, 45, 54, 62} : Finset Nat) ↔ (1 : Nat) = 1))
let bit : (k : Nat) → Bool → ZMod k := fun k v => if v then 1 else 0
let InHull : (k : Nat) → Finset (Fin 6 → Bool) → (Fin 6 → Bool) → Prop := fun k R x =>
  ∃ c : (Fin 6 → Bool) → ZMod k,
    (∑ p ∈ R, c p) = 1 ∧ ∀ i, (∑ p ∈ R, c p * bit k (p i)) = bit k (x i)
let hull : (k : Nat) → Finset (Fin 6 → Bool) → Finset (Fin 6 → Bool) := fun k R =>
  @Finset.filter (Fin 6 → Bool) (fun x => InHull k R x) (fun x => Classical.propDecidable (InHull k R x))
    Finset.univ
hull 4 rel = rel)) := by
  intro h
  simp only [Finset.ext_iff, Finset.mem_filter, Finset.mem_univ, true_and] at h
  refine absurd ((h (![false, false, false, false, false, false] : Fin 6 → Bool)).mp ⟨fun p => (if p = (![true, false, false, false, false, false] : Fin 6 → Bool) then (1 : ZMod _) else 0) + (if p = (![false, false, true, false, true, false] : Fin 6 → Bool) then (1 : ZMod _) else 0) + (if p = (![true, false, true, false, true, false] : Fin 6 → Bool) then (3 : ZMod _) else 0), ?_, ?_⟩) ?_
  all_goals
    try simp only [add_mul, ite_mul, zero_mul, one_mul, Finset.sum_add_distrib, Finset.sum_ite_eq,
      Finset.sum_ite_eq', Finset.mem_filter, Finset.mem_univ, true_and]
    decide
