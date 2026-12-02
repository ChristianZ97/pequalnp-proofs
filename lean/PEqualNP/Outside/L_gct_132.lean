import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_gct_132 : ((∏ j ∈ Finset.range 6, (Polynomial.X - Polynomial.C ((j : ℤ) + 1))) ∣ ((360 - 342 * Polynomial.X + 42 * Polynomial.X ^ 3 : Polynomial ℤ) ^ 2 - (119 * Polynomial.X ^ 2 - 60 * Polynomial.X ^ 3 + Polynomial.X ^ 4) ^ 2) ∧ ((360 - 342 * Polynomial.X + 42 * Polynomial.X ^ 3 : Polynomial ℤ) ^ 2 - (119 * Polynomial.X ^ 2 - 60 * Polynomial.X ^ 3 + Polynomial.X ^ 4) ^ 2) ≠ 0) := by

  have hfac : (∏ j ∈ Finset.range 6, (Polynomial.X - Polynomial.C ((j : ℤ) + 1))) = ((Polynomial.X - 1) * (Polynomial.X - (1 + 1)) * (Polynomial.X - (2 + 1)) * (Polynomial.X - (3 + 1)) * (Polynomial.X - (4 + 1)) * (Polynomial.X - (5 + 1)) : Polynomial ℤ) := by
    norm_num [Finset.prod_eq_multiset_prod]
    try ring1

  have hid : ((360 - 342 * Polynomial.X + 42 * Polynomial.X ^ 3 : Polynomial ℤ) ^ 2 - (119 * Polynomial.X ^ 2 - 60 * Polynomial.X ^ 3 + Polynomial.X ^ 4) ^ 2) = ((Polynomial.X - 1) * (Polynomial.X - (1 + 1)) * (Polynomial.X - (2 + 1)) * (Polynomial.X - (3 + 1)) * (Polynomial.X - (4 + 1)) * (Polynomial.X - (5 + 1)) : Polynomial ℤ) * (180 + 99 * Polynomial.X - Polynomial.X ^ 2) := by
    clear * -
    (ring_nf)

  have hdvd0 : ((Polynomial.X - 1) * (Polynomial.X - (1 + 1)) * (Polynomial.X - (2 + 1)) * (Polynomial.X - (3 + 1)) * (Polynomial.X - (4 + 1)) * (Polynomial.X - (5 + 1)) : Polynomial ℤ) ∣ ((Polynomial.X - 1) * (Polynomial.X - (1 + 1)) * (Polynomial.X - (2 + 1)) * (Polynomial.X - (3 + 1)) * (Polynomial.X - (4 + 1)) * (Polynomial.X - (5 + 1)) : Polynomial ℤ) * (180 + 99 * Polynomial.X - Polynomial.X ^ 2) := by
    clear * -
    apply dvd_mul_right

  have heval : Polynomial.eval 0 ((360 - 342 * Polynomial.X + 42 * Polynomial.X ^ 3 : Polynomial ℤ) ^ 2 - (119 * Polynomial.X ^ 2 - 60 * Polynomial.X ^ 3 + Polynomial.X ^ 4) ^ 2) = 129600 := by
    clear * -
    (ring)
    (bound)

  have hgen : ∀ p : Polynomial ℤ, Polynomial.eval 0 p = 129600 → p ≠ 0 := by
    clear * -
    intro p a
    simp_all only [ne_eq]
    (grind only [Polynomial.eval_zero])

  have hdvd : (∏ j ∈ Finset.range 6, (Polynomial.X - Polynomial.C ((j : ℤ) + 1))) ∣ ((360 - 342 * Polynomial.X + 42 * Polynomial.X ^ 3 : Polynomial ℤ) ^ 2 - (119 * Polynomial.X ^ 2 - 60 * Polynomial.X ^ 3 + Polynomial.X ^ 4) ^ 2) := by
    clear * - hfac hid hdvd0
    simp_all only
  have hne : ((360 - 342 * Polynomial.X + 42 * Polynomial.X ^ 3 : Polynomial ℤ) ^ 2 - (119 * Polynomial.X ^ 2 - 60 * Polynomial.X ^ 3 + Polynomial.X ^ 4) ^ 2) ≠ 0 := hgen _ heval
  exact ⟨hdvd, hne⟩
