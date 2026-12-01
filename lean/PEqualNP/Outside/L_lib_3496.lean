import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_3496 : (∀ (b : Nat),
  let swap : (Fin b → Bool) → (Fin b → Bool) := fun p i => !p i
  let SwapClosed : Finset (Fin b → Bool) → Prop := fun R => ∀ p ∈ R, swap p ∈ R
  let cyl : (Fin b → Fin b) → Finset (Fin b → Bool) → Finset (Fin b → Bool) :=
    fun e R => Finset.univ.filter (fun x => x ∘ e ∈ R)
  let join : (Fin b → Fin b) → Finset (Fin b → Bool) → (Fin b → Fin b) → Finset (Fin b → Bool) →
      Finset (Fin b → Bool) := fun e₁ R₁ e₂ R₂ => cyl e₁ R₁ ∩ cyl e₂ R₂
  let pairRel : (Fin b → Bool) → Finset (Fin b → Bool) := fun p => {p, swap p}
  ∀ (σ : Type) (C : Set (Finset (Fin b → Bool))) (S : Finset (Fin b → Bool) → σ) (J : σ → σ → σ)
    (E : σ → Bool),
  (∀ R ∈ C, SwapClosed R) →
  (∀ R ∈ C, ∀ p : Fin b → Bool, S (join id R id (pairRel p)) = J (S R) (S (pairRel p))) →
  (∀ R ∈ C, ∀ p : Fin b → Bool,
    (E (S (join id R id (pairRel p))) = true ↔ join id R id (pairRel p) = ∅)) →
  ∀ R₁ ∈ C, ∀ R₂ ∈ C, S R₁ = S R₂ → R₁ = R₂) := by
  intro b swap SwapClosed cyl join pairRel σ C S J E hSC hJ hE R₁ h₁ R₂ h₂ hS
  have hSC' : ∀ R ∈ C, ∀ p ∈ R, (fun i => !p i) ∈ R := hSC
  have hJ' : ∀ R ∈ C, ∀ p : Fin b → Bool,
      S ((Finset.univ.filter (fun x : Fin b → Bool => x ∘ (id : Fin b → Fin b) ∈ R)) ∩
          (Finset.univ.filter (fun x : Fin b → Bool =>
            x ∘ (id : Fin b → Fin b) ∈ ({p, fun i => !p i} : Finset (Fin b → Bool)))))
        = J (S R) (S ({p, fun i => !p i} : Finset (Fin b → Bool))) := hJ
  have hE' : ∀ R ∈ C, ∀ p : Fin b → Bool,
      (E (S ((Finset.univ.filter (fun x : Fin b → Bool => x ∘ (id : Fin b → Fin b) ∈ R)) ∩
          (Finset.univ.filter (fun x : Fin b → Bool =>
            x ∘ (id : Fin b → Fin b) ∈ ({p, fun i => !p i} : Finset (Fin b → Bool)))))) = true ↔
        (Finset.univ.filter (fun x : Fin b → Bool => x ∘ (id : Fin b → Fin b) ∈ R)) ∩
          (Finset.univ.filter (fun x : Fin b → Bool =>
            x ∘ (id : Fin b → Fin b) ∈ ({p, fun i => !p i} : Finset (Fin b → Bool)))) = ∅) := hE

  have hfR : ∀ R : Finset (Fin b → Bool),
      Finset.univ.filter (fun x : Fin b → Bool => x ∘ (id : Fin b → Fin b) ∈ R) = R := by
    clear * -
    intro R
    simp_all only [CompTriple.comp_eq, Finset.subset_univ, Finset.filter_mem_eq_of_subset]

  have hjoin : ∀ (R : Finset (Fin b → Bool)) (p : Fin b → Bool),
      (Finset.univ.filter (fun x : Fin b → Bool => x ∘ (id : Fin b → Fin b) ∈ R)) ∩
          (Finset.univ.filter (fun x : Fin b → Bool =>
            x ∘ (id : Fin b → Fin b) ∈ ({p, fun i => !p i} : Finset (Fin b → Bool))))
        = R ∩ ({p, fun i => !p i} : Finset (Fin b → Bool)) :=
    fun R p => congrArg₂ (fun A B : Finset (Fin b → Bool) => A ∩ B) (hfR R)
      (hfR ({p, fun i => !p i} : Finset (Fin b → Bool)))

  have hJ2 : ∀ R ∈ C, ∀ p : Fin b → Bool,
      S (R ∩ ({p, fun i => !p i} : Finset (Fin b → Bool)))
        = J (S R) (S ({p, fun i => !p i} : Finset (Fin b → Bool))) := by
    clear * - hjoin hJ'
    intro R a p
    simp_all only [CompTriple.comp_eq, Finset.subset_univ, Finset.filter_mem_eq_of_subset, Finset.mem_insert,
      Finset.mem_singleton]

  have hE2 : ∀ R ∈ C, ∀ p : Fin b → Bool,
      (E (S (R ∩ ({p, fun i => !p i} : Finset (Fin b → Bool)))) = true ↔
        R ∩ ({p, fun i => !p i} : Finset (Fin b → Bool)) = ∅) := by
    clear * - hjoin hE'
    intro R a p
    simp_all only [CompTriple.comp_eq, Finset.subset_univ, Finset.filter_mem_eq_of_subset, Finset.mem_insert,
      Finset.mem_singleton]

  have hSeq : ∀ p : Fin b → Bool,
      S (R₁ ∩ ({p, fun i => !p i} : Finset (Fin b → Bool)))
        = S (R₂ ∩ ({p, fun i => !p i} : Finset (Fin b → Bool))) := by
    clear * - hJ2 h₁ h₂ hS
    intro p
    simp_all only

  have hempty : ∀ p : Fin b → Bool,
      (R₁ ∩ ({p, fun i => !p i} : Finset (Fin b → Bool)) = ∅ ↔
        R₂ ∩ ({p, fun i => !p i} : Finset (Fin b → Bool)) = ∅) := by
    clear * - hE2 hSeq h₁ h₂
    aesop (config := {
      maxRuleApplications := 1600
      maxRuleApplicationDepth := 10
      maxNormIterations := 320
      enableUnfold := false
    })
      (add norm 100 (by norm_cast))
      (add norm 0 (by linarith))
      (add norm 0 (by nlinarith))
      (add norm 0 (by omega))
      (add norm 1 (by push_neg))
      (add norm 0 (by bound))
      (add norm 0 (by ring_nf))
      (add norm 1 (by ext))
      (add norm 1 (by field_simp [*] at *))
      (add safe 100 (by ring))
      (add safe 100 (by field_simp))
      (add safe 100 (by norm_num))
      (add safe 0 (by positivity))
      (add safe 100 (by interval_cases))
      (add safe 0 (by split))
      (add safe 0 (by exfalso))
      (add safe 0 (by norm_num [*] at *))
      (add safe 100 (by rfl))
      (add safe 100 (by decide))
      (add safe 0 (by push_cast))
      (add safe 100 (by assumption_mod_cast))
      (add norm 0 (by grind only [Set.eq_empty_iff_forall_not_mem]))
      (add norm 0 (by grind only [Finset.eq_empty_iff_forall_not_mem]))
      (add norm 0 (by grind only [Set.forall_mem_empty]))
      (add norm 0 (by grind only [Set.mem_empty_iff_false]))
      (add norm 0 (by grind only [Class.not_empty_hom]))
      (add norm 0 (by grind only [IsEmpty.forall_iff]))
      (add norm 0 (by grind only [Set.not_mem_empty]))
      (add norm 0 (by grind only [ZFSet.not_mem_empty]))
      (add norm 0 (by grind only [false_iff]))
      (add norm 0 (by grind only [Set.iUnion_false]))
      (add norm 0 (by grind only [ZFSet.eq_empty]))
      (add norm 0 (by grind only [imp_false]))
      (add norm 0 (by grind only [Set.singleton_inter_eq_empty]))
      (add norm 0 (by grind only [forall_prop_of_false]))
      (add norm 0 (by grind only [Finset.coe_empty]))
      (add norm 0 (by grind only [Set.iUnion_empty]))
      (add norm 0 (by grind only [Set.iUnion_eq_empty]))
      (add norm 0 (by grind only [iff_false]))
      (add norm 0 (by grind only [Set.subset_empty_iff]))
      (add norm 0 (by grind only [Set.iInter_false]))
      (add norm 0 (by grind only [forall₂_true_iff]))
      (add norm 0 (by grind only [ZFSet.sInter_empty]))
      (add norm 0 (by grind only [Finset.filter_False]))
      (add norm 0 (by grind only [MeasureTheory.cylinder_empty]))
      (add norm 0 (by grind only [Finset.forall_mem_empty_iff]))
      (add norm 0 (by grind only [ZFSet.empty_subset]))
      (add norm 0 (by grind only [IsUpperSet.not_top_mem]))
      (add norm 0 (by grind only [convexHull_empty_iff]))
      (add norm 0 (by grind only [Class.coe_empty]))
      (add norm 0 (by grind only [Finset.not_mem_empty]))
      (add norm 0 (by grind only [SimpleGraph.cliqueSet_eq_empty_iff]))
      (add norm 0 (by grind only [convexHull_empty]))

  have hfwd : ∀ (R : Finset (Fin b → Bool)) (p : Fin b → Bool), p ∈ R →
      p ∈ R ∩ ({p, fun i => !p i} : Finset (Fin b → Bool)) := by
    clear * -
    intro R p a
    simp_all only [Finset.inter_insert_of_mem, Finset.mem_insert, Finset.mem_inter, Finset.mem_singleton, true_and,
      true_or]

  have hsplit : ∀ (R : Finset (Fin b → Bool)) (p q : Fin b → Bool),
      q ∈ R ∩ ({p, fun i => !p i} : Finset (Fin b → Bool)) →
      q ∈ R ∧ (q = p ∨ q = fun i => !p i) := by
    clear * -
    intro R p q a
    simp_all only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton, and_self]

  have hinv : ∀ (R : Finset (Fin b → Bool)) (p : Fin b → Bool),
      (fun i => !(!p i)) ∈ R → p ∈ R := by
    clear * -
    intro R p a
    simp_all only [Bool.not_not]

  have hmem : ∀ R : Finset (Fin b → Bool), (∀ p ∈ R, (fun i => !p i) ∈ R) →
      ∀ p : Fin b → Bool,
        (p ∈ R ↔ R ∩ ({p, fun i => !p i} : Finset (Fin b → Bool)) ≠ ∅) := by
    intro R hcl p
    constructor
    · intro hp
      exact Finset.ne_empty_of_mem (hfwd R p hp)
    · intro hne
      obtain ⟨q, hq⟩ := Finset.nonempty_iff_ne_empty.mpr hne
      obtain ⟨hqR, hq2⟩ := hsplit R p q hq
      rcases hq2 with rfl | rfl
      · exact hqR
      · exact hinv R p (hcl _ hqR)

  have hiff : ∀ p : Fin b → Bool, p ∈ R₁ ↔ p ∈ R₂ := by
    clear * - hmem hempty hSC' h₁ h₂
    intro p
    simp_all only [ne_eq, implies_true]

  exact Finset.ext hiff
