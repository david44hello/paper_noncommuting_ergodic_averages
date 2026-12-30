-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FreeGroupErgodic.MainDefs
public import FreeGroupErgodic.SubtupleAE
public import FreeGroupErgodic.TwoGenBernoulli

@[expose] public section

open MeasureTheory Filter Topology
open scoped ENNReal BigOperators

namespace FreeGroupErgodic

lemma cyclic_bernoulli_all {k : ℕ} (hk : 2 ≤ k) (g : FreeGen k) (hg : g ≠ 1) :
    IsBernoulliTransform (shiftAct g) (mu hk) := by
  by_cases h : k = 2
  · subst k
    exact prop7_two_gen_bernoulli g hg
  · exact prop6_cyclic_bernoulli_of_ge_three (by omega : 3 ≤ k) hg

lemma proper_subtuple_ae_on_J {k : ℕ} (hk : 2 ≤ k) (J : Finset (Fin k))
    (hJ_ne : J ≠ Finset.univ) (f : Fin k → SignSpace k → ℂ)
    (hf_meas : ∀ i ∈ J, Measurable (f i))
    (hf_bdd : ∀ i ∈ J, ∃ C : ℝ, ∀ x, ‖f i x‖ ≤ C) :
    ∀ᵐ x ∂mu hk, Tendsto (fun N => subtupleAvg (genShift (k := k)) J N f x)
      atTop (𝓝 (∏ i ∈ J, ∫ y, f i y ∂mu hk)) := by
  let g : Fin k → SignSpace k → ℂ := fun i x => if i ∈ J then f i x else 0
  have hg_eq : ∀ i ∈ J, g i = f i := by
    intro i hi
    funext x
    simp [g, hi]
  have hg_meas : ∀ i, Measurable (g i) := by
    intro i
    by_cases hi : i ∈ J
    · rw [hg_eq i hi]
      exact hf_meas i hi
    · simp only [g, if_neg hi]
      exact measurable_const
  have hg_bdd : ∀ i, ∃ C : ℝ, ∀ x, ‖g i x‖ ≤ C := by
    intro i
    by_cases hi : i ∈ J
    · rw [hg_eq i hi]
      exact hf_bdd i hi
    · exact ⟨0, fun x => by simp [g, hi]⟩
  have havg : ∀ (N : ℕ) (x : SignSpace k),
      subtupleAvg genShift J N g x = subtupleAvg genShift J N f x := by
    intro N x
    unfold subtupleAvg
    apply congrArg (fun z : ℂ => (N : ℂ)⁻¹ * z)
    apply Finset.sum_congr rfl
    intro n _
    apply Finset.prod_congr rfl
    intro i hi
    rw [hg_eq i hi]
  have hprod : (∏ i ∈ J, ∫ y, g i y ∂mu hk) =
      ∏ i ∈ J, ∫ y, f i y ∂mu hk := by
    apply Finset.prod_congr rfl
    intro i hi
    rw [hg_eq i hi]
  filter_upwards [proper_subtuple_ae_convergence hk J hJ_ne g hg_meas hg_bdd] with x hx
  simpa only [havg, hprod] using hx

theorem theorem1_main_proof (k : ℕ) (hk : 2 ≤ k) :
    ∃ (X : Type) (_ : MeasurableSpace X) (_ : StandardBorelSpace X)
      (μ : Measure X) (_ : IsProbabilityMeasure μ)
      (act : FreeGen k → X → X),
      let S : Fin k → X → X := fun i x => act (gen i)⁻¹ x
      IsMeasurePreservingAction act μ ∧
      IsMixingAllOrders act μ ∧
      (∀ g : FreeGen k, g ≠ 1 → IsBernoulliTransform (act g) μ) ∧
      (∀ J : Finset (Fin k), J.Nonempty → J ≠ Finset.univ →
        IsBernoulliAction (H := Subgroup.closure (gen '' (J : Set (Fin k))))
          (fun h x => act h.1 x) μ) ∧
      (∀ (f : Fin k → X → ℂ), (∀ i, Measurable (f i)) → (∀ i, ∃ C : ℝ, ∀ x, ‖f i x‖ ≤ C) →
        Tendsto (fun N : ℕ =>
          ∫ x, ‖ordinaryAvg S N f x - ∏ i : Fin k, ∫ y, f i y ∂μ‖ ^ 2 ∂μ)
          atTop (𝓝 0)) ∧
      (∀ (w : ℕ → ℕ → ℝ), IsProbWeights w →
        ∀ (f : Fin k → X → ℂ), (∀ i, Measurable (f i)) → (∀ i, ∃ C : ℝ, ∀ x, ‖f i x‖ ≤ C) →
          Tendsto (fun N : ℕ =>
            ∫ x, ‖weightedAvg S (w N) f x - ∏ i : Fin k, ∫ y, f i y ∂μ‖ ^ 2 ∂μ)
            atTop (𝓝 0)) ∧
      (∀ (J : Finset (Fin k)), J.Nonempty → J ≠ Finset.univ →
        ∀ (f : Fin k → X → ℂ),
          (∀ i ∈ J, Measurable (f i)) → (∀ i ∈ J, ∃ C : ℝ, ∀ x, ‖f i x‖ ≤ C) →
          ∀ᵐ x ∂μ, Tendsto (fun N : ℕ => subtupleAvg S J N f x)
            atTop (𝓝 (∏ i ∈ J, ∫ y, f i y ∂μ))) ∧
      (∃ (f : Fin k → X → ℝ),
        (∀ i : Fin k, Measurable (f i)) ∧
        (∀ i : Fin k, ∀ x : X, f i x = 1 ∨ f i x = -1) ∧
        (∀ᵐ x ∂μ, limsup (fun N : ℕ => ordinaryAvgReal S N f x) atTop = 1) ∧
        (∀ᵐ x ∂μ, liminf (fun N : ℕ => ordinaryAvgReal S N f x) atTop = -1)) := by
  refine ⟨SignSpace k, inferInstance, instStandardBorelSignSpace k,
    mu hk, instIsProbabilityMu hk, shiftAct (k := k), ?_⟩
  exact ⟨⟨shiftAct_one, shiftAct_mul, measurePreserving_shiftAct hk⟩,
    prop3_mixing_all_orders hk,
    cyclic_bernoulli_all hk,
    fun J _ hJ_ne => prop6_proper_subgroup_bernoulli hk J hJ_ne,
    theorem1_part2_ordinary_L2 hk,
    fun _ hw => cor4_weighted_L2_convergence hk hw,
    fun J _ hJ_ne => proper_subtuple_ae_on_J hk J hJ_ne,
    ⟨oscSignFn, theorem1_part3_oscillation hk⟩⟩

end FreeGroupErgodic