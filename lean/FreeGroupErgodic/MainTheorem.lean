-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FreeGroupErgodic.MainDefs
import FreeGroupErgodic.Theorem1Main

@[expose] public section

open MeasureTheory Filter Topology
open scoped ENNReal BigOperators

namespace FreeGroupErgodic

/-- **Theorem 1**: For every integer `k ≥ 2`, there exists a standard probability space `(X, μ)`
and a measure-preserving left action `act` of the free group `F_k` on generators `s_1, ..., s_k`
(writing `S_i x = act (gen i)⁻¹ x`) such that:
1. `act` is mixing of every order; every nonidentity element `g ≠ 1` acts as a Bernoulli
   transformation; and for every nonempty proper subset `J ⊂ {1, ..., k}`, the subgroup generated
   by `{s_i : i ∈ J}` acts as a Bernoulli shift.
2. For every `k`-tuple of bounded Borel-measurable complex functions `f_1, ..., f_k : X → ℂ`,
   the ordinary multiple ergodic averages `ordinaryAvg S N f` converge in `L^2(μ)` to
   `∏ i, ∫ f_i dμ`; more generally, for any sequence `w` of probability weights on positive integers
   satisfying `IsProbWeights w`, the weighted averages `weightedAvg S (w N) f` converge in `L^2(μ)`
   to `∏ i, ∫ f_i dμ`; and for every nonempty proper subset `J ⊂ {1, ..., k}` and bounded
   Borel-measurable functions `f_i : X → ℂ` (`i ∈ J`), the ordinary subtuple averages
   `subtupleAvg S J N f` converge `μ`-almost everywhere to `∏ i ∈ J, ∫ f_i dμ`.
3. There exists a `k`-tuple of Borel-measurable functions `f_1, ..., f_k : X → ℝ` taking values in
   `{-1, 1}` such that `μ`-almost everywhere `limsup_{N → ∞} A_N(x) = 1` and
   `liminf_{N → ∞} A_N(x) = -1`. -/
theorem theorem1_main (k : ℕ) (hk : 2 ≤ k) :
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
        (∀ᵐ x ∂μ, liminf (fun N : ℕ => ordinaryAvgReal S N f x) atTop = -1)) :=
  theorem1_main_proof k hk

end FreeGroupErgodic
