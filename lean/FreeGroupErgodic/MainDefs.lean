-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Mathlib.GroupTheory.FreeGroup.Basic
public import Mathlib.MeasureTheory.Constructions.Polish.Basic
public import Mathlib.MeasureTheory.MeasurableSpace.Instances
public import Mathlib.Probability.ProductMeasure
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Standalone Definitions for Theorem 1

Pure Mathlib definitions used in the statement of Theorem 1 of
*Pointwise divergence despite mixing of all orders and norm convergence of multiple ergodic
averages*: the free group `FreeGen k := FreeGroup (Fin k)` on generators `gen i := FreeGroup.of i`,
measure-preserving group actions, mixing of all orders, Bernoulli actions and transformations,
asymptotically diffuse probability weights on positive integers, and weighted, ordinary, and
subtuple multiple ergodic averages.
-/

@[expose] public section

open MeasureTheory Filter Topology
open scoped ENNReal BigOperators

namespace FreeGroupErgodic

/-- The free group `F_k` on `k` generators `Fin k`. -/
abbrev FreeGen (k : ℕ) : Type := FreeGroup (Fin k)

/-- The `i`-th free generator `s_i ∈ F_k`. -/
def gen {k : ℕ} (i : Fin k) : FreeGen k := FreeGroup.of i

/-- A measure-preserving left action of a group `G` on `(X, μ)`. -/
def IsMeasurePreservingAction {G X : Type*} [Group G] [MeasurableSpace X]
    (act : G → X → X) (μ : Measure X) : Prop :=
  (∀ x, act 1 x = x) ∧
  (∀ a b x, act (a * b) x = act a (act b x)) ∧
  (∀ g, MeasurePreserving (act g) μ μ)

/-- Mixing of every order: for every finite tuple of bounded Borel-measurable complex functions,
the integral of the product of their left translates `(a_l • f_l)(x) = f_l(a_l⁻¹ x)` converges to
the product of the integrals whenever the pairwise ratios `a_l⁻¹ a_{l'}` leave every finite subset
of `G`. -/
def IsMixingAllOrders {G X : Type*} [Group G] [MeasurableSpace X]
    (act : G → X → X) (μ : Measure X) : Prop :=
  ∀ (r : ℕ) (f : Fin r → X → ℂ),
    (∀ l, Measurable (f l)) →
    (∀ l, ∃ C : ℝ, ∀ x, ‖f l x‖ ≤ C) →
    ∀ ε > 0, ∃ K : Finset G, ∀ a : Fin r → G,
      (∀ l₁ l₂, l₁ ≠ l₂ → (a l₁)⁻¹ * a l₂ ∉ K) →
      ‖(∫ x, ∏ l, f l (act (a l)⁻¹ x) ∂μ) - ∏ l, ∫ x, f l x ∂μ‖ < ε

/-- Left Bernoulli shift on `H → B`. -/
def bernoulliShift {H B : Type*} [Group H] (h : H) (ω : H → B) : H → B :=
  fun g => ω (h⁻¹ * g)

/-- A measure-preserving action of `H` on `(X, μ)` is a Bernoulli action (measurably isomorphic
mod 0 to the left shift on a product of independent copies of a fixed standard probability space
`(B, β)` indexed by `H`). -/
def IsBernoulliAction {H X : Type*} [Group H] [MeasurableSpace X]
    (act : H → X → X) (μ : Measure X) : Prop :=
  ∃ (B : Type) (_ : MeasurableSpace B) (_ : StandardBorelSpace B)
    (β : Measure B) (_ : IsProbabilityMeasure β)
    (φ : X → H → B) (ψ : (H → B) → X),
    MeasurePreserving φ μ (Measure.infinitePi fun _ : H => β) ∧
    MeasurePreserving ψ (Measure.infinitePi fun _ : H => β) μ ∧
    (∀ᵐ x ∂μ, ψ (φ x) = x) ∧
    (∀ᵐ ω ∂(Measure.infinitePi fun _ : H => β), φ (ψ ω) = ω) ∧
    (∀ h : H, ∀ᵐ x ∂μ, φ (act h x) = bernoulliShift h (φ x))

/-- A single measure-preserving transformation `T` on `(X, μ)` is a Bernoulli transformation
(measurably isomorphic mod 0 to the two-sided shift on `ℤ → B` for a standard probability space
`(B, β)`). -/
def IsBernoulliTransform {X : Type*} [MeasurableSpace X]
    (T : X → X) (μ : Measure X) : Prop :=
  ∃ (B : Type) (_ : MeasurableSpace B) (_ : StandardBorelSpace B)
    (β : Measure B) (_ : IsProbabilityMeasure β)
    (φ : X → ℤ → B) (ψ : (ℤ → B) → X),
    MeasurePreserving φ μ (Measure.infinitePi fun _ : ℤ => β) ∧
    MeasurePreserving ψ (Measure.infinitePi fun _ : ℤ => β) μ ∧
    (∀ᵐ x ∂μ, ψ (φ x) = x) ∧
    (∀ᵐ ω ∂(Measure.infinitePi fun _ : ℤ => β), φ (ψ ω) = ω) ∧
    (∀ᵐ x ∂μ, φ (T x) = fun n => φ x (n - 1))

/-- Deterministic probability weights on positive integers whose maximum atom tends to `0`. -/
def IsProbWeights (w : ℕ → ℕ → ℝ) : Prop :=
  (∀ N n, 0 ≤ w N n) ∧
  (∀ N, w N 0 = 0) ∧
  (∀ N, Summable (w N)) ∧
  (∀ N, ∑' n, w N n = 1) ∧
  (∀ ε > 0, ∀ᶠ N in atTop, ∀ n, w N n < ε)

/-- Weighted multiple ergodic average `∑_{n ≥ 0} w(n) ∏_{i=1}^k f_i(S_i^n x)`
(equaling `∑_{n ≥ 1}` when `w 0 = 0`, as enforced by `IsProbWeights`). -/
noncomputable def weightedAvg {k : ℕ} {X : Type*} (S : Fin k → X → X) (w : ℕ → ℝ)
    (f : Fin k → X → ℂ) (x : X) : ℂ :=
  ∑' n : ℕ, (w n : ℂ) * ∏ i : Fin k, f i ((S i)^[n] x)

/-- Ordinary multiple ergodic average `A_N(x) = (1/N) ∑_{n=1}^N ∏_{i=1}^k f_i(S_i^n x)` (complex). -/
noncomputable def ordinaryAvg {k : ℕ} {X : Type*} (S : Fin k → X → X) (N : ℕ)
    (f : Fin k → X → ℂ) (x : X) : ℂ :=
  (N : ℂ)⁻¹ * ∑ n ∈ Finset.Icc 1 N, ∏ i : Fin k, f i ((S i)^[n] x)

/-- Ordinary multiple ergodic average `A_N(x) = (1/N) ∑_{n=1}^N ∏_{i=1}^k f_i(S_i^n x)` (real). -/
noncomputable def ordinaryAvgReal {k : ℕ} {X : Type*} (S : Fin k → X → X) (N : ℕ)
    (f : Fin k → X → ℝ) (x : X) : ℝ :=
  (N : ℝ)⁻¹ * ∑ n ∈ Finset.Icc 1 N, ∏ i : Fin k, f i ((S i)^[n] x)

/-- Ordinary multiple ergodic average along a subset `J ⊂ {1, ..., k}` of generators. -/
noncomputable def subtupleAvg {k : ℕ} {X : Type*} (S : Fin k → X → X) (J : Finset (Fin k))
    (N : ℕ) (f : Fin k → X → ℂ) (x : X) : ℂ :=
  (N : ℂ)⁻¹ * ∑ n ∈ Finset.Icc 1 N, ∏ i ∈ J, f i ((S i)^[n] x)

end FreeGroupErgodic
