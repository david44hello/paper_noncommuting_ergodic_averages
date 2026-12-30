-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FreeGroupErgodic.Defs
public import FreeGroupErgodic.IncidenceForest
public import FreeGroupErgodic.FourierHaar
public import FreeGroupErgodic.MixingAndNorm
public import FreeGroupErgodic.TreeBernoulli
public import Mathlib.Dynamics.BirkhoffSum.Maximal
public import Mathlib.MeasureTheory.Integral.Pi

@[expose] public section

open scoped BigOperators ENNReal
open MeasureTheory Filter Topology

namespace FreeGroupErgodic

/-! ### Part 1: Independence of Disjoint Finite Coordinate Blocks under `Measure.infinitePi` -/

/-- If `S₁, S₂ : Finset I` are disjoint, then `x ↦ (S₁.restrict x, S₂.restrict x)` pushes
`Measure.infinitePi ν` forward to `(Measure.pi (fun i : S₁ => ν i)).prod (Measure.pi (fun i : S₂ => ν i))`. -/
lemma infinitePi_map_pair_restrict {I A : Type*} [MeasurableSpace A]
    (ν : I → Measure A) [∀ i, IsProbabilityMeasure (ν i)]
    {S₁ S₂ : Finset I} (hdisj : Disjoint S₁ S₂) :
    Measure.map (fun x : I → A => (S₁.restrict x, S₂.restrict x)) (Measure.infinitePi ν) =
      (Measure.pi (fun i : S₁ => ν i)).prod (Measure.pi (fun i : S₂ => ν i)) := by
  classical
  let e : (↥(S₁ ∪ S₂) → A) ≃ᵐ (S₁ → A) × (S₂ → A) :=
    { toFun := fun v => (fun i => v ⟨i.1, Finset.mem_union_left S₂ i.2⟩,
                         fun i => v ⟨i.1, Finset.mem_union_right S₁ i.2⟩)
      invFun := fun uv i =>
        if h1 : i.1 ∈ S₁ then uv.1 ⟨i.1, h1⟩
        else uv.2 ⟨i.1, (Finset.mem_union.mp i.2).resolve_left h1⟩
      left_inv := fun v => by
        funext ⟨i, hi⟩
        dsimp only
        split_ifs with h1 <;> rfl
      right_inv := fun ⟨u, v⟩ => by
        apply Prod.ext
        · funext ⟨i, hi⟩; simp [hi]
        · funext ⟨i, hi⟩
          have hnot : i ∉ S₁ := Finset.disjoint_right.mp hdisj hi
          simp [hnot]
      measurable_toFun := Measurable.prodMk
        (Measurable.of_eval fun i => measurable_pi_apply (⟨i.1, Finset.mem_union_left S₂ i.2⟩ : ↥(S₁ ∪ S₂)))
        (Measurable.of_eval fun i => measurable_pi_apply (⟨i.1, Finset.mem_union_right S₁ i.2⟩ : ↥(S₁ ∪ S₂)))
      measurable_invFun := Measurable.of_eval fun i => by
        dsimp only [Equiv.coe_fn_symm_mk]
        by_cases h1 : i.1 ∈ S₁
        · have heq : (fun uv : (S₁ → A) × (S₂ → A) =>
              if h1 : i.1 ∈ S₁ then uv.1 ⟨i.1, h1⟩ else uv.2 ⟨i.1, (Finset.mem_union.mp i.2).resolve_left h1⟩) =
              fun uv => uv.1 ⟨i.1, h1⟩ := by funext uv; simp [h1]
          rw [heq]; exact (measurable_pi_apply (⟨i.1, h1⟩ : S₁)).comp measurable_fst
        · have heq : (fun uv : (S₁ → A) × (S₂ → A) =>
              if h1 : i.1 ∈ S₁ then uv.1 ⟨i.1, h1⟩ else uv.2 ⟨i.1, (Finset.mem_union.mp i.2).resolve_left h1⟩) =
              fun uv => uv.2 ⟨i.1, (Finset.mem_union.mp i.2).resolve_left h1⟩ := by funext uv; simp [h1]
          rw [heq]; exact (measurable_pi_apply (⟨i.1, (Finset.mem_union.mp i.2).resolve_left h1⟩ : S₂)).comp measurable_snd }
  have hcomp : (fun x : I → A => (S₁.restrict x, S₂.restrict x)) = e ∘ (S₁ ∪ S₂).restrict := by
    funext x; rfl
  rw [hcomp, ← Measure.map_map e.measurable (Finset.measurable_restrict _),
    Measure.infinitePi_map_restrict]
  -- Show `Measure.map e.symm ((Measure.pi ...).prod (Measure.pi ...)) = Measure.pi (fun i : ↥(S₁ ∪ S₂) => ν i)`.
  have hsymm : Measure.map e.symm
      ((Measure.pi (fun i : S₁ => ν i)).prod (Measure.pi (fun i : S₂ => ν i))) =
      Measure.pi (fun i : ↥(S₁ ∪ S₂) => ν i) := by
    symm
    refine Measure.pi_eq fun s hs => ?_
    rw [Measure.map_apply e.symm.measurable (MeasurableSet.univ_pi hs)]
    let s₁ : S₁ → Set A := fun i => s ⟨i.1, Finset.mem_union_left S₂ i.2⟩
    let s₂ : S₂ → Set A := fun i => s ⟨i.1, Finset.mem_union_right S₁ i.2⟩
    have hpre : e.symm ⁻¹' Set.univ.pi s = (Set.univ.pi s₁) ×ˢ (Set.univ.pi s₂) := by
      ext ⟨u, v⟩
      simp only [Set.mem_preimage, Set.mem_univ_pi, Set.mem_prod, e, MeasurableEquiv.symm_mk,
        MeasurableEquiv.coe_mk, Equiv.coe_fn_symm_mk, s₁, s₂]
      constructor
      · intro h
        refine ⟨fun i => ?_, fun i => ?_⟩
        · have := h ⟨i.1, Finset.mem_union_left S₂ i.2⟩
          simpa [i.2] using this
        · have hnot : i.1 ∉ S₁ := Finset.disjoint_right.mp hdisj i.2
          have := h ⟨i.1, Finset.mem_union_right S₁ i.2⟩
          simpa [hnot] using this
      · rintro ⟨h1, h2⟩ ⟨i, hi⟩
        by_cases hi1 : i ∈ S₁
        · simp only [hi1, ↓reduceDIte]; exact h1 ⟨i, hi1⟩
        · simp only [hi1, ↓reduceDIte]; exact h2 ⟨i, (Finset.mem_union.mp hi).resolve_left hi1⟩
    rw [hpre, Measure.prod_prod, Measure.pi_pi, Measure.pi_pi]
    -- Re-index both sides onto `S₁ ∪ S₂` using `Finset.prod_union hdisj`.
    let g : I → ℝ≥0∞ := fun i => if hi : i ∈ S₁ ∪ S₂ then ν i (s ⟨i, hi⟩) else 1
    have hL : (∏ i : S₁, ν i.1 (s₁ i)) = ∏ i ∈ S₁, g i := by
      rw [← Finset.prod_attach S₁]
      refine Finset.prod_congr rfl fun ⟨i, hi⟩ _ => ?_
      have hiU : i ∈ S₁ ∪ S₂ := Finset.mem_union_left S₂ hi
      dsimp only [g, s₁]; rw [dif_pos hiU]
    have hR : (∏ i : S₂, ν i.1 (s₂ i)) = ∏ i ∈ S₂, g i := by
      rw [← Finset.prod_attach S₂]
      refine Finset.prod_congr rfl fun ⟨i, hi⟩ _ => ?_
      have hiU : i ∈ S₁ ∪ S₂ := Finset.mem_union_right S₁ hi
      dsimp only [g, s₂]; rw [dif_pos hiU]
    have hU : (∏ i : ↥(S₁ ∪ S₂), ν i.1 (s i)) = ∏ i ∈ S₁ ∪ S₂, g i := by
      rw [← Finset.prod_attach (S₁ ∪ S₂)]
      refine Finset.prod_congr rfl fun ⟨i, hi⟩ _ => ?_
      dsimp only [g]; rw [dif_pos hi]
    rw [hL, hR, hU, ← Finset.prod_union hdisj]
  rw [← hsymm, Measure.map_map e.measurable e.symm.measurable]
  have hid : (e : (↥(S₁ ∪ S₂) → A) → (S₁ → A) × (S₂ → A)) ∘ e.symm = id := by
    funext uv; exact e.apply_symm_apply uv
  rw [hid, Measure.map_id]

/-- Two bounded measurable functions depending on disjoint finite coordinate blocks of
`Measure.infinitePi ν` have factorizing product integral. -/
lemma integral_mul_eq_mul_integral_of_disjoint_coords
    {I A : Type*} [MeasurableSpace A] [Nonempty A]
    (ν : I → Measure A) [∀ i, IsProbabilityMeasure (ν i)]
    {S₁ S₂ : Finset I} (hdisj : Disjoint S₁ S₂)
    {F₁ F₂ : (I → A) → ℂ} (hF₁m : Measurable F₁) (hF₂m : Measurable F₂)
    (hF₁b : ∃ C : ℝ, ∀ x, ‖F₁ x‖ ≤ C) (hF₂b : ∃ C : ℝ, ∀ x, ‖F₂ x‖ ≤ C)
    (hF₁d : ∀ x y, (∀ i ∈ S₁, x i = y i) → F₁ x = F₁ y)
    (hF₂d : ∀ x y, (∀ i ∈ S₂, x i = y i) → F₂ x = F₂ y) :
    ∫ x, F₁ x * F₂ x ∂Measure.infinitePi ν =
      (∫ x, F₁ x ∂Measure.infinitePi ν) * (∫ x, F₂ x ∂Measure.infinitePi ν) := by
  classical
  let a₀ : A := Classical.arbitrary A
  let extFn (S : Finset I) (v : S → A) : I → A := fun i => if hi : i ∈ S then v ⟨i, hi⟩ else a₀
  have hext_meas : ∀ S : Finset I, Measurable (extFn S) := fun S =>
    Measurable.of_eval fun i => by
      by_cases hi : i ∈ S
      · simp only [extFn, hi, ↓reduceDIte]; exact measurable_pi_apply (⟨i, hi⟩ : S)
      · simp only [extFn, hi, ↓reduceDIte]; exact measurable_const
  let f₁ : (S₁ → A) → ℂ := F₁ ∘ extFn S₁
  let f₂ : (S₂ → A) → ℂ := F₂ ∘ extFn S₂
  have hf₁m : Measurable f₁ := hF₁m.comp (hext_meas S₁)
  have hf₂m : Measurable f₂ := hF₂m.comp (hext_meas S₂)
  have hF₁eq : ∀ x, F₁ x = f₁ (S₁.restrict x) := fun x =>
    hF₁d x (extFn S₁ (S₁.restrict x)) fun i hi => by simp [extFn, hi, Finset.restrict_def]
  have hF₂eq : ∀ x, F₂ x = f₂ (S₂.restrict x) := fun x =>
    hF₂d x (extFn S₂ (S₂.restrict x)) fun i hi => by simp [extFn, hi, Finset.restrict_def]
  let pRes : (I → A) → (S₁ → A) × (S₂ → A) := fun x => (S₁.restrict x, S₂.restrict x)
  have hpRes_meas : Measurable pRes := (Finset.measurable_restrict S₁).prodMk (Finset.measurable_restrict S₂)
  have hL : ∫ x, F₁ x * F₂ x ∂Measure.infinitePi ν =
      ∫ uv, f₁ uv.1 * f₂ uv.2 ∂((Measure.pi fun i : S₁ => ν i).prod (Measure.pi fun i : S₂ => ν i)) := by
    rw [← infinitePi_map_pair_restrict ν hdisj]
    have hmap := integral_map (μ := Measure.infinitePi ν) (φ := pRes)
      (f := fun uv : (S₁ → A) × (S₂ → A) => f₁ uv.1 * f₂ uv.2)
      hpRes_meas.aemeasurable ((hf₁m.comp measurable_fst).mul (hf₂m.comp measurable_snd)).aestronglyMeasurable
    rw [hmap]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    simp only [pRes, hF₁eq x, hF₂eq x]
  have h1 : ∫ x, F₁ x ∂Measure.infinitePi ν = ∫ u, f₁ u ∂Measure.pi (fun i : S₁ => ν i) := by
    rw [← Measure.infinitePi_map_restrict (μ := ν) (I := S₁),
      integral_map (Finset.measurable_restrict S₁).aemeasurable hf₁m.aestronglyMeasurable]
    exact integral_congr_ae (ae_of_all _ hF₁eq)
  have h2 : ∫ x, F₂ x ∂Measure.infinitePi ν = ∫ v, f₂ v ∂Measure.pi (fun i : S₂ => ν i) := by
    rw [← Measure.infinitePi_map_restrict (μ := ν) (I := S₂),
      integral_map (Finset.measurable_restrict S₂).aemeasurable hf₂m.aestronglyMeasurable]
    exact integral_congr_ae (ae_of_all _ hF₂eq)
  rw [hL, MeasureTheory.integral_prod_mul, h1, h2]

/-- Product-of-`infinitePi` version via Fubini: two bounded measurable functions on `(I₁ → A₁) × (I₂ → A₂)`
depending on disjoint coordinate blocks in BOTH factors have factorizing product integral. -/
lemma integral_mul_eq_mul_integral_prod_infinitePi
    {I₁ A₁ I₂ A₂ : Type*} [MeasurableSpace A₁] [MeasurableSpace A₂] [Nonempty A₁] [Nonempty A₂]
    (ν₁ : I₁ → Measure A₁) (ν₂ : I₂ → Measure A₂)
    [∀ i, IsProbabilityMeasure (ν₁ i)] [∀ j, IsProbabilityMeasure (ν₂ j)]
    {S₁p S₂p : Finset I₁} {S₁r S₂r : Finset I₂}
    (hdp : Disjoint S₁p S₂p) (hdr : Disjoint S₁r S₂r)
    {F₁ F₂ : (I₁ → A₁) × (I₂ → A₂) → ℂ}
    (hF₁m : Measurable F₁) (hF₂m : Measurable F₂)
    (hF₁b : ∃ C : ℝ, ∀ pr, ‖F₁ pr‖ ≤ C) (hF₂b : ∃ C : ℝ, ∀ pr, ‖F₂ pr‖ ≤ C)
    (hF₁d : ∀ p₁ p₂ r₁ r₂, (∀ i ∈ S₁p, p₁ i = p₂ i) → (∀ j ∈ S₁r, r₁ j = r₂ j) → F₁ (p₁, r₁) = F₁ (p₂, r₂))
    (hF₂d : ∀ p₁ p₂ r₁ r₂, (∀ i ∈ S₂p, p₁ i = p₂ i) → (∀ j ∈ S₂r, r₁ j = r₂ j) → F₂ (p₁, r₁) = F₂ (p₂, r₂)) :
    ∫ pr, F₁ pr * F₂ pr ∂((Measure.infinitePi ν₁).prod (Measure.infinitePi ν₂)) =
      (∫ pr, F₁ pr ∂((Measure.infinitePi ν₁).prod (Measure.infinitePi ν₂))) *
      (∫ pr, F₂ pr ∂((Measure.infinitePi ν₁).prod (Measure.infinitePi ν₂))) := by
  let μ₁ := Measure.infinitePi ν₁
  let μ₂ := Measure.infinitePi ν₂
  rcases hF₁b with ⟨C₁, hC₁⟩
  rcases hF₂b with ⟨C₂, hC₂⟩
  have hC₁nn : 0 ≤ max C₁ 0 := le_max_right _ _
  have hC₂nn : 0 ≤ max C₂ 0 := le_max_right _ _
  have hI₁ : Integrable F₁ (μ₁.prod μ₂) :=
    Integrable.of_bound hF₁m.aestronglyMeasurable (max C₁ 0)
      (ae_of_all _ fun pr => (hC₁ pr).trans (le_max_left _ _))
  have hI₂ : Integrable F₂ (μ₁.prod μ₂) :=
    Integrable.of_bound hF₂m.aestronglyMeasurable (max C₂ 0)
      (ae_of_all _ fun pr => (hC₂ pr).trans (le_max_left _ _))
  have hI₁₂ : Integrable (fun pr => F₁ pr * F₂ pr) (μ₁.prod μ₂) :=
    Integrable.of_bound (hF₁m.mul hF₂m).aestronglyMeasurable (max C₁ 0 * max C₂ 0)
      (ae_of_all _ fun pr => by
        rw [norm_mul]
        exact mul_le_mul ((hC₁ pr).trans (le_max_left _ _)) ((hC₂ pr).trans (le_max_left _ _))
          (norm_nonneg _) hC₁nn)
  rw [MeasureTheory.integral_prod _ hI₁₂, MeasureTheory.integral_prod _ hI₁, MeasureTheory.integral_prod _ hI₂]
  have hinner : ∀ p : I₁ → A₁,
      (∫ r, F₁ (p, r) * F₂ (p, r) ∂μ₂) = (∫ r, F₁ (p, r) ∂μ₂) * (∫ r, F₂ (p, r) ∂μ₂) := fun p =>
    integral_mul_eq_mul_integral_of_disjoint_coords ν₂ hdr
      (hF₁m.comp (measurable_const.prodMk measurable_id))
      (hF₂m.comp (measurable_const.prodMk measurable_id))
      ⟨C₁, fun r => hC₁ (p, r)⟩ ⟨C₂, fun r => hC₂ (p, r)⟩
      (fun r₁ r₂ hr => hF₁d p p r₁ r₂ (fun _ _ => rfl) hr)
      (fun r₁ r₂ hr => hF₂d p p r₁ r₂ (fun _ _ => rfl) hr)
  simp_rw [hinner]
  refine integral_mul_eq_mul_integral_of_disjoint_coords ν₁ hdp ?_ ?_ ?_ ?_ ?_ ?_
  · exact (StronglyMeasurable.integral_prod_right (f := Function.curry F₁) (ν := μ₂)
      hF₁m.stronglyMeasurable).measurable
  · exact (StronglyMeasurable.integral_prod_right (f := Function.curry F₂) (ν := μ₂)
      hF₂m.stronglyMeasurable).measurable
  · refine ⟨max C₁ 0, fun p => ?_⟩
    calc ‖∫ r, F₁ (p, r) ∂μ₂‖ ≤ ∫ r, ‖F₁ (p, r)‖ ∂μ₂ := norm_integral_le_integral_norm _
      _ ≤ ∫ _r, max C₁ 0 ∂μ₂ := integral_mono_of_nonneg (ae_of_all _ fun _ => norm_nonneg _)
          (integrable_const _) (ae_of_all _ fun r => (hC₁ (p, r)).trans (le_max_left _ _))
      _ = max C₁ 0 := by simp [μ₂]
  · refine ⟨max C₂ 0, fun p => ?_⟩
    calc ‖∫ r, F₂ (p, r) ∂μ₂‖ ≤ ∫ r, ‖F₂ (p, r)‖ ∂μ₂ := norm_integral_le_integral_norm _
      _ ≤ ∫ _r, max C₂ 0 ∂μ₂ := integral_mono_of_nonneg (ae_of_all _ fun _ => norm_nonneg _)
          (integrable_const _) (ae_of_all _ fun r => (hC₂ (p, r)).trans (le_max_left _ _))
      _ = max C₂ 0 := by simp [μ₂]
  · intro p₁ p₂ hp
    refine integral_congr_ae (ae_of_all _ fun r => hF₁d p₁ p₂ r r hp (fun _ _ => rfl))
  · intro p₁ p₂ hp
    refine integral_congr_ae (ae_of_all _ fun r => hF₂d p₁ p₂ r r hp (fun _ _ => rfl))

/-- Finite-family independence under `(Measure.infinitePi ν₁).prod (Measure.infinitePi ν₂)` by induction. -/
lemma integral_finset_prod_eq_prod_integral_prod_infinitePi
    {J I₁ A₁ I₂ A₂ : Type*} [DecidableEq J] [MeasurableSpace A₁] [MeasurableSpace A₂] [Nonempty A₁] [Nonempty A₂]
    (ν₁ : I₁ → Measure A₁) (ν₂ : I₂ → Measure A₂)
    [∀ i, IsProbabilityMeasure (ν₁ i)] [∀ j, IsProbabilityMeasure (ν₂ j)]
    (s : Finset J) (Sp : J → Finset I₁) (Sr : J → Finset I₂)
    (hdp : ∀ j₁ ∈ s, ∀ j₂ ∈ s, j₁ ≠ j₂ → Disjoint (Sp j₁) (Sp j₂))
    (hdr : ∀ j₁ ∈ s, ∀ j₂ ∈ s, j₁ ≠ j₂ → Disjoint (Sr j₁) (Sr j₂))
    (F : J → (I₁ → A₁) × (I₂ → A₂) → ℂ)
    (hFm : ∀ j ∈ s, Measurable (F j))
    (hFb : ∀ j ∈ s, ∃ C : ℝ, ∀ pr, ‖F j pr‖ ≤ C)
    (hFd : ∀ j ∈ s, ∀ p₁ p₂ r₁ r₂, (∀ i ∈ Sp j, p₁ i = p₂ i) → (∀ u ∈ Sr j, r₁ u = r₂ u) → F j (p₁, r₁) = F j (p₂, r₂)) :
    ∫ pr, ∏ j ∈ s, F j pr ∂((Measure.infinitePi ν₁).prod (Measure.infinitePi ν₂)) =
      ∏ j ∈ s, ∫ pr, F j pr ∂((Measure.infinitePi ν₁).prod (Measure.infinitePi ν₂)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    have hdp_t : ∀ j₁ ∈ t, ∀ j₂ ∈ t, j₁ ≠ j₂ → Disjoint (Sp j₁) (Sp j₂) :=
      fun j₁ h1 j₂ h2 hne => hdp j₁ (Finset.mem_insert_of_mem h1) j₂ (Finset.mem_insert_of_mem h2) hne
    have hdr_t : ∀ j₁ ∈ t, ∀ j₂ ∈ t, j₁ ≠ j₂ → Disjoint (Sr j₁) (Sr j₂) :=
      fun j₁ h1 j₂ h2 hne => hdr j₁ (Finset.mem_insert_of_mem h1) j₂ (Finset.mem_insert_of_mem h2) hne
    have hdisj_p : Disjoint (Sp a) (t.biUnion Sp) := by
      rw [Finset.disjoint_biUnion_right]
      intro j hj
      exact hdp a (Finset.mem_insert_self a t) j (Finset.mem_insert_of_mem hj) (fun heq => ha (heq ▸ hj))
    have hdisj_r : Disjoint (Sr a) (t.biUnion Sr) := by
      rw [Finset.disjoint_biUnion_right]
      intro j hj
      exact hdr a (Finset.mem_insert_self a t) j (Finset.mem_insert_of_mem hj) (fun heq => ha (heq ▸ hj))
    have hprod_bdd : ∃ C : ℝ, ∀ pr, ‖∏ j ∈ t, F j pr‖ ≤ C := by
      choose Cf hCf using fun j : t => hFb j.1 (Finset.mem_insert_of_mem j.2)
      refine ⟨∏ j : t, max (Cf j) 0, fun pr => ?_⟩
      rw [norm_prod, ← Finset.prod_attach t]
      exact real_prod_le_prod t.attach _ _ (fun _ _ => norm_nonneg _)
        (fun j _ => (hCf j pr).trans (le_max_left _ _))
    simp_rw [Finset.prod_insert ha]
    rw [integral_mul_eq_mul_integral_prod_infinitePi ν₁ ν₂ hdisj_p hdisj_r
        (hFm a (Finset.mem_insert_self a t))
        (Finset.measurable_prod t fun j hj => hFm j (Finset.mem_insert_of_mem hj))
        (hFb a (Finset.mem_insert_self a t))
        hprod_bdd
        (hFd a (Finset.mem_insert_self a t))
        (fun p₁ p₂ r₁ r₂ hp hr => Finset.prod_congr rfl fun j hj =>
          hFd j (Finset.mem_insert_of_mem hj) p₁ p₂ r₁ r₂
            (fun i hi => hp i (Finset.mem_biUnion.mpr ⟨j, hj, hi⟩))
            (fun u hu => hr u (Finset.mem_biUnion.mpr ⟨j, hj, hu⟩))),
      ih hdp_t hdr_t
        (fun j hj => hFm j (Finset.mem_insert_of_mem hj))
        (fun j hj => hFb j (Finset.mem_insert_of_mem hj))
        (fun j hj => hFd j (Finset.mem_insert_of_mem hj))]

/-! ### Part 2: Free-Group Word Length Separation for Generator Powers -/

/-- Exact word length of `(gen i)^d` in `F_k`. -/
lemma toWord_length_gen_zpow {k : ℕ} (i : Fin k) (d : ℤ) :
    ((gen i) ^ d).toWord.length = d.natAbs := by
  cases d with
  | ofNat n =>
    change ((gen i) ^ (n : ℤ)).toWord.length = n
    rw [← mk_replicate_true i n, FreeGroup.toWord_mk,
      FreeGroup.IsReduced.reduce_eq (List.isChain_replicate_of_rel _ (by simp))]
    simp
  | negSucc n =>
    rw [← mk_replicate_false i n, FreeGroup.toWord_mk,
      FreeGroup.IsReduced.reduce_eq (List.isChain_replicate_of_rel _ (by simp))]
    simp

/-- For distinct generators `i ≠ j` and nonzero integers `a, b`, the reduced word of
`(gen j)^a * (gen i)^b` has length `|a| + |b|`. -/
lemma toWord_length_gen_zpow_mul_ne {k : ℕ} {i j : Fin k} (hij : j ≠ i) {a b : ℤ}
    (ha : a ≠ 0) (hb : b ≠ 0) :
    ((gen j) ^ a * (gen i) ^ b).toWord.length = a.natAbs + b.natAbs := by
  have ⟨hne_a, hmem_a⟩ := zpow_gen_toWord_spec j ha
  have ⟨hne_b, hmem_b⟩ := zpow_gen_toWord_spec i hb
  have hcat_red : FreeGroup.IsReduced (((gen j) ^ a).toWord ++ ((gen i) ^ b).toWord) := by
    rw [FreeGroup.IsReduced, List.isChain_append]
    refine ⟨FreeGroup.isReduced_toWord, FreeGroup.isReduced_toWord, fun p hp q hq => ?_⟩
    have hpj : p.1 = j := hmem_a p (List.mem_of_getLast? hp)
    have hqi : q.1 = i := hmem_b q (List.mem_of_head? hq)
    intro heq; exact False.elim (hij (by rw [← hpj, heq, hqi]))
  have hmk : (gen j) ^ a * (gen i) ^ b =
      FreeGroup.mk (((gen j) ^ a).toWord ++ ((gen i) ^ b).toWord) := by
    conv_lhs => rw [← FreeGroup.mk_toWord (x := (gen j) ^ a), ← FreeGroup.mk_toWord (x := (gen i) ^ b)]
    rfl
  rw [hmk, FreeGroup.toWord_mk, FreeGroup.IsReduced.reduce_eq hcat_red, List.length_append,
    toWord_length_gen_zpow, toWord_length_gen_zpow]

/-- Lower bound on `((gen j)^(-n₂) * (gen i)^(n₁)).toWord.length` for `n₁, n₂ ≥ 1`:
at least `|n₁ - n₂|` for all `i, j`, and equal to `n₂ + n₁` whenever `i ≠ j`. -/
lemma toWord_length_gen_ratio_ge {k : ℕ} (i j : Fin k) {n₁ n₂ : ℕ} (hn₁ : 1 ≤ n₁) (hn₂ : 1 ≤ n₂) :
    ((n₁ : ℤ) - (n₂ : ℤ)).natAbs ≤ ((gen j) ^ (-(n₂ : ℤ)) * (gen i) ^ (n₁ : ℤ)).toWord.length := by
  by_cases hij : j = i
  · subst hij
    rw [← zpow_add, show -(n₂ : ℤ) + (n₁ : ℤ) = (n₁ : ℤ) - (n₂ : ℤ) by ring, toWord_length_gen_zpow]
  · rw [toWord_length_gen_zpow_mul_ne hij (by omega) (by omega)]
    have h1 : (-(n₂ : ℤ)).natAbs = n₂ := by omega
    have h2 : ((n₁ : ℤ)).natAbs = n₁ := by omega
    omega

/-! ### Part 3: Almost-Everywhere Convergence for Bounded Cylinder Functions -/

/-- Helper: `genShift i` iterated `n` times equals `shiftAct ((gen i)^n)⁻¹`. -/
lemma genShift_iterate_eq {k : ℕ} (i : Fin k) (n : ℕ) (x : SignSpace k) :
    (genShift i)^[n] x = shiftAct ((gen i) ^ (n : ℤ))⁻¹ x := by
  induction n with
  | zero => simp [shiftAct_one]
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, genShift, ← shiftAct_mul]
    congr 2
    rw [zpow_natCast, zpow_natCast, ← mul_inv_rev, ← pow_succ]

/-- **Core cylinder a.e. convergence**: for any proper subset `J ⊂ Fin k` and bounded cylinder
functions `g_i : SignSpace k → ℂ`, the subtuple ergodic averages converge `μ`-almost everywhere
to `∏_{i ∈ J} ∫ g_i dμ`. -/
theorem proper_subtuple_ae_convergence_cylinder {k : ℕ} (hk : 2 ≤ k)
    (J : Finset (Fin k)) (hJ_ne : J ≠ Finset.univ)
    (g : Fin k → SignSpace k → ℂ)
    (F : Fin k → Finset (Coord k))
    (hg_cyl : ∀ i, IsCylinderFn (F i) (g i))
    (hg_bdd : ∀ i, ∃ C : ℝ, ∀ x, ‖g i x‖ ≤ C) :
    ∀ᵐ x ∂mu hk,
      Tendsto (fun N => subtupleAvg (genShift (k := k)) J N g x) atTop
        (nhds (∏ i ∈ J, ∫ y, g i y ∂mu hk)) := by
  classical
  let HJ := Subgroup.closure (gen '' (J : Set (Fin k)))
  let T : EquivariantTreeData hk HJ := properSubgroupTreeData hk J hJ_ne
  let ν : Measure ((FreeGen k → ℕ+ → Sign) × (T.Retained → Sign)) :=
    (parityLaw k).prod (fairProd T.Retained)
  have hPν : IsProbabilityMeasure ν := inferInstance
  -- Uniform bound `M ≥ 1` on all `g i`.
  choose Ci hCi using hg_bdd
  let M : ℝ := max 1 (Finset.univ.sup' ⟨⟨0, by omega⟩, Finset.mem_univ _⟩ (fun i => max (Ci i) 0))
  have hM1 : 1 ≤ M := le_max_left _ _
  have hMpos : 0 < M := lt_of_lt_of_le one_pos hM1
  have hg_norm : ∀ i x, ‖g i x‖ ≤ M := fun i x =>
    calc ‖g i x‖ ≤ Ci i := hCi i x
      _ ≤ max (Ci i) 0 := le_max_left _ _
      _ ≤ Finset.univ.sup' _ _ := Finset.le_sup' (fun j => max (Ci j) 0) (Finset.mem_univ i)
      _ ≤ M := le_max_right _ _
  have hg_meas : ∀ i, Measurable (g i) := fun i => by
    have hfac : g i = (fun v : F i → Sign => g i (fun c => if hc : c ∈ F i then v ⟨c, hc⟩ else 0)) ∘ (F i).restrict := by
      funext x; exact hg_cyl i x _ fun c hc => by simp [hc, Finset.restrict_def]
    rw [hfac]
    exact (measurable_of_countable _).comp (Finset.measurable_restrict (F i))
  -- Pull back to `ν` via `T.recover`.
  -- Every coordinate `c ∈ F_all := ⋃ i ∈ J, F i` depends linearly on finite sets `Dpc c`, `Drc c`.
  let F_all : Finset (Coord k) := J.biUnion F
  choose Dpc Drc hDrc using fun c : Coord k => T.recover_finite_linear c
  let Fp : Finset (FreeGen k) := F_all.biUnion fun c => (Dpc c).image Prod.fst
  let Fr : Finset T.Retained := F_all.biUnion Drc
  -- Define separation radius `R : ℕ` so that all ratios of elements in `Fp` and `Fr` have word length ≤ `R`.
  let K : Finset (FreeGen k) :=
    (Fp.product Fp).image (fun ab => ab.2 * ab.1⁻¹) ∪
    (Fr.product Fr).image (fun uv => uv.2.1.2 * uv.1.1.2⁻¹)
  let R : ℕ := K.sup (fun w => w.toWord.length)
  -- Action of `h ∈ HJ` on `T.Retained` (left multiplication on the `FreeGen k` component).
  let actR (h : HJ) (u : T.Retained) : T.Retained := ⟨(u.1.1, h.1 * u.1.2), T.retained_mul_left h u.2⟩
  -- For `i ∈ J` and `n : ℕ`, `(gen i)^n ∈ HJ`.
  have hmem_HJ : ∀ {i : Fin k}, i ∈ J → ∀ n : ℕ, (gen i) ^ (n : ℤ) ∈ HJ := by
    intro i hi n
    exact HJ.zpow_mem (Subgroup.subset_closure ⟨i, hi, rfl⟩) (n : ℤ)
  -- Equivariance of `T.recover` under `genShift i ^ n` for `i ∈ J`!
  have hshift_recover : ∀ {i : Fin k} (hi : i ∈ J) (n : ℕ)
      (p : FreeGen k → ℕ+ → Sign) (r : T.Retained → Sign),
      (genShift i)^[n] (T.recover p r) =
        T.recover (fun a => p ((gen i) ^ (n : ℤ) * a))
          (fun u => r (actR ⟨(gen i) ^ (n : ℤ), hmem_HJ hi n⟩ u)) := by
    intro i hi n p r
    have hsplit_eq : T.split ((genShift i)^[n] (T.recover p r)) =
        (fun a => p ((gen i) ^ (n : ℤ) * a),
         fun u => r (actR ⟨(gen i) ^ (n : ℤ), hmem_HJ hi n⟩ u)) := by
      apply Prod.ext
      · funext a m
        rw [genShift_iterate_eq]
        change parity a (m : ℤ) (shiftAct ((gen i) ^ (n : ℤ))⁻¹ (T.recover p r)) = p ((gen i) ^ (n : ℤ) * a) m
        unfold parity shiftAct
        simp only [inv_inv]
        have hpar := congrFun (congrFun (T.parityMap_recover p r) ((gen i) ^ (n : ℤ) * a)) m
        change (∑ j : Fin k, T.recover p r (j, ((gen i) ^ (n : ℤ) * a) * (gen j) ^ (m : ℤ))) = _ at hpar
        rw [← hpar]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [mul_assoc]
      · funext u
        rw [genShift_iterate_eq]
        change shiftAct ((gen i) ^ (n : ℤ))⁻¹ (T.recover p r) u.1 = r (actR ⟨(gen i) ^ (n : ℤ), hmem_HJ hi n⟩ u)
        unfold shiftAct
        simp only [inv_inv]
        exact T.recover_retained p r (actR ⟨(gen i) ^ (n : ℤ), hmem_HJ hi n⟩ u)
    rw [← T.recover_split ((genShift i)^[n] (T.recover p r)), hsplit_eq]
  -- Define shifted coordinate sets for `(i, n)` (`i ∈ J`).
  let Sp (i : Fin k) (n : ℕ) : Finset (FreeGen k) := Fp.image fun a => (gen i) ^ (n : ℤ) * a
  let Sr (i : Fin k) (hi : i ∈ J) (n : ℕ) : Finset T.Retained :=
    Fr.image fun u => actR ⟨(gen i) ^ (n : ℤ), hmem_HJ hi n⟩ u
  -- Key disjointness lemma from word-length separation `R`:
  have hdisj_of_len : ∀ {i₁ i₂ : Fin k} (h1 : i₁ ∈ J) (h2 : i₂ ∈ J) {n₁ n₂ : ℕ},
      R < ((gen i₂) ^ (-(n₂ : ℤ)) * (gen i₁) ^ (n₁ : ℤ)).toWord.length →
      Disjoint (Sp i₁ n₁) (Sp i₂ n₂) ∧ Disjoint (Sr i₁ h1 n₁) (Sr i₂ h2 n₂) := by
    intro i₁ i₂ h1 h2 n₁ n₂ hlt
    constructor
    · rw [Finset.disjoint_left]
      intro x hx1 hx2
      rcases Finset.mem_image.mp hx1 with ⟨a₁, ha₁, rfl⟩
      rcases Finset.mem_image.mp hx2 with ⟨a₂, ha₂, hxeq⟩
      have hrat : (gen i₂) ^ (-(n₂ : ℤ)) * (gen i₁) ^ (n₁ : ℤ) = a₂ * a₁⁻¹ := by
        have : (gen i₂) ^ (n₂ : ℤ) * a₂ = (gen i₁) ^ (n₁ : ℤ) * a₁ := hxeq
        calc (gen i₂) ^ (-(n₂ : ℤ)) * (gen i₁) ^ (n₁ : ℤ)
            = ((gen i₂) ^ (n₂ : ℤ))⁻¹ * ((gen i₁) ^ (n₁ : ℤ) * a₁) * a₁⁻¹ := by rw [zpow_neg]; group
          _ = ((gen i₂) ^ (n₂ : ℤ))⁻¹ * ((gen i₂) ^ (n₂ : ℤ) * a₂) * a₁⁻¹ := by rw [← this]
          _ = a₂ * a₁⁻¹ := by group
      have hmemK : a₂ * a₁⁻¹ ∈ K :=
        Finset.mem_union_left _ (Finset.mem_image.mpr ⟨(a₁, a₂), Finset.mem_product.mpr ⟨ha₁, ha₂⟩, rfl⟩)
      have hle : (a₂ * a₁⁻¹).toWord.length ≤ R := Finset.le_sup (f := fun w : FreeGen k => w.toWord.length) hmemK
      rw [hrat] at hlt; omega
    · rw [Finset.disjoint_left]
      intro x hx1 hx2
      rcases Finset.mem_image.mp hx1 with ⟨u₁, hu₁, rfl⟩
      rcases Finset.mem_image.mp hx2 with ⟨u₂, hu₂, hxeq⟩
      have hsnd : (gen i₂) ^ (n₂ : ℤ) * u₂.1.2 = (gen i₁) ^ (n₁ : ℤ) * u₁.1.2 :=
        congrArg (fun v : T.Retained => v.1.2) hxeq
      have hrat : (gen i₂) ^ (-(n₂ : ℤ)) * (gen i₁) ^ (n₁ : ℤ) = u₂.1.2 * u₁.1.2⁻¹ := by
        calc (gen i₂) ^ (-(n₂ : ℤ)) * (gen i₁) ^ (n₁ : ℤ)
            = ((gen i₂) ^ (n₂ : ℤ))⁻¹ * ((gen i₁) ^ (n₁ : ℤ) * u₁.1.2) * u₁.1.2⁻¹ := by rw [zpow_neg]; group
          _ = ((gen i₂) ^ (n₂ : ℤ))⁻¹ * ((gen i₂) ^ (n₂ : ℤ) * u₂.1.2) * u₁.1.2⁻¹ := by rw [← hsnd]
          _ = u₂.1.2 * u₁.1.2⁻¹ := by group
      have hmemK : u₂.1.2 * u₁.1.2⁻¹ ∈ K :=
        Finset.mem_union_right _ (Finset.mem_image.mpr ⟨(u₁, u₂), Finset.mem_product.mpr ⟨hu₁, hu₂⟩, rfl⟩)
      have hle : (u₂.1.2 * u₁.1.2⁻¹).toWord.length ≤ R := Finset.le_sup (f := fun w : FreeGen k => w.toWord.length) hmemK
      rw [hrat] at hlt; omega
  -- Define `G_i n (p, r) := g i ((genShift i)^[n] (T.recover p r))` and `Z n (p, r) := ∏ i ∈ J, G_i n (p, r)`.
  let Gi (i : Fin k) (n : ℕ) (pr : (FreeGen k → ℕ+ → Sign) × (T.Retained → Sign)) : ℂ :=
    g i ((genShift i)^[n] (T.recover pr.1 pr.2))
  let Z (n : ℕ) (pr : (FreeGen k → ℕ+ → Sign) × (T.Retained → Sign)) : ℂ :=
    ∏ i ∈ J, Gi i n pr
  have hGi_meas : ∀ i n, Measurable (Gi i n) := fun i n =>
    (hg_meas i).comp (((measurePreserving_shiftAct hk (gen i)⁻¹).measurable.iterate n).comp T.measurable_recover)
  have hZ_meas : ∀ n, Measurable (Z n) := fun n => Finset.measurable_prod J fun i _ => hGi_meas i n
  have hGi_dep : ∀ {i : Fin k} (hi : i ∈ J) (n : ℕ) (p₁ p₂ : FreeGen k → ℕ+ → Sign) (r₁ r₂ : T.Retained → Sign),
      (∀ a ∈ Sp i n, p₁ a = p₂ a) → (∀ u ∈ Sr i hi n, r₁ u = r₂ u) → Gi i n (p₁, r₁) = Gi i n (p₂, r₂) := by
    intro i hi n p₁ p₂ r₁ r₂ hp hr
    dsimp [Gi]
    rw [hshift_recover hi n p₁ r₁, hshift_recover hi n p₂ r₂]
    refine hg_cyl i _ _ fun c hc => ?_
    have hc_all : c ∈ F_all := Finset.mem_biUnion.mpr ⟨i, hi, hc⟩
    rw [hDrc c, hDrc c]
    congr 1
    · refine Finset.sum_congr rfl fun q hq => ?_
      have hqFp : q.1 ∈ Fp := Finset.mem_biUnion.mpr ⟨c, hc_all, Finset.mem_image.mpr ⟨q, hq, rfl⟩⟩
      exact congrFun (hp ((gen i) ^ (n : ℤ) * q.1) (Finset.mem_image.mpr ⟨q.1, hqFp, rfl⟩)) q.2
    · refine Finset.sum_congr rfl fun u hu => ?_
      have huFr : u ∈ Fr := Finset.mem_biUnion.mpr ⟨c, hc_all, hu⟩
      exact hr _ (Finset.mem_image.mpr ⟨u, huFr, rfl⟩)
  -- Coordinate support of `Z n`: `SP n := ⋃ i ∈ J, Sp i n`, `SR n := ⋃ i ∈ J.attach, Sr i.1 i.2 n`.
  let SP (n : ℕ) : Finset (FreeGen k) := J.biUnion fun i => Sp i n
  let SR (n : ℕ) : Finset T.Retained := J.attach.biUnion fun i => Sr i.1 i.2 n
  have hZ_dep : ∀ (n : ℕ) (p₁ p₂ : FreeGen k → ℕ+ → Sign) (r₁ r₂ : T.Retained → Sign),
      (∀ a ∈ SP n, p₁ a = p₂ a) → (∀ u ∈ SR n, r₁ u = r₂ u) → Z n (p₁, r₁) = Z n (p₂, r₂) := by
    intro n p₁ p₂ r₁ r₂ hp hr
    refine Finset.prod_congr rfl fun i hi => hGi_dep hi n p₁ p₂ r₁ r₂
      (fun a ha => hp a (Finset.mem_biUnion.mpr ⟨i, hi, ha⟩))
      (fun u hu => hr u (Finset.mem_biUnion.mpr ⟨⟨i, hi⟩, Finset.mem_attach _ _, hu⟩))
  -- 1. For every `n > R`, `∫ Z n dν = L := ∏ i ∈ J, ∫ g i d(mu hk)`!
  let L : ℂ := ∏ i ∈ J, ∫ y, g i y ∂mu hk
  have hEZ : ∀ n : ℕ, R < n → ∫ pr, Z n pr ∂ν = L := by
    intro n hn
    have hZ_eq : ∫ pr, Z n pr ∂ν = ∏ i : J, ∫ pr, Gi i.1 n pr ∂ν := by
      have h1 : ∀ pr, Z n pr = ∏ i : J, Gi i.1 n pr := fun pr => (Finset.prod_attach J fun i => Gi i n pr).symm
      simp_rw [h1]
      refine integral_finset_prod_eq_prod_integral_prod_infinitePi
        (fun _ : FreeGen k => singleCenterLaw) (fun _ : T.Retained => fairCoin)
        Finset.univ (fun i : J => Sp i.1 n) (fun i : J => Sr i.1 i.2 n) ?_ ?_
        (fun i : J => Gi i.1 n) (fun i _ => hGi_meas i.1 n)
        (fun i _ => ⟨M, fun pr => hg_norm i.1 _⟩)
        (fun i _ => hGi_dep i.2 n)
      · intro i₁ _ i₂ _ hne
        have hij : i₂.1 ≠ i₁.1 := fun h => hne (Subtype.ext h.symm)
        have hlen : R < ((gen i₂.1) ^ (-(n : ℤ)) * (gen i₁.1) ^ (n : ℤ)).toWord.length := by
          rw [toWord_length_gen_zpow_mul_ne hij (by omega) (by omega)]; omega
        exact (hdisj_of_len i₁.2 i₂.2 hlen).1
      · intro i₁ _ i₂ _ hne
        have hij : i₂.1 ≠ i₁.1 := fun h => hne (Subtype.ext h.symm)
        have hlen : R < ((gen i₂.1) ^ (-(n : ℤ)) * (gen i₁.1) ^ (n : ℤ)).toWord.length := by
          rw [toWord_length_gen_zpow_mul_ne hij (by omega) (by omega)]; omega
        exact (hdisj_of_len i₁.2 i₂.2 hlen).2
    rw [hZ_eq]
    dsimp [L]
    rw [← Finset.prod_attach J]
    refine Finset.prod_congr rfl fun ⟨i, hi⟩ _ => ?_
    -- Push `ν` along `T.recover` to `mu hk`, then apply measure preservation of `(genShift i)^[n]`!
    have hmp_iter : MeasurePreserving ((genShift i)^[n]) (mu hk) (mu hk) :=
      (measurePreserving_shiftAct hk (gen i)⁻¹).iterate n
    calc ∫ pr, g i ((genShift i)^[n] (T.recover pr.1 pr.2)) ∂ν
        = ∫ y, g i ((genShift i)^[n] y) ∂mu hk := by
          rw [← T.map_recover_eq_mu]
          exact (integral_map (μ := ν) (φ := fun pr => T.recover pr.1 pr.2)
            (f := fun y => g i ((genShift i)^[n] y))
            T.measurable_recover.aemeasurable ((hg_meas i).comp hmp_iter.measurable).aestronglyMeasurable).symm
      _ = ∫ y, g i y ∂mu hk := by
          conv_rhs => rw [← hmp_iter.map_eq]
          exact (integral_map hmp_iter.measurable.aemeasurable (hg_meas i).aestronglyMeasurable).symm
  -- 2. Center `W n pr := Z n pr - ∫ Z n dν`. Uniform bound `‖W n pr‖ ≤ B := 2 * M^J.card`.
  let W (n : ℕ) (pr : (FreeGen k → ℕ+ → Sign) × (T.Retained → Sign)) : ℂ :=
    Z n pr - ∫ q, Z n q ∂ν
  let B : ℝ := 2 * M ^ J.card
  have hBpos : 0 < B := by positivity
  have hZ_norm : ∀ n pr, ‖Z n pr‖ ≤ M ^ J.card := fun n pr => by
    dsimp [Z]
    rw [norm_prod]
    calc ∏ i ∈ J, ‖Gi i n pr‖ ≤ ∏ _i ∈ J, M := real_prod_le_prod J _ _ (fun _ _ => norm_nonneg _) (fun i _ => hg_norm i _)
      _ = M ^ J.card := by simp
  have hW_norm : ∀ n pr, ‖W n pr‖ ≤ B := fun n pr => by
    dsimp [W, B]
    have hInt : ‖∫ q, Z n q ∂ν‖ ≤ M ^ J.card := by
      calc ‖∫ q, Z n q ∂ν‖ ≤ ∫ q, ‖Z n q‖ ∂ν := norm_integral_le_integral_norm _
        _ ≤ ∫ _q, M ^ J.card ∂ν := integral_mono_of_nonneg (ae_of_all _ fun _ => norm_nonneg _)
            (integrable_const _) (ae_of_all _ fun q => hZ_norm n q)
        _ = M ^ J.card := by simp [ν]
    calc ‖Z n pr - ∫ q, Z n q ∂ν‖ ≤ ‖Z n pr‖ + ‖∫ q, Z n q ∂ν‖ := norm_sub_le _ _
      _ ≤ M ^ J.card + M ^ J.card := add_le_add (hZ_norm n pr) hInt
      _ = 2 * M ^ J.card := by ring
  have hW_meas : ∀ n, Measurable (W n) := fun n => (hZ_meas n).sub measurable_const
  have hW_mean : ∀ n, ∫ pr, W n pr ∂ν = 0 := fun n => by
    have hI : Integrable (Z n) ν :=
      Integrable.of_bound (hZ_meas n).aestronglyMeasurable (M ^ J.card) (ae_of_all _ (hZ_norm n))
    simp [W, integral_sub hI (integrable_const _), ν]
  -- 3. Orthogonality: for `1 ≤ n₁, n₂` with `R < |n₁ - n₂|`, `∫ W n₁ * conj(W n₂) dν = 0`!
  have hW_orth : ∀ {n₁ n₂ : ℕ}, 1 ≤ n₁ → 1 ≤ n₂ → R < ((n₁ : ℤ) - (n₂ : ℤ)).natAbs →
      ∫ pr, W n₁ pr * starRingEnd ℂ (W n₂ pr) ∂ν = 0 := by
    intro n₁ n₂ hn₁ hn₂ hsep
    have hdisj_p : Disjoint (SP n₁) (SP n₂) := by
      rw [Finset.disjoint_biUnion_left]
      intro i₁ hi₁
      rw [Finset.disjoint_biUnion_right]
      intro i₂ hi₂
      exact (hdisj_of_len hi₁ hi₂ (lt_of_lt_of_le hsep (toWord_length_gen_ratio_ge i₁ i₂ hn₁ hn₂))).1
    have hdisj_r : Disjoint (SR n₁) (SR n₂) := by
      rw [Finset.disjoint_biUnion_left]
      intro i₁ _
      rw [Finset.disjoint_biUnion_right]
      intro i₂ _
      exact (hdisj_of_len i₁.2 i₂.2 (lt_of_lt_of_le hsep (toWord_length_gen_ratio_ge i₁.1 i₂.1 hn₁ hn₂))).2
    change ∫ pr, W n₁ pr * (starRingEnd ℂ ∘ W n₂) pr ∂((Measure.infinitePi fun _ : FreeGen k => singleCenterLaw).prod
      (Measure.infinitePi fun _ : T.Retained => fairCoin)) = 0
    rw [integral_mul_eq_mul_integral_prod_infinitePi
      (fun _ : FreeGen k => singleCenterLaw) (fun _ : T.Retained => fairCoin) hdisj_p hdisj_r
      (hW_meas n₁) (Complex.continuous_conj.measurable.comp (hW_meas n₂))
      ⟨B, hW_norm n₁⟩ ⟨B, fun pr => by simpa using hW_norm n₂ pr⟩
      (fun p₁ p₂ r₁ r₂ hp hr => by dsimp [W]; rw [hZ_dep n₁ p₁ p₂ r₁ r₂ hp hr])
      (fun p₁ p₂ r₁ r₂ hp hr => by dsimp [W]; rw [hZ_dep n₂ p₁ p₂ r₁ r₂ hp hr])]
    change (∫ pr, W n₁ pr ∂ν) * _ = 0
    rw [hW_mean n₁, zero_mul]
  -- 4. Variance bound: `∫ ‖(1/N) ∑_{n=1}^N W n‖^2 dν ≤ (2 * R + 1) * B^2 / N` for `N ≥ 1`!
  let avgW (N : ℕ) (pr : (FreeGen k → ℕ+ → Sign) × (T.Retained → Sign)) : ℂ :=
    (N : ℂ)⁻¹ * ∑ n ∈ Finset.Icc 1 N, W n pr
  have hvar : ∀ N : ℕ, 1 ≤ N →
      ∫ pr, ‖avgW N pr‖ ^ 2 ∂ν ≤ ((2 * (R : ℝ) + 1) * B ^ 2) / (N : ℝ) := by
    intro N hN
    have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
    -- Express `‖∑ W n‖^2 = ((∑ W n) * conj (∑ W n)).re = ∑_{n₁, n₂} (W n₁ * conj (W n₂)).re`.
    have hsq_eq : ∀ pr, ‖avgW N pr‖ ^ 2 =
        ((N : ℝ) ^ 2)⁻¹ * ∑ n₁ ∈ Finset.Icc 1 N, ∑ n₂ ∈ Finset.Icc 1 N,
          (W n₁ pr * starRingEnd ℂ (W n₂ pr)).re := by
      intro pr
      dsimp [avgW]
      rw [norm_mul, norm_inv, Complex.norm_natCast, mul_pow, inv_pow]
      congr 1
      have hre : ‖∑ n ∈ Finset.Icc 1 N, W n pr‖ ^ 2 =
          ((∑ n ∈ Finset.Icc 1 N, W n pr) * starRingEnd ℂ (∑ n ∈ Finset.Icc 1 N, W n pr)).re := by
        rw [Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
      rw [hre, map_sum, Finset.sum_mul]
      simp_rw [Finset.mul_sum, Complex.re_sum]
    simp_rw [hsq_eq]
    rw [integral_const_mul]
    have hInt_pair : ∀ n₁ n₂, Integrable (fun pr => (W n₁ pr * starRingEnd ℂ (W n₂ pr)).re) ν := fun n₁ n₂ =>
      Integrable.of_bound
        (Complex.continuous_re.measurable.comp ((hW_meas n₁).mul (Complex.continuous_conj.measurable.comp (hW_meas n₂)))).aestronglyMeasurable
        (B ^ 2) (ae_of_all _ fun pr => by
          calc ‖(W n₁ pr * starRingEnd ℂ (W n₂ pr)).re‖
              ≤ ‖W n₁ pr * starRingEnd ℂ (W n₂ pr)‖ := Complex.abs_re_le_norm _
            _ = ‖W n₁ pr‖ * ‖W n₂ pr‖ := by rw [norm_mul, Complex.norm_conj]
            _ ≤ B * B := mul_le_mul (hW_norm n₁ pr) (hW_norm n₂ pr) (norm_nonneg _) hBpos.le
            _ = B ^ 2 := (sq B).symm)
    have hint_sum : ∀ (s : Finset ℕ) (F : ℕ → ((FreeGen k → ℕ+ → Sign) × (T.Retained → Sign)) → ℝ),
        (∀ n ∈ s, Integrable (F n) ν) → Integrable (fun pr => ∑ n ∈ s, F n pr) ν := by
      intro s F hF
      induction s using Finset.induction_on with
      | empty => simpa using integrable_const (0 : ℝ)
      | insert a t ha ih =>
        have hstep : (fun pr => ∑ n ∈ insert a t, F n pr) = fun pr => F a pr + ∑ n ∈ t, F n pr := by
          funext pr; exact Finset.sum_insert ha
        rw [hstep]
        exact (hF a (Finset.mem_insert_self a t)).add (ih fun n hn => hF n (Finset.mem_insert_of_mem hn))
    rw [integral_finset_sum_real (Finset.Icc 1 N) _ (fun n₁ _ =>
      hint_sum (Finset.Icc 1 N) _ fun n₂ _ => hInt_pair n₁ n₂)]
    have hterm_le : ∀ n₁ ∈ Finset.Icc 1 N,
        ∫ pr, ∑ n₂ ∈ Finset.Icc 1 N, (W n₁ pr * starRingEnd ℂ (W n₂ pr)).re ∂ν ≤ (2 * (R : ℝ) + 1) * B ^ 2 := by
      intro n₁ hn₁
      rw [integral_finset_sum_real (Finset.Icc 1 N) _ (fun n₂ _ => hInt_pair n₁ n₂)]
      let near : Finset ℕ := (Finset.Icc 1 N).filter fun n₂ => ((n₁ : ℤ) - (n₂ : ℤ)).natAbs ≤ R
      have hzero : ∀ n₂ ∈ Finset.Icc 1 N, n₂ ∉ near →
          ∫ pr, (W n₁ pr * starRingEnd ℂ (W n₂ pr)).re ∂ν = 0 := by
        intro n₂ hn₂ hnot
        have hsep : R < ((n₁ : ℤ) - (n₂ : ℤ)).natAbs := by
          simp only [near, Finset.mem_filter, hn₂, true_and, not_le] at hnot; exact hnot
        have hI_c : Integrable (fun pr => W n₁ pr * starRingEnd ℂ (W n₂ pr)) ν :=
          Integrable.of_bound ((hW_meas n₁).mul (Complex.continuous_conj.measurable.comp (hW_meas n₂))).aestronglyMeasurable
            (B ^ 2) (ae_of_all _ fun pr => by
              rw [norm_mul, Complex.norm_conj, sq]
              exact mul_le_mul (hW_norm n₁ pr) (hW_norm n₂ pr) (norm_nonneg _) hBpos.le)
        simp_rw [← Complex.reCLM_apply]
        rw [ContinuousLinearMap.integral_comp_comm _ hI_c, Complex.reCLM_apply,
          hW_orth (Finset.mem_Icc.mp hn₁).1 (Finset.mem_Icc.mp hn₂).1 hsep, Complex.zero_re]
      have hsum_near : (∑ n₂ ∈ Finset.Icc 1 N, ∫ pr, (W n₁ pr * starRingEnd ℂ (W n₂ pr)).re ∂ν) =
          ∑ n₂ ∈ near, ∫ pr, (W n₁ pr * starRingEnd ℂ (W n₂ pr)).re ∂ν :=
        (Finset.sum_subset (Finset.filter_subset _ _) hzero).symm
      rw [hsum_near]
      have hcard_near : near.card ≤ 2 * R + 1 := by
        have hsub : near ⊆ Finset.Icc (n₁ - R) (n₁ + R) := fun n₂ hn₂ => by
          have hle : ((n₁ : ℤ) - (n₂ : ℤ)).natAbs ≤ R := (Finset.mem_filter.mp hn₂).2
          rw [Finset.mem_Icc]; omega
        calc near.card ≤ (Finset.Icc (n₁ - R) (n₁ + R)).card := Finset.card_le_card hsub
          _ = n₁ + R + 1 - (n₁ - R) := Nat.card_Icc _ _
          _ ≤ 2 * R + 1 := by omega
      calc (∑ n₂ ∈ near, ∫ pr, (W n₁ pr * starRingEnd ℂ (W n₂ pr)).re ∂ν)
          ≤ ∑ _n₂ ∈ near, B ^ 2 := Finset.sum_le_sum fun n₂ _ => by
            calc ∫ pr, (W n₁ pr * starRingEnd ℂ (W n₂ pr)).re ∂ν
                ≤ ∫ _pr, B ^ 2 ∂ν := integral_mono (hInt_pair n₁ n₂) (integrable_const _) fun pr => by
                  calc (W n₁ pr * starRingEnd ℂ (W n₂ pr)).re
                      ≤ ‖W n₁ pr * starRingEnd ℂ (W n₂ pr)‖ := Complex.re_le_norm _
                    _ = ‖W n₁ pr‖ * ‖W n₂ pr‖ := by rw [norm_mul, Complex.norm_conj]
                    _ ≤ B * B := mul_le_mul (hW_norm n₁ pr) (hW_norm n₂ pr) (norm_nonneg _) hBpos.le
                    _ = B ^ 2 := (sq B).symm
              _ = B ^ 2 := by simp [ν]
        _ = (near.card : ℝ) * B ^ 2 := by simp
        _ ≤ (2 * (R : ℝ) + 1) * B ^ 2 := by
            gcongr; exact_mod_cast hcard_near
    calc ((N : ℝ) ^ 2)⁻¹ * ∑ n₁ ∈ Finset.Icc 1 N, ∫ pr, ∑ n₂ ∈ Finset.Icc 1 N, (W n₁ pr * starRingEnd ℂ (W n₂ pr)).re ∂ν
        ≤ ((N : ℝ) ^ 2)⁻¹ * ∑ _n₁ ∈ Finset.Icc 1 N, ((2 * (R : ℝ) + 1) * B ^ 2) := by
          gcongr with n₁ hn₁; exact hterm_le n₁ hn₁
      _ = ((N : ℝ) ^ 2)⁻¹ * ((N : ℝ) * ((2 * (R : ℝ) + 1) * B ^ 2)) := by
          simp [Nat.card_Icc]
      _ = ((2 * (R : ℝ) + 1) * B ^ 2) / (N : ℝ) := by field_simp
  -- 5. First Borel–Cantelli along squares `N = (m + 1)^2` gives `avgW ((m + 1)^2) pr → 0` for `ν`-a.e. `pr`!
  have hae_sq : ∀ᵐ pr ∂ν, Tendsto (fun m : ℕ => avgW ((m + 1) ^ 2) pr) atTop (nhds 0) := by
    have hfor_eps : ∀ r : ℕ, ∀ᵐ pr ∂ν, ∀ᶠ m in atTop, ‖avgW ((m + 1) ^ 2) pr‖ < ((r : ℝ) + 1)⁻¹ := by
      intro r
      let ε : ℝ := ((r : ℝ) + 1)⁻¹
      have hε : 0 < ε := by positivity
      let E (m : ℕ) : Set ((FreeGen k → ℕ+ → Sign) × (T.Retained → Sign)) :=
        {pr | ε ≤ ‖avgW ((m + 1) ^ 2) pr‖}
      have hmeas_avg : ∀ N, Measurable (fun pr => ‖avgW N pr‖ ^ 2) := fun N =>
        (continuous_norm.measurable.comp (measurable_const.mul (Finset.measurable_sum _ fun n _ => hW_meas n))).pow_const 2
      have hE_le : ∀ m : ℕ, ν (E m) ≤ ENNReal.ofReal (((2 * (R : ℝ) + 1) * B ^ 2 / ε ^ 2) * (((m + 1 : ℕ) : ℝ) ^ 2)⁻¹) := by
        intro m
        have hN1 : 1 ≤ (m + 1) ^ 2 := Nat.one_le_pow 2 (m + 1) (Nat.succ_pos m)
        have hI : Integrable (fun pr => ‖avgW ((m + 1) ^ 2) pr‖ ^ 2) ν :=
          Integrable.of_bound (hmeas_avg _).aestronglyMeasurable (B ^ 2) (ae_of_all _ fun pr => by
            rw [Real.norm_of_nonneg (sq_nonneg _)]
            have havg_le : ‖avgW ((m + 1) ^ 2) pr‖ ≤ B := by
              dsimp [avgW]
              rw [norm_mul, norm_inv, Complex.norm_natCast]
              have hNpos : (0 : ℝ) < (((m + 1) ^ 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < (m + 1) ^ 2)
              calc (((m + 1) ^ 2 : ℕ) : ℝ)⁻¹ * ‖∑ n ∈ Finset.Icc 1 ((m + 1) ^ 2), W n pr‖
                  ≤ (((m + 1) ^ 2 : ℕ) : ℝ)⁻¹ * ∑ n ∈ Finset.Icc 1 ((m + 1) ^ 2), ‖W n pr‖ := by
                    gcongr; exact norm_sum_le _ _
                _ ≤ (((m + 1) ^ 2 : ℕ) : ℝ)⁻¹ * ∑ _n ∈ Finset.Icc 1 ((m + 1) ^ 2), B := by
                    gcongr with n _; exact hW_norm n pr
                _ = B := by simp [Nat.card_Icc]; field_simp
            nlinarith [norm_nonneg (avgW ((m + 1) ^ 2) pr)])
        have hmarkov : ε ^ 2 * ν.real (E m) ≤ ∫ pr, ‖avgW ((m + 1) ^ 2) pr‖ ^ 2 ∂ν := by
          have hsub : E m ⊆ {pr | ε ^ 2 ≤ ‖avgW ((m + 1) ^ 2) pr‖ ^ 2} := fun pr hpr =>
            pow_le_pow_left₀ hε.le hpr 2
          calc ε ^ 2 * ν.real (E m)
              ≤ ε ^ 2 * ν.real {pr | ε ^ 2 ≤ ‖avgW ((m + 1) ^ 2) pr‖ ^ 2} :=
                mul_le_mul_of_nonneg_left (measureReal_mono hsub (measure_ne_top ν _)) (sq_nonneg _)
            _ ≤ ∫ pr, ‖avgW ((m + 1) ^ 2) pr‖ ^ 2 ∂ν :=
                mul_meas_ge_le_integral_of_nonneg (ae_of_all _ fun _ => sq_nonneg _) hI (ε ^ 2)
        have hreal_le : ν.real (E m) ≤ ((2 * (R : ℝ) + 1) * B ^ 2 / ε ^ 2) * (((m + 1 : ℕ) : ℝ) ^ 2)⁻¹ := by
          have h1 := le_trans hmarkov (hvar ((m + 1) ^ 2) hN1)
          have hε2 : 0 < ε ^ 2 := by positivity
          have hcast : (((m + 1) ^ 2 : ℕ) : ℝ) = ((m + 1 : ℕ) : ℝ) ^ 2 := by push_cast; ring
          rw [hcast] at h1
          have h2 : ν.real (E m) ≤ (((2 * (R : ℝ) + 1) * B ^ 2) / ((m + 1 : ℕ) : ℝ) ^ 2) / ε ^ 2 :=
            (le_div_iff₀' hε2).mpr h1
          calc ν.real (E m) ≤ (((2 * (R : ℝ) + 1) * B ^ 2) / ((m + 1 : ℕ) : ℝ) ^ 2) / ε ^ 2 := h2
            _ = ((2 * (R : ℝ) + 1) * B ^ 2 / ε ^ 2) * (((m + 1 : ℕ) : ℝ) ^ 2)⁻¹ := by ring
        rw [← ENNReal.ofReal_toReal (measure_ne_top ν (E m))]
        exact ENNReal.ofReal_le_ofReal hreal_le
      have hsum_ne_top : (∑' m : ℕ, ν (E m)) ≠ ⊤ := by
        have hsumm : Summable (fun m : ℕ => ((2 * (R : ℝ) + 1) * B ^ 2 / ε ^ 2) * (((m + 1 : ℕ) : ℝ) ^ 2)⁻¹) := by
          have hbase : Summable (fun n : ℕ => ((n : ℝ) ^ 2)⁻¹) := Real.summable_nat_pow_inv.mpr (by norm_num)
          exact ((summable_nat_add_iff 1).mpr hbase).mul_left _
        have hle_tsum : (∑' m : ℕ, ν (E m)) ≤
            ∑' m : ℕ, ENNReal.ofReal (((2 * (R : ℝ) + 1) * B ^ 2 / ε ^ 2) * (((m + 1 : ℕ) : ℝ) ^ 2)⁻¹) :=
          tsum_le_tsum hE_le
        refine ne_top_of_le_ne_top ?_ hle_tsum
        rw [← ENNReal.ofReal_tsum_of_nonneg (fun m => by positivity) hsumm]
        exact ENNReal.ofReal_ne_top
      have hbc : ν (limsup E atTop) = 0 := MeasureTheory.measure_limsup_atTop_eq_zero hsum_ne_top
      rw [ae_iff]
      refine measure_mono_null (fun pr hpr => ?_) hbc
      -- `pr ∉ {pr | ∀ᶠ m, ‖avgW ((m+1)^2) pr‖ < ε}` means `∃ᶠ m, pr ∈ E m`, i.e. `pr ∈ limsup E atTop`!
      rw [Set.mem_ofPred_eq, Filter.not_eventually] at hpr
      rw [Filter.limsup_eq_iInf_iSup_of_nat]
      simp only [Set.iInf_eq_iInter, Set.iSup_eq_iUnion, Set.mem_iInter, Set.mem_iUnion]
      intro N
      rcases (Filter.frequently_atTop.mp hpr) N with ⟨m, hm, hge⟩
      exact ⟨m, hm, not_lt.mp hge⟩
    have hcount := ae_all_iff.mpr hfor_eps
    filter_upwards [hcount] with pr hpr
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨r, hr⟩ := exists_nat_one_div_lt hε
    rcases Filter.eventually_atTop.mp (hpr r) with ⟨M0, hM0⟩
    refine ⟨M0, fun m hm => ?_⟩
    rw [dist_zero_right]
    have h1 := hM0 m hm
    have h2 : ((r : ℝ) + 1)⁻¹ < ε := by simpa [one_div] using hr
    exact lt_trans h1 h2
  -- 6. Bounded interpolation from squares `(m + 1)^2` to all `N`, plus the `O(R/N)` shift from `W n` to `Z n - L`!
  have hae_all_ν : ∀ᵐ pr ∂ν, Tendsto (fun N : ℕ => subtupleAvg (genShift (k := k)) J N g (T.recover pr.1 pr.2)) atTop (nhds L) := by
    filter_upwards [hae_sq] with pr hsq
    -- First show `avgW N pr → 0` for all `N` by interpolating from `m = Nat.sqrt N` (`m^2 ≤ N < (m+1)^2`).
    have havgW_zero : Tendsto (fun N : ℕ => avgW N pr) atTop (nhds 0) := by
      rw [Metric.tendsto_atTop] at hsq ⊢
      intro ε hε
      rcases hsq (ε / 2) (by linarith) with ⟨M1, hM1⟩
      obtain ⟨M2, hM2⟩ := exists_nat_gt (12 * B / ε)
      let N0 : ℕ := (max (M1 + 1) (M2 + 1)) ^ 2
      refine ⟨N0, fun N hN => ?_⟩
      rw [dist_zero_right]
      let m : ℕ := Nat.sqrt N
      have hm_ge : max (M1 + 1) (M2 + 1) ≤ m := by
        dsimp [N0] at hN; rw [Nat.le_sqrt]; simpa [sq] using hN
      have hm_pos : 1 ≤ m := by omega
      have hmsq_le : m ^ 2 ≤ N := by simpa [sq] using Nat.sqrt_le N
      have hN_lt : N < (m + 1) ^ 2 := by simpa [sq] using Nat.lt_succ_sqrt N
      have hN_pos : 0 < N := by nlinarith
      have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN_pos
      have hm2_pos : (0 : ℝ) < ((m ^ 2 : ℕ) : ℝ) := by exact_mod_cast (by nlinarith : 0 < m ^ 2)
      -- Split `Icc 1 N = Icc 1 (m^2) ∪ Icc (m^2 + 1) N`!
      have hsplit_sum : (∑ n ∈ Finset.Icc 1 N, W n pr) =
          (∑ n ∈ Finset.Icc 1 (m ^ 2), W n pr) + (∑ n ∈ Finset.Icc (m ^ 2 + 1) N, W n pr) := by
        rw [← Finset.sum_union]
        · congr 1; ext n; simp only [Finset.mem_Icc, Finset.mem_union]; omega
        · rw [Finset.disjoint_left]; intro n h1 h2; simp only [Finset.mem_Icc] at h1 h2; omega
      have hdiff : avgW N pr - avgW (m ^ 2) pr =
          ((N : ℂ)⁻¹ - ((m ^ 2 : ℕ) : ℂ)⁻¹) * (∑ n ∈ Finset.Icc 1 (m ^ 2), W n pr) +
          (N : ℂ)⁻¹ * (∑ n ∈ Finset.Icc (m ^ 2 + 1) N, W n pr) := by
        dsimp [avgW]; rw [hsplit_sum]; ring
      have h1_bound : ‖((N : ℂ)⁻¹ - ((m ^ 2 : ℕ) : ℂ)⁻¹) * (∑ n ∈ Finset.Icc 1 (m ^ 2), W n pr)‖ ≤
          ((N - m ^ 2 : ℕ) : ℝ) * B / (N : ℝ) := by
        rw [norm_mul]
        have hcoef : ‖(N : ℂ)⁻¹ - ((m ^ 2 : ℕ) : ℂ)⁻¹‖ = ((N - m ^ 2 : ℕ) : ℝ) / ((N : ℝ) * ((m ^ 2 : ℕ) : ℝ)) := by
          have hN_ne : (N : ℂ) ≠ 0 := by exact_mod_cast hN_pos.ne'
          have hm2_ne : ((m ^ 2 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast (by nlinarith : m ^ 2 ≠ 0)
          have hsub : (N : ℂ)⁻¹ - ((m ^ 2 : ℕ) : ℂ)⁻¹ = -((((N - m ^ 2 : ℕ) : ℝ) / ((N : ℝ) * ((m ^ 2 : ℕ) : ℝ)) : ℝ) : ℂ) := by
            push_cast [Nat.cast_sub hmsq_le]
            have hm_ne : (m : ℂ) ≠ 0 := by exact_mod_cast (by omega : m ≠ 0)
            field_simp; ring
          rw [hsub, norm_neg, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
        have hsum_le : ‖∑ n ∈ Finset.Icc 1 (m ^ 2), W n pr‖ ≤ ((m ^ 2 : ℕ) : ℝ) * B := by
          calc ‖∑ n ∈ Finset.Icc 1 (m ^ 2), W n pr‖
              ≤ ∑ n ∈ Finset.Icc 1 (m ^ 2), ‖W n pr‖ := norm_sum_le _ _
            _ ≤ ∑ _n ∈ Finset.Icc 1 (m ^ 2), B := Finset.sum_le_sum fun n _ => hW_norm n pr
            _ = ((m ^ 2 : ℕ) : ℝ) * B := by simp [Nat.card_Icc]
        rw [hcoef]
        calc (((N - m ^ 2 : ℕ) : ℝ) / ((N : ℝ) * ((m ^ 2 : ℕ) : ℝ))) * ‖∑ n ∈ Finset.Icc 1 (m ^ 2), W n pr‖
            ≤ (((N - m ^ 2 : ℕ) : ℝ) / ((N : ℝ) * ((m ^ 2 : ℕ) : ℝ))) * (((m ^ 2 : ℕ) : ℝ) * B) := by gcongr
          _ = ((N - m ^ 2 : ℕ) : ℝ) * B / (N : ℝ) := by field_simp
      have h2_bound : ‖(N : ℂ)⁻¹ * (∑ n ∈ Finset.Icc (m ^ 2 + 1) N, W n pr)‖ ≤
          ((N - m ^ 2 : ℕ) : ℝ) * B / (N : ℝ) := by
        rw [norm_mul, norm_inv, Complex.norm_natCast]
        have hsum_le : ‖∑ n ∈ Finset.Icc (m ^ 2 + 1) N, W n pr‖ ≤ ((N - m ^ 2 : ℕ) : ℝ) * B := by
          calc ‖∑ n ∈ Finset.Icc (m ^ 2 + 1) N, W n pr‖
              ≤ ∑ n ∈ Finset.Icc (m ^ 2 + 1) N, ‖W n pr‖ := norm_sum_le _ _
            _ ≤ ∑ _n ∈ Finset.Icc (m ^ 2 + 1) N, B := Finset.sum_le_sum fun n _ => hW_norm n pr
            _ = ((N - m ^ 2 : ℕ) : ℝ) * B := by
                have hcard : (Finset.Icc (m ^ 2 + 1) N).card = N - m ^ 2 := by rw [Nat.card_Icc]; omega
                simp [hcard]
        calc (N : ℝ)⁻¹ * ‖∑ n ∈ Finset.Icc (m ^ 2 + 1) N, W n pr‖
            ≤ (N : ℝ)⁻¹ * (((N - m ^ 2 : ℕ) : ℝ) * B) := by gcongr
          _ = ((N - m ^ 2 : ℕ) : ℝ) * B / (N : ℝ) := by ring
      have hgap_le : ((N - m ^ 2 : ℕ) : ℝ) * B / (N : ℝ) < ε / 4 := by
        have hgap : (N - m ^ 2 : ℕ) ≤ 3 * m := by
          have h1 : (m + 1) ^ 2 = m ^ 2 + 2 * m + 1 := by ring
          omega
        have hN_ge : (m : ℝ) ^ 2 ≤ (N : ℝ) := by exact_mod_cast hmsq_le
        have hm_gt : (12 * B / ε) < (m : ℝ) := by
          have : (M2 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : M2 < m)
          linarith
        have hmR_pos : (0 : ℝ) < (m : ℝ) := by positivity
        calc ((N - m ^ 2 : ℕ) : ℝ) * B / (N : ℝ)
            ≤ (3 * (m : ℝ)) * B / (m : ℝ) ^ 2 := by
              gcongr
              exact_mod_cast hgap
          _ = 3 * B / (m : ℝ) := by field_simp
          _ < ε / 4 := by
              rw [div_lt_iff₀ hmR_pos]
              have := (div_lt_iff₀ hε).mp hm_gt
              linarith
      have hsq_small : ‖avgW (m ^ 2) pr‖ < ε / 2 := by
        have hm_eq : m = (m - 1) + 1 := by omega
        have := hM1 (m - 1) (by omega)
        rw [dist_zero_right, ← hm_eq] at this
        exact this
      calc ‖avgW N pr‖ = ‖(avgW N pr - avgW (m ^ 2) pr) + avgW (m ^ 2) pr‖ := by ring_nf
        _ ≤ ‖avgW N pr - avgW (m ^ 2) pr‖ + ‖avgW (m ^ 2) pr‖ := norm_add_le _ _
        _ ≤ (((N - m ^ 2 : ℕ) : ℝ) * B / (N : ℝ) + ((N - m ^ 2 : ℕ) : ℝ) * B / (N : ℝ)) + ‖avgW (m ^ 2) pr‖ := by
            gcongr; rw [hdiff]; exact le_trans (norm_add_le _ _) (add_le_add h1_bound h2_bound)
        _ < ε / 4 + ε / 4 + ε / 2 := by linarith
        _ = ε := by ring
    -- Now compare `subtupleAvg (genShift) J N g (T.recover pr.1 pr.2) - L` with `avgW N pr` (differs only on `n ≤ R`)!
    have hdiff_tail : Tendsto (fun N : ℕ => subtupleAvg (genShift (k := k)) J N g (T.recover pr.1 pr.2) - L - avgW N pr)
        atTop (nhds 0) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      obtain ⟨N1, hN1⟩ := exists_nat_gt ((R : ℝ) * B / ε)
      refine ⟨max N1 1, fun N hN => ?_⟩
      rw [dist_zero_right]
      have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
      have hsub_eq : subtupleAvg (genShift (k := k)) J N g (T.recover pr.1 pr.2) - L - avgW N pr =
          (N : ℂ)⁻¹ * ∑ n ∈ Finset.Icc 1 N, ((∫ q, Z n q ∂ν) - L) := by
        have hN_ne : (N : ℂ) ≠ 0 := by exact_mod_cast (by omega : N ≠ 0)
        dsimp [subtupleAvg, avgW, W, Z, Gi]
        have hL_sum : L = (N : ℂ)⁻¹ * ∑ _n ∈ Finset.Icc 1 N, L := by
          simp [Nat.card_Icc]; field_simp
        conv_lhs => rw [hL_sum]
        rw [← mul_sub, ← mul_sub, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
        congr 1; refine Finset.sum_congr rfl fun n _ => by ring
      rw [hsub_eq, norm_mul, norm_inv, Complex.norm_natCast]
      have hsum_cut : (∑ n ∈ Finset.Icc 1 N, ((∫ q, Z n q ∂ν) - L)) =
          ∑ n ∈ (Finset.Icc 1 N).filter (· ≤ R), ((∫ q, Z n q ∂ν) - L) := by
        refine (Finset.sum_subset (Finset.filter_subset _ _) fun n hn hnot => ?_).symm
        have hgt : R < n := by simp only [Finset.mem_filter, hn, true_and, not_le] at hnot; exact hnot
        rw [hEZ n hgt, sub_self]
      rw [hsum_cut]
      have hcard_le : ((Finset.Icc 1 N).filter (· ≤ R)).card ≤ R := by
        calc ((Finset.Icc 1 N).filter (· ≤ R)).card
            ≤ (Finset.Icc 1 R).card := Finset.card_le_card fun n hn => by
              simp only [Finset.mem_filter, Finset.mem_Icc] at hn ⊢; omega
          _ = R := by simp [Nat.card_Icc]
      have hL_le : ‖L‖ ≤ M ^ J.card := by
        dsimp [L]; rw [norm_prod]
        calc ∏ i ∈ J, ‖∫ y, g i y ∂mu hk‖
            ≤ ∏ _i ∈ J, M := real_prod_le_prod J _ _ (fun _ _ => norm_nonneg _) fun i _ => by
              calc ‖∫ y, g i y ∂mu hk‖ ≤ ∫ y, ‖g i y‖ ∂mu hk := norm_integral_le_integral_norm _
                _ ≤ ∫ _y, M ∂mu hk := integral_mono_of_nonneg (ae_of_all _ fun _ => norm_nonneg _)
                    (integrable_const _) (ae_of_all _ fun y => hg_norm i y)
                _ = M := by simp
          _ = M ^ J.card := by simp
      have hterm_B : ∀ n, ‖(∫ q, Z n q ∂ν) - L‖ ≤ B := fun n => by
        have hInt : ‖∫ q, Z n q ∂ν‖ ≤ M ^ J.card := by
          calc ‖∫ q, Z n q ∂ν‖ ≤ ∫ q, ‖Z n q‖ ∂ν := norm_integral_le_integral_norm _
            _ ≤ ∫ _q, M ^ J.card ∂ν := integral_mono_of_nonneg (ae_of_all _ fun _ => norm_nonneg _)
                (integrable_const _) (ae_of_all _ fun q => hZ_norm n q)
            _ = M ^ J.card := by simp [ν]
        calc ‖(∫ q, Z n q ∂ν) - L‖ ≤ ‖∫ q, Z n q ∂ν‖ + ‖L‖ := norm_sub_le _ _
          _ ≤ M ^ J.card + M ^ J.card := add_le_add hInt hL_le
          _ = B := by dsimp [B]; ring
      calc (N : ℝ)⁻¹ * ‖∑ n ∈ (Finset.Icc 1 N).filter (· ≤ R), ((∫ q, Z n q ∂ν) - L)‖
          ≤ (N : ℝ)⁻¹ * ∑ n ∈ (Finset.Icc 1 N).filter (· ≤ R), ‖(∫ q, Z n q ∂ν) - L‖ := by
            gcongr; exact norm_sum_le _ _
        _ ≤ (N : ℝ)⁻¹ * ∑ _n ∈ (Finset.Icc 1 N).filter (· ≤ R), B := by
            gcongr with n _; exact hterm_B n
        _ = (N : ℝ)⁻¹ * (((Finset.Icc 1 N).filter (· ≤ R)).card : ℝ) * B := by simp [mul_assoc]
        _ ≤ (N : ℝ)⁻¹ * (R : ℝ) * B := by gcongr
        _ < ε := by
            have hN_gt : (R : ℝ) * B / ε < (N : ℝ) := lt_of_lt_of_le hN1 (by exact_mod_cast le_trans (le_max_left N1 1) hN)
            have hmul : (R : ℝ) * B < (N : ℝ) * ε := by
              have := (div_lt_iff₀ hε).mp hN_gt; linarith
            rw [inv_mul_eq_div, mul_comm, ← mul_div_assoc, div_lt_iff₀ hNpos]
            linarith
    have hcomb := hdiff_tail.add havgW_zero
    simp only [add_zero] at hcomb
    have hfinal := hcomb.add tendsto_const_nhds (b := L)
    simp only [sub_add_cancel, zero_add] at hfinal
    exact hfinal
  -- Push `hae_all_ν` forward along `T.recover` to `mu hk`!
  have hmp_split : MeasurePreserving T.split (mu hk) ν := by
    refine ⟨T.measurable_split, ?_⟩
    rw [← T.map_recover_eq_mu, Measure.map_map T.measurable_split T.measurable_recover]
    have hcomp : T.split ∘ (fun pr => T.recover pr.1 pr.2) = id := by
      funext ⟨p, r⟩; exact T.split_recover p r
    rw [hcomp, Measure.map_id]
  have hpull := hmp_split.quasiMeasurePreserving.ae hae_all_ν
  filter_upwards [hpull] with x hx
  rwa [T.recover_split x] at hx

/-! ### Part 4: Extension to All Bounded Measurable Functions via Maximal Ergodic Theorem -/

/-- **Proper Subtuple Almost-Everywhere Convergence (Section 4)**:
For every `k ≥ 2`, every proper subset `J ⊂ {1, ..., k}`, and every `k`-tuple of bounded measurable
functions `f_1, ..., f_k : SignSpace k → ℂ`, the ordinary ergodic averages along `J` converge
`μ_k`-almost everywhere to `∏_{i ∈ J} ∫ f_i dμ_k`. -/
theorem proper_subtuple_ae_convergence {k : ℕ} (hk : 2 ≤ k)
    (J : Finset (Fin k)) (hJ_ne : J ≠ Finset.univ)
    (f : Fin k → SignSpace k → ℂ)
    (hf_meas : ∀ i, Measurable (f i))
    (hf_bdd : ∀ i, ∃ C : ℝ, ∀ x, ‖f i x‖ ≤ C) :
    ∀ᵐ x ∂mu hk,
      Tendsto (fun N => subtupleAvg (genShift (k := k)) J N f x) atTop
        (nhds (∏ i ∈ J, ∫ y, f i y ∂mu hk)) := by
  classical
  let L : ℂ := ∏ i ∈ J, ∫ y, f i y ∂mu hk
  -- Uniform bound `M ≥ 1` on all `f i`.
  choose Ci hCi using hf_bdd
  let M : ℝ := max 1 (Finset.univ.sup' ⟨⟨0, by omega⟩, Finset.mem_univ _⟩ (fun i => max (Ci i) 0))
  have hM1 : 1 ≤ M := le_max_left _ _
  have hMpos : 0 < M := lt_of_lt_of_le one_pos hM1
  have hf_norm : ∀ i x, ‖f i x‖ ≤ M := fun i x =>
    calc ‖f i x‖ ≤ Ci i := hCi i x
      _ ≤ max (Ci i) 0 := le_max_left _ _
      _ ≤ Finset.univ.sup' _ _ := Finset.le_sup' (fun j => max (Ci j) 0) (Finset.mem_univ i)
      _ ≤ M := le_max_right _ _
  -- Show for every `ε > 0`, `μ {x | ¬ ∀ᶠ N, ‖subtupleAvg J N f x - L‖ < ε} = 0`!
  have hfor_eps : ∀ ε : ℝ, 0 < ε → ∀ᵐ x ∂mu hk, ∀ᶠ N in atTop, ‖subtupleAvg (genShift (k := k)) J N f x - L‖ < ε := by
    intro ε hε
    rw [ae_iff]
    let Bad : Set (SignSpace k) := {x | ¬ ∀ᶠ N in atTop, ‖subtupleAvg (genShift (k := k)) J N f x - L‖ < ε}
    -- Show `mu hk Bad ≤ ENNReal.ofReal η` for every `η > 0`, hence `mu hk Bad = 0`!
    have hle_all : ∀ η : ℝ, 0 < η → mu hk Bad ≤ ENNReal.ofReal η := by
      intro η hη
      -- Handle `J = ∅` trivially!
      by_cases hJ_emp : J = ∅
      · subst hJ_emp
        have hBad_emp : Bad = ∅ := by
          ext x; simp only [Bad, Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false, not_not]
          refine Filter.eventually_atTop.mpr ⟨1, fun N hN => ?_⟩
          have hN0 : (N : ℂ) ≠ 0 := by exact_mod_cast (by omega : N ≠ 0)
          have hval : subtupleAvg (genShift (k := k)) ∅ N f x = 1 := by
            simp [subtupleAvg, Nat.card_Icc]; field_simp
          have hL1 : L = 1 := by simp [L]
          rw [hval, hL1, sub_self, norm_zero]; exact hε
        rw [hBad_emp, measure_empty]; exact bot_le
      have hJcard_pos : (0 : ℝ) < (J.card : ℝ) := by
        exact_mod_cast Finset.card_pos.mpr (Finset.ne_empty_iff_nonempty.mp hJ_emp)
      let K_lip : ℝ := (J.card : ℝ) * M ^ J.card
      have hK_pos : 0 < K_lip := by positivity
      let a : ℝ := ε / (3 * K_lip)
      have ha_pos : 0 < a := by positivity
      let δ : ℝ := min (a * η / (J.card : ℝ)) (ε / (3 * K_lip))
      have hδ_pos : 0 < δ := lt_min (by positivity) (by positivity)
      -- Approximate each `f i` by a cylinder function `g i` with `‖g i x‖ ≤ M` and `∫ ‖f i - g i‖ < δ`!
      have happrox : ∀ i : Fin k, ∃ (Fi : Finset (Coord k)) (gi : SignSpace k → ℂ),
          IsCylinderFn Fi gi ∧ (∀ x, ‖gi x‖ ≤ M) ∧ ∫ x, ‖f i x - gi x‖ ∂mu hk < δ :=
        fun i => exists_bounded_cylinder_L1_approx (hf_meas i) hMpos.le (hf_norm i) hδ_pos
      choose F g hg_cyl hg_norm hg_L1 using happrox
      have hg_meas : ∀ i, Measurable (g i) := fun i => by
        have hfac : g i = (fun v : F i → Sign => g i (fun c => if hc : c ∈ F i then v ⟨c, hc⟩ else 0)) ∘ (F i).restrict := by
          funext x; exact hg_cyl i x _ fun c hc => by simp [hc, Finset.restrict_def]
        rw [hfac]
        exact (measurable_of_countable _).comp (Finset.measurable_restrict (F i))
      -- Difference of limits `‖L - Lg‖ < ε / 3`:
      let Lg : ℂ := ∏ i ∈ J, ∫ y, g i y ∂mu hk
      have hL_diff : ‖L - Lg‖ < ε / 3 := by
        -- Telescoping bound on `J` via `norm_prod_sub_prod_le` on `J ≃ Fin J.card`!
        let eJ : Fin J.card ≃ J := J.equivFin.symm
        have hL_eq : L = ∏ r : Fin J.card, ∫ y, f (eJ r).1 y ∂mu hk := by
          dsimp [L]; rw [← Finset.prod_attach J]; exact (Fintype.prod_equiv eJ _ _ (fun _ => rfl)).symm
        have hLg_eq : Lg = ∏ r : Fin J.card, ∫ y, g (eJ r).1 y ∂mu hk := by
          dsimp [Lg]; rw [← Finset.prod_attach J]; exact (Fintype.prod_equiv eJ _ _ (fun _ => rfl)).symm
        rw [hL_eq, hLg_eq]
        have hbound_f : ∀ r : Fin J.card, ‖∫ y, f (eJ r).1 y ∂mu hk‖ ≤ M := fun r =>
          calc ‖∫ y, f (eJ r).1 y ∂mu hk‖ ≤ ∫ y, ‖f (eJ r).1 y‖ ∂mu hk := norm_integral_le_integral_norm _
            _ ≤ ∫ _y, M ∂mu hk := integral_mono_of_nonneg (ae_of_all _ fun _ => norm_nonneg _)
                (integrable_const _) (ae_of_all _ fun y => hf_norm _ y)
            _ = M := by simp
        have hbound_g : ∀ r : Fin J.card, ‖∫ y, g (eJ r).1 y ∂mu hk‖ ≤ M := fun r =>
          calc ‖∫ y, g (eJ r).1 y ∂mu hk‖ ≤ ∫ y, ‖g (eJ r).1 y‖ ∂mu hk := norm_integral_le_integral_norm _
            _ ≤ ∫ _y, M ∂mu hk := integral_mono_of_nonneg (ae_of_all _ fun _ => norm_nonneg _)
                (integrable_const _) (ae_of_all _ fun y => hg_norm _ y)
            _ = M := by simp
        have htel := norm_prod_sub_prod_le (r := J.card) (C := M)
          (fun r => ∫ y, f (eJ r).1 y ∂mu hk) (fun r => ∫ y, g (eJ r).1 y ∂mu hk) hMpos.le hbound_f hbound_g
        have hpow_le : M ^ (J.card - 1) ≤ M ^ J.card := pow_le_pow_right₀ hM1 (Nat.sub_le _ _)
        calc ‖(∏ r : Fin J.card, ∫ y, f (eJ r).1 y ∂mu hk) - ∏ r : Fin J.card, ∫ y, g (eJ r).1 y ∂mu hk‖
            ≤ M ^ (J.card - 1) * ∑ r : Fin J.card, ‖(∫ y, f (eJ r).1 y ∂mu hk) - ∫ y, g (eJ r).1 y ∂mu hk‖ := htel
          _ ≤ M ^ J.card * ∑ r : Fin J.card, ∫ y, ‖f (eJ r).1 y - g (eJ r).1 y‖ ∂mu hk := by
              gcongr with r _
              have hIf : Integrable (f (eJ r).1) (mu hk) :=
                Integrable.of_bound (hf_meas _).aestronglyMeasurable M (ae_of_all _ (hf_norm _))
              have hIg : Integrable (g (eJ r).1) (mu hk) :=
                Integrable.of_bound (hg_meas _).aestronglyMeasurable M (ae_of_all _ (hg_norm _))
              rw [← integral_sub hIf hIg]
              exact norm_integral_le_integral_norm _
          _ < M ^ J.card * ∑ _r : Fin J.card, δ := by
              have hne : (Finset.univ : Finset (Fin J.card)).Nonempty :=
                ⟨⟨0, Finset.card_pos.mpr (Finset.ne_empty_iff_nonempty.mp hJ_emp)⟩, Finset.mem_univ _⟩
              exact mul_lt_mul_of_pos_left (Finset.sum_lt_sum_of_nonempty hne fun r _ => hg_L1 (eJ r).1) (by positivity)
          _ = K_lip * δ := by simp [K_lip]; ring
          _ ≤ K_lip * (ε / (3 * K_lip)) := by gcongr; exact min_le_right _ _
          _ = ε / 3 := by field_simp
      -- Maximal sets `E_i := {x | ↑a < birkhoffAverageSup (genShift i) (fun y => ‖(f i - g i) (genShift i y)‖) x}`!
      let h_err (i : Fin k) (y : SignSpace k) : ℂ := f i (genShift i y) - g i (genShift i y)
      let E (i : Fin k) : Set (SignSpace k) :=
        {x | (a : EReal) < birkhoffAverageSup (genShift i) (fun y => ‖h_err i y‖) x}
      have hE_meas_le : ∀ i : Fin k, mu hk (E i) ≤ ENNReal.ofReal (η / (J.card : ℝ)) := by
        intro i
        have hmp_i : MeasurePreserving (genShift i) (mu hk) (mu hk) := measurePreserving_shiftAct hk (gen i)⁻¹
        have hI_err : Integrable (h_err i) (mu hk) :=
          Integrable.of_bound (((hf_meas i).comp hmp_i.measurable).sub ((hg_meas i).comp hmp_i.measurable)).aestronglyMeasurable
            (2 * M) (ae_of_all _ fun y => by
              calc ‖f i (genShift i y) - g i (genShift i y)‖
                  ≤ ‖f i (genShift i y)‖ + ‖g i (genShift i y)‖ := norm_sub_le _ _
                _ ≤ M + M := add_le_add (hf_norm i _) (hg_norm i _)
                _ = 2 * M := by ring)
        have hmax := mul_measureReal_lt_birkhoffAverageSup_le_norm (mu hk) hmp_i hI_err a
        have hint_eq : ∫ y, ‖h_err i y‖ ∂mu hk = ∫ y, ‖f i y - g i y‖ ∂mu hk := by
          conv_rhs => rw [← hmp_i.map_eq]
          exact (integral_map hmp_i.measurable.aemeasurable
            (continuous_norm.measurable.comp ((hf_meas i).sub (hg_meas i))).aestronglyMeasurable).symm
        rw [hint_eq] at hmax
        have hreal_le : (mu hk).real (E i) ≤ η / (J.card : ℝ) := by
          have h1 : a * (mu hk).real (E i) ≤ δ := le_trans hmax (hg_L1 i).le
          have h2 : a * (mu hk).real (E i) ≤ a * η / (J.card : ℝ) := le_trans h1 (min_le_left _ _)
          have h3 : (mu hk).real (E i) ≤ (a * η / (J.card : ℝ)) / a := (le_div_iff₀' ha_pos).mpr h2
          calc (mu hk).real (E i) ≤ (a * η / (J.card : ℝ)) / a := h3
            _ = η / (J.card : ℝ) := by field_simp
        rw [← ENNReal.ofReal_toReal (measure_ne_top (mu hk) (E i))]
        exact ENNReal.ofReal_le_ofReal hreal_le
      -- Cylinder a.e. convergence for `g`: let `Null := {x | ¬ Tendsto (subtupleAvg J · g x) atTop (nhds Lg)}`.
      have hg_ae := proper_subtuple_ae_convergence_cylinder hk J hJ_ne g F hg_cyl (fun i => ⟨M, hg_norm i⟩)
      let Null : Set (SignSpace k) := {x | ¬ Tendsto (fun N => subtupleAvg (genShift (k := k)) J N g x) atTop (nhds Lg)}
      have hNull0 : mu hk Null = 0 := by rwa [ae_iff] at hg_ae
      -- Show `Bad ⊆ Null ∪ ⋃ i ∈ J, E i`!
      have hBad_sub : Bad ⊆ Null ∪ ⋃ i ∈ J, E i := by
        intro x hx
        by_contra hnot
        simp only [Set.mem_union, Set.mem_iUnion, not_or, not_exists] at hnot
        rcases hnot with ⟨hx_conv, hx_notE⟩
        simp only [Null, Set.mem_ofPred_eq, not_not] at hx_conv
        -- On `x ∉ Null ∪ ⋃ i ∈ J, E i`, `‖subtupleAvg J N f x - subtupleAvg J N g x‖ ≤ ε / 3` for ALL `N ≥ 1`!
        have hdiff_N : ∀ N : ℕ, 1 ≤ N →
            ‖subtupleAvg (genShift (k := k)) J N f x - subtupleAvg (genShift (k := k)) J N g x‖ ≤ ε / 3 := by
          intro N hN
          have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
          dsimp [subtupleAvg]
          rw [← mul_sub, norm_mul, norm_inv, Complex.norm_natCast, ← Finset.sum_sub_distrib]
          let eJ : Fin J.card ≃ J := J.equivFin.symm
          have hstep : ∀ n ∈ Finset.Icc 1 N,
              ‖(∏ i ∈ J, f i ((genShift i)^[n] x)) - ∏ i ∈ J, g i ((genShift i)^[n] x)‖ ≤
                M ^ J.card * ∑ i ∈ J, ‖f i ((genShift i)^[n] x) - g i ((genShift i)^[n] x)‖ := by
            intro n _
            have h1 : (∏ i ∈ J, f i ((genShift i)^[n] x)) = ∏ r : Fin J.card, f (eJ r).1 ((genShift (eJ r).1)^[n] x) := by
              rw [← Finset.prod_attach J]; exact (Fintype.prod_equiv eJ _ _ (fun _ => rfl)).symm
            have h2 : (∏ i ∈ J, g i ((genShift i)^[n] x)) = ∏ r : Fin J.card, g (eJ r).1 ((genShift (eJ r).1)^[n] x) := by
              rw [← Finset.prod_attach J]; exact (Fintype.prod_equiv eJ _ _ (fun _ => rfl)).symm
            rw [h1, h2]
            have htel := norm_prod_sub_prod_le (r := J.card) (C := M)
              (fun r => f (eJ r).1 ((genShift (eJ r).1)^[n] x))
              (fun r => g (eJ r).1 ((genShift (eJ r).1)^[n] x)) hMpos.le
              (fun r => hf_norm _ _) (fun r => hg_norm _ _)
            have hpow_le : M ^ (J.card - 1) ≤ M ^ J.card := pow_le_pow_right₀ hM1 (Nat.sub_le _ _)
            have hsum_eq : (∑ r : Fin J.card, ‖f (eJ r).1 ((genShift (eJ r).1)^[n] x) - g (eJ r).1 ((genShift (eJ r).1)^[n] x)‖) =
                ∑ i ∈ J, ‖f i ((genShift i)^[n] x) - g i ((genShift i)^[n] x)‖ := by
              rw [← Finset.sum_attach J]; exact Fintype.sum_equiv eJ _ _ (fun _ => rfl)
            rw [hsum_eq] at htel
            exact le_trans htel (mul_le_mul_of_nonneg_right hpow_le (Finset.sum_nonneg fun _ _ => norm_nonneg _))
          have havg_i : ∀ i ∈ J,
              (N : ℝ)⁻¹ * ∑ n ∈ Finset.Icc 1 N, ‖f i ((genShift i)^[n] x) - g i ((genShift i)^[n] x)‖ ≤ a := by
            intro i hi
            have hnot_lt : ¬ ((a : EReal) < birkhoffAverageSup (genShift i) (fun y => ‖h_err i y‖) x) :=
              hx_notE i hi
            have hle_a : birkhoffAverage ℝ (genShift i) (fun y => ‖h_err i y‖) N x ≤ a := by
              have hle_sup : ((birkhoffAverage ℝ (genShift i) (fun y => ‖h_err i y‖) N x : ℝ) : EReal) ≤
                  birkhoffAverageSup (genShift i) (fun y => ‖h_err i y‖) x :=
                le_iSup (fun m => ((birkhoffAverage ℝ (genShift i) (fun y => ‖h_err i y‖) m x : ℝ) : EReal)) N
              exact EReal.coe_le_coe_iff.mp (le_trans hle_sup (not_lt.mp hnot_lt))
            have hba_eq : birkhoffAverage ℝ (genShift i) (fun y => ‖h_err i y‖) N x =
                (N : ℝ)⁻¹ * ∑ n ∈ Finset.Icc 1 N, ‖f i ((genShift i)^[n] x) - g i ((genShift i)^[n] x)‖ := by
              rw [birkhoffAverage, birkhoffSum, smul_eq_mul]
              congr 1
              refine Finset.sum_bij (fun m _ => m + 1) ?_ ?_ ?_ ?_
              · intro m hm; simp only [Finset.mem_range, Finset.mem_Icc] at hm ⊢; omega
              · intro m₁ _ m₂ _ h; omega
              · intro n hn; simp only [Finset.mem_Icc] at hn
                exact ⟨n - 1, Finset.mem_range.mpr (by omega), by omega⟩
              · intro m _
                dsimp [h_err]
                have hcomm : genShift i ((genShift i)^[m] x) = (genShift i)^[m] (genShift i x) :=
                  (Function.iterate_succ_apply' (genShift i) m x).symm.trans (Function.iterate_succ_apply (genShift i) m x)
                rw [hcomm]
            rwa [← hba_eq]
          calc (N : ℝ)⁻¹ * ‖∑ n ∈ Finset.Icc 1 N, ((∏ i ∈ J, f i ((genShift i)^[n] x)) - ∏ i ∈ J, g i ((genShift i)^[n] x))‖
              ≤ (N : ℝ)⁻¹ * ∑ n ∈ Finset.Icc 1 N, ‖(∏ i ∈ J, f i ((genShift i)^[n] x)) - ∏ i ∈ J, g i ((genShift i)^[n] x)‖ := by
                gcongr; exact norm_sum_le _ _
            _ ≤ (N : ℝ)⁻¹ * ∑ n ∈ Finset.Icc 1 N, (M ^ J.card * ∑ i ∈ J, ‖f i ((genShift i)^[n] x) - g i ((genShift i)^[n] x)‖) := by
                gcongr with n hn; exact hstep n hn
            _ = M ^ J.card * ∑ i ∈ J, ((N : ℝ)⁻¹ * ∑ n ∈ Finset.Icc 1 N, ‖f i ((genShift i)^[n] x) - g i ((genShift i)^[n] x)‖) := by
                have hL : (N : ℝ)⁻¹ * ∑ n ∈ Finset.Icc 1 N, (M ^ J.card * ∑ i ∈ J, ‖f i ((genShift i)^[n] x) - g i ((genShift i)^[n] x)‖) =
                    (N : ℝ)⁻¹ * M ^ J.card * ∑ n ∈ Finset.Icc 1 N, ∑ i ∈ J, ‖f i ((genShift i)^[n] x) - g i ((genShift i)^[n] x)‖ := by
                  rw [← Finset.mul_sum, mul_assoc]
                rw [hL, Finset.sum_comm, Finset.mul_sum, Finset.mul_sum]
                refine Finset.sum_congr rfl fun i _ => ?_
                ring
            _ ≤ M ^ J.card * ∑ _i ∈ J, a := by
                gcongr with i hi; exact havg_i i hi
            _ = K_lip * a := by simp [K_lip]; ring
            _ = ε / 3 := by dsimp [a]; field_simp
        -- Eventually `‖subtupleAvg J N g x - Lg‖ < ε / 3`!
        rcases Metric.tendsto_atTop.mp hx_conv (ε / 3) (by linarith) with ⟨N0, hN0⟩
        apply hx
        refine Filter.eventually_atTop.mpr ⟨max N0 1, fun N hN => ?_⟩
        have h1 := hdiff_N N (le_trans (le_max_right N0 1) hN)
        have h2 : ‖subtupleAvg (genShift (k := k)) J N g x - Lg‖ < ε / 3 := by
          simpa [dist_eq_norm] using hN0 N (le_trans (le_max_left N0 1) hN)
        have htri1 := norm_add_le
          (subtupleAvg (genShift (k := k)) J N f x - subtupleAvg (genShift (k := k)) J N g x +
            (subtupleAvg (genShift (k := k)) J N g x - Lg)) (Lg - L)
        have htri2 := norm_add_le
          (subtupleAvg (genShift (k := k)) J N f x - subtupleAvg (genShift (k := k)) J N g x)
          (subtupleAvg (genShift (k := k)) J N g x - Lg)
        have heq_t : subtupleAvg (genShift (k := k)) J N f x - L =
            subtupleAvg (genShift (k := k)) J N f x - subtupleAvg (genShift (k := k)) J N g x +
              (subtupleAvg (genShift (k := k)) J N g x - Lg) + (Lg - L) := by ring
        rw [heq_t]
        have hrev : ‖Lg - L‖ = ‖L - Lg‖ := norm_sub_rev Lg L
        linarith
      calc mu hk Bad
          ≤ mu hk (Null ∪ ⋃ i ∈ J, E i) := measure_mono hBad_sub
        _ ≤ mu hk Null + mu hk (⋃ i ∈ J, E i) := measure_union_le _ _
        _ = mu hk (⋃ i ∈ J, E i) := by rw [hNull0, zero_add]
        _ ≤ ∑ i ∈ J, mu hk (E i) := measure_biUnion_finset_le J E
        _ ≤ ∑ _i ∈ J, ENNReal.ofReal (η / (J.card : ℝ)) := Finset.sum_le_sum fun i _ => hE_meas_le i
        _ = (J.card : ℝ≥0∞) * ENNReal.ofReal (η / (J.card : ℝ)) := by simp
        _ = ENNReal.ofReal ((J.card : ℝ) * (η / (J.card : ℝ))) := by
            rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
        _ = ENNReal.ofReal η := by congr 1; field_simp
    -- Since `mu hk Bad ≤ ENNReal.ofReal η` for all `η > 0`, `mu hk Bad = 0`!
    by_contra hne0
    have hpos : 0 < mu hk Bad := pos_iff_ne_zero.mpr hne0
    have hfin : mu hk Bad ≠ ⊤ := measure_ne_top (mu hk) Bad
    have hreal_pos : 0 < (mu hk Bad).toReal := ENNReal.toReal_pos hne0 hfin
    have hle := hle_all ((mu hk Bad).toReal / 2) (by linarith)
    have h1 := ENNReal.toReal_mono ENNReal.ofReal_ne_top hle
    rw [ENNReal.toReal_ofReal (by linarith)] at h1
    linarith
  -- Intersect over `ε = 1 / (r + 1)` (`r : ℕ`)!
  have hcount : ∀ᵐ x ∂mu hk, ∀ r : ℕ, ∀ᶠ N in atTop,
      ‖subtupleAvg (genShift (k := k)) J N f x - L‖ < ((r : ℝ) + 1)⁻¹ :=
    ae_all_iff.mpr fun r => hfor_eps ((r : ℝ) + 1)⁻¹ (by positivity)
  filter_upwards [hcount] with x hx
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨r, hr⟩ := exists_nat_one_div_lt hε
  rcases Filter.eventually_atTop.mp (hx r) with ⟨N0, hN0⟩
  refine ⟨N0, fun N hN => ?_⟩
  rw [dist_eq_norm]
  exact lt_trans (hN0 N hN) (by simpa [one_div] using hr)

end FreeGroupErgodic
