-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FreeGroupErgodic.MixingAndNorm
public import Mathlib.GroupTheory.FreeGroup.CyclicallyReduced
public import Mathlib.GroupTheory.FreeGroup.IsFreeGroup
public import Mathlib.MeasureTheory.Constructions.Polish.Basic

/-!
# Lemma 5 and Proposition 6 — Generator-Line Tree and Bernoulli Restrictions

Proves:
1. Product-measure regrouping lemmas for `Measure.infinitePi` (`infinitePi` curry/uncurry and
   pairing `(H → A) × (H → B) ≃ᵐ (H → A × B)`), plus `StandardBorelSpace` instances.
2. Conjugation invariance, nonzero-power stability, and `Subgroup.closure {w}` → `ℤ`-shift
   conversion for `IsBernoulliTransform`.
3. General equivariant tree-recovery isomorphism (`EquivariantTreeData`) → `IsBernoulliAction`.
4. **Lemma 5** (`lemma5_subtree_bernoulli`): the center/generator-line graph is a tree, and
   any subgroup `H` preserving a connected subtree containing a center with at least one
   incident line outside the subtree at every center in it acts as a Bernoulli shift.
5. **Proposition 6**:
   - Every nonempty proper coordinate subgroup `H_J = ⟨s_i : i ∈ J⟩` acts as a Bernoulli shift
     (`prop6_proper_subgroup_bernoulli`).
   - For `k ≥ 3`, every nonidentity element `g ∈ F_k` acts as a Bernoulli transformation
     (`prop6_cyclic_bernoulli_of_ge_three`).
-/

@[expose] public section

open MeasureTheory Filter Topology
open scoped ENNReal BigOperators Classical

namespace FreeGroupErgodic

/-! ### Part 1: `infinitePi` Regrouping and `StandardBorelSpace` Helpers -/

lemma standardBorel_pi_sign (I : Type*) [Countable I] : StandardBorelSpace (I → Sign) := by
  have : DiscreteTopology Sign := inferInstance
  have : PolishSpace Sign := inferInstance
  have : BorelSpace Sign := ⟨le_antisymm (fun s _ =>
    MeasurableSpace.measurableSet_generateFrom (isOpen_discrete s)) le_top⟩
  have : PolishSpace (I → Sign) := inferInstance
  have : BorelSpace (I → Sign) := Pi.borelSpace
  exact inferInstance

lemma standardBorel_pi_seq (I : Type*) [Countable I] : StandardBorelSpace (I → ℕ+ → Sign) := by
  have : StandardBorelSpace (ℕ+ → Sign) := standardBorel_pi_sign ℕ+
  have : DiscreteTopology Sign := inferInstance
  have : PolishSpace Sign := inferInstance
  have : BorelSpace Sign := ⟨le_antisymm (fun s _ =>
    MeasurableSpace.measurableSet_generateFrom (isOpen_discrete s)) le_top⟩
  have : PolishSpace (ℕ+ → Sign) := inferInstance
  have : BorelSpace (ℕ+ → Sign) := Pi.borelSpace
  have : PolishSpace (I → ℕ+ → Sign) := inferInstance
  have : BorelSpace (I → ℕ+ → Sign) := Pi.borelSpace
  exact inferInstance

/-- Currying `(H × J → A) ≃ᵐ (H → J → A)` preserves `Measure.infinitePi`. -/
lemma infinitePi_map_curry {H J A : Type*} [MeasurableSpace A]
    (ν : Measure A) [IsProbabilityMeasure ν] :
    Measure.map (fun (f : H × J → A) (h : H) (j : J) => f (h, j))
      (Measure.infinitePi (fun _ : H × J => ν)) =
    Measure.infinitePi (fun _ : H => Measure.infinitePi (fun _ : J => ν)) := by
  have hmeas : Measurable (fun (f : H × J → A) (h : H) (j : J) => f (h, j)) :=
    Measurable.of_eval fun h => Measurable.of_eval fun j => measurable_pi_apply (h, j)
  have : IsProbabilityMeasure (Measure.map (fun (f : H × J → A) (h : H) (j : J) => f (h, j))
      (Measure.infinitePi (fun _ : H × J => ν))) := by
    constructor
    rw [Measure.map_apply hmeas MeasurableSet.univ, Set.preimage_univ, measure_univ]
  refine Measure.eq_infinitePi_generateFrom (μ := fun _ : H => Measure.infinitePi (fun _ : J => ν))
    (C := fun _ : H => {S | ∃ (F : Finset J) (t : J → Set A), (∀ j ∈ F, MeasurableSet (t j)) ∧ S = Set.pi (F : Set J) t})
    ?_ ?_ ?_
  · intro _
    apply le_antisymm
    · refine MeasurableSpace.generateFrom_le fun S hS => ?_
      rcases hS with ⟨F, t, ht, rfl⟩
      exact MeasurableSet.pi F.countable_toSet fun j hj => ht j hj
    · refine iSup_le fun j => ?_
      rintro S ⟨t, ht, rfl⟩
      refine MeasurableSpace.measurableSet_generateFrom
        ⟨({j} : Finset J), fun j' => if j' = j then t else Set.univ,
        fun j' hj' => by rw [Finset.mem_singleton.mp hj']; simpa using ht, ?_⟩
      ext g; simp
  · intro _
    rintro S₁ ⟨F₁, t₁, ht₁, rfl⟩ S₂ ⟨F₂, t₂, ht₂, rfl⟩ _
    refine ⟨F₁ ∪ F₂, fun j => (if j ∈ F₁ then t₁ j else Set.univ) ∩ (if j ∈ F₂ then t₂ j else Set.univ),
      fun j _ => MeasurableSet.inter (by split_ifs with h <;> [exact ht₁ j h; exact MeasurableSet.univ])
        (by split_ifs with h <;> [exact ht₂ j h; exact MeasurableSet.univ]), ?_⟩
    ext g
    simp only [Set.mem_inter_iff, Set.mem_pi, Finset.mem_coe, Finset.mem_union]
    constructor
    · rintro ⟨h1, h2⟩ j (hj | hj)
      · exact ⟨by simp [hj, h1 j hj], by split_ifs with h <;> [exact h2 j h; trivial]⟩
      · exact ⟨by split_ifs with h <;> [exact h1 j h; trivial], by simp [hj, h2 j hj]⟩
    · intro h
      refine ⟨fun j hj => ?_, fun j hj => ?_⟩
      · have := (h j (Or.inl hj)).1; simpa [hj] using this
      · have := (h j (Or.inr hj)).2; simpa [hj] using this
  · intro s t ht
    choose Fj tj htj hteq using fun h : s => ht h.1 h.2
    have hmeas_pi : MeasurableSet (Set.pi (s : Set H) t) := by
      refine MeasurableSet.pi s.countable_toSet fun h hh => ?_
      rw [hteq ⟨h, hh⟩]
      exact MeasurableSet.pi (Fj ⟨h, hh⟩).countable_toSet fun j hj => htj ⟨h, hh⟩ j hj
    rw [Measure.map_apply hmeas hmeas_pi]
    let K : Finset (H × J) := s.attach.biUnion fun h => (Fj h).image fun j => (h.1, j)
    let u (p : H × J) : Set A := if hp : p.1 ∈ s then tj ⟨p.1, hp⟩ p.2 else Set.univ
    have hpre : (fun (f : H × J → A) (h : H) (j : J) => f (h, j)) ⁻¹' Set.pi (s : Set H) t =
        Set.pi (K : Set (H × J)) u := by
      ext f
      simp only [Set.mem_preimage, Set.mem_pi, Finset.mem_coe, K, Finset.mem_biUnion,
        Finset.mem_attach, true_and, Finset.mem_image, u]
      constructor
      · rintro hf ⟨h, j⟩ ⟨⟨h', hh'⟩, j', hj', hpair⟩
        rcases Prod.mk.inj hpair with ⟨rfl, rfl⟩
        simp only [hh', ↓reduceDIte]
        have hfh := hf h' hh'
        rw [hteq ⟨h', hh'⟩] at hfh
        exact hfh j' hj'
      · intro hf h hh
        rw [hteq ⟨h, hh⟩]
        intro j hj
        have := hf (h, j) ⟨⟨h, hh⟩, j, hj, rfl⟩
        simpa [hh] using this
    rw [hpre, Measure.infinitePi_pi (μ := fun _ : H × J => ν) (fun p hp => by
      dsimp [u]; split_ifs with hps
      · rcases Finset.mem_biUnion.mp hp with ⟨⟨h', hh'⟩, _, hpimg⟩
        rcases Finset.mem_image.mp hpimg with ⟨j', hj', hpair⟩
        rcases p with ⟨ph, pj⟩
        simp only [Prod.mk.injEq] at hpair
        rcases hpair with ⟨rfl, rfl⟩
        exact htj ⟨h', hh'⟩ j' hj'
      · exact MeasurableSet.univ)]
    have hdisj : ∀ h₁ ∈ s.attach, ∀ h₂ ∈ s.attach, h₁ ≠ h₂ →
        Disjoint ((Fj h₁).image fun j => (h₁.1, j)) ((Fj h₂).image fun j => (h₂.1, j)) := by
      intro h₁ _ h₂ _ hne
      rw [Finset.disjoint_left]
      intro p hp1 hp2
      rcases Finset.mem_image.mp hp1 with ⟨j₁, _, rfl⟩
      rcases Finset.mem_image.mp hp2 with ⟨j₂, _, hpair⟩
      exact hne (Subtype.ext (congrArg Prod.fst hpair).symm)
    rw [Finset.prod_biUnion hdisj, ← Finset.prod_attach s]
    refine Finset.prod_congr rfl fun ⟨h, hh⟩ _ => ?_
    rw [hteq ⟨h, hh⟩, Measure.infinitePi_pi (μ := fun _ : J => ν) (fun j hj => htj ⟨h, hh⟩ j hj),
      Finset.prod_image (fun j₁ _ j₂ _ heq => congrArg Prod.snd heq)]
    refine Finset.prod_congr rfl fun j _ => by simp [u, hh]

/-- Pairing `(H → A) × (H → B) → (H → A × B)` sends `infinitePi α × infinitePi β` to `infinitePi (α.prod β)`. -/
lemma infinitePi_prod_map_zip {H A B : Type*} [MeasurableSpace A] [MeasurableSpace B]
    (α : Measure A) (β : Measure B) [IsProbabilityMeasure α] [IsProbabilityMeasure β] :
    Measure.map (fun (fg : (H → A) × (H → B)) (h : H) => (fg.1 h, fg.2 h))
      ((Measure.infinitePi (fun _ : H => α)).prod (Measure.infinitePi (fun _ : H => β))) =
    Measure.infinitePi (fun _ : H => α.prod β) := by
  have hmeas : Measurable (fun (fg : (H → A) × (H → B)) (h : H) => (fg.1 h, fg.2 h)) :=
    Measurable.of_eval fun h => ((measurable_pi_apply h).comp measurable_fst).prodMk
      ((measurable_pi_apply h).comp measurable_snd)
  have : IsProbabilityMeasure (Measure.map (fun (fg : (H → A) × (H → B)) (h : H) => (fg.1 h, fg.2 h))
      ((Measure.infinitePi (fun _ : H => α)).prod (Measure.infinitePi (fun _ : H => β)))) := by
    constructor
    rw [Measure.map_apply hmeas MeasurableSet.univ, Set.preimage_univ, measure_univ]
  refine Measure.eq_infinitePi_generateFrom (μ := fun _ : H => α.prod β)
    (C := fun _ : H => Set.image2 (fun U V => U ×ˢ V) {s : Set A | MeasurableSet s} {t : Set B | MeasurableSet t})
    (fun _ => generateFrom_prod)
    (fun _ => isPiSystem_prod) ?_
  intro s t ht
  have hUV_ex : ∀ h : s, ∃ (U : Set A) (V : Set B), MeasurableSet U ∧ MeasurableSet V ∧ U ×ˢ V = t h.1 := by
    intro h
    rcases ht h.1 h.2 with ⟨U, hU, V, hV, hUV⟩
    exact ⟨U, V, hU, hV, hUV⟩
  choose U V hU hV hUV using hUV_ex
  have hmeas_pi : MeasurableSet (Set.pi (s : Set H) t) :=
    MeasurableSet.pi s.countable_toSet fun h hh => by rw [← hUV ⟨h, hh⟩]; exact (hU ⟨h, hh⟩).prod (hV ⟨h, hh⟩)
  rw [Measure.map_apply hmeas hmeas_pi]
  let SA : Set (H → A) := Set.pi (s : Set H) (fun h => if hh : h ∈ s then U ⟨h, hh⟩ else Set.univ)
  let SB : Set (H → B) := Set.pi (s : Set H) (fun h => if hh : h ∈ s then V ⟨h, hh⟩ else Set.univ)
  have hpre : (fun (fg : (H → A) × (H → B)) (h : H) => (fg.1 h, fg.2 h)) ⁻¹' Set.pi (s : Set H) t =
      SA ×ˢ SB := by
    ext ⟨f, g⟩
    simp only [Set.mem_preimage, Set.mem_pi, Finset.mem_coe, Set.mem_prod, SA, SB]
    constructor
    · intro hfg
      refine ⟨fun h hh => ?_, fun h hh => ?_⟩
      · have := hfg h hh; rw [← hUV ⟨h, hh⟩] at this; simpa [hh] using this.1
      · have := hfg h hh; rw [← hUV ⟨h, hh⟩] at this; simpa [hh] using this.2
    · rintro ⟨hf, hg⟩ h hh
      rw [← hUV ⟨h, hh⟩]
      exact ⟨by simpa [hh] using hf h hh, by simpa [hh] using hg h hh⟩
  rw [hpre, Measure.prod_prod,
    Measure.infinitePi_pi (μ := fun _ : H => α) (fun h hh => by simp only [hh, ↓reduceDIte]; exact hU ⟨h, hh⟩),
    Measure.infinitePi_pi (μ := fun _ : H => β) (fun h hh => by simp only [hh, ↓reduceDIte]; exact hV ⟨h, hh⟩),
    ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun h hh => ?_
  simp only [hh, ↓reduceDIte]
  rw [← hUV ⟨h, hh⟩, Measure.prod_prod]

/-! ### Part 2: Conjugation, Powers, and `ℤ`-Shift Conversion for Bernoulli Transformations -/

lemma isBernoulliTransform_conj {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {T g ginv : X → X} (hT : IsBernoulliTransform T μ)
    (hg : MeasurePreserving g μ μ) (hginv : MeasurePreserving ginv μ μ)
    (h1 : ∀ x, g (ginv x) = x) (h2 : ∀ x, ginv (g x) = x) :
    IsBernoulliTransform (fun x => g (T (ginv x))) μ := by
  rcases hT with ⟨B, mB, hSB, β, hPβ, φ, ψ, hφ, hψ, hψφ, hφψ, heq⟩
  refine ⟨B, mB, hSB, β, hPβ, φ ∘ ginv, g ∘ ψ, hφ.comp hginv, hg.comp hψ, ?_, ?_, ?_⟩
  · have hpull := hginv.quasiMeasurePreserving.ae hψφ
    filter_upwards [hpull] with x hx
    simp only [Function.comp_apply, hx, h1]
  · filter_upwards [hφψ] with ω hω
    simp only [Function.comp_apply, h2, hω]
  · have hpull := hginv.quasiMeasurePreserving.ae heq
    filter_upwards [hpull] with x hx
    simp only [Function.comp_apply, h2]
    exact hx

/-- If `T` is a Bernoulli transformation (with measure-preserving inverse `Tinv`) and `d : ℤ`, `d ≠ 0`,
then `T^d` is a Bernoulli transformation (grouping coordinates by cosets of `dℤ`). -/
lemma isBernoulliTransform_zpow {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {T Tinv : X → X} (hT : IsBernoulliTransform T μ)
    (hT_mp : MeasurePreserving T μ μ) (hTinv_mp : MeasurePreserving Tinv μ μ)
    (hinv1 : ∀ x, T (Tinv x) = x) (hinv2 : ∀ x, Tinv (T x) = x)
    (d : ℤ) (hd : d ≠ 0) :
    IsBernoulliTransform (fun x => if 0 ≤ d then T^[d.natAbs] x else Tinv^[d.natAbs] x) μ := by
  rcases hT with ⟨B, mB, hSB, β, hPβ, φ, ψ, hφ, hψ, hψφ, hφψ, heq⟩
  have heq_inv : ∀ᵐ x ∂μ, φ (Tinv x) = fun n => φ x (n + 1) := by
    have hpull := hTinv_mp.quasiMeasurePreserving.ae heq
    filter_upwards [hpull] with x hx
    rw [hinv1] at hx
    funext n
    have := congrFun hx (n + 1)
    simpa using this.symm
  have hiter_pos : ∀ m : ℕ, ∀ᵐ x ∂μ, φ (T^[m] x) = fun n => φ x (n - (m : ℤ)) := by
    intro m
    induction m with
    | zero => filter_upwards with x; funext n; simp
    | succ m ih =>
      have hpull := hT_mp.quasiMeasurePreserving.ae ih
      filter_upwards [heq, hpull] with x hx1 hx2
      rw [Function.iterate_succ_apply, hx2, hx1]
      funext n
      apply congrArg (φ x); push_cast; ring
  have hiter_neg : ∀ m : ℕ, ∀ᵐ x ∂μ, φ (Tinv^[m] x) = fun n => φ x (n + (m : ℤ)) := by
    intro m
    induction m with
    | zero => filter_upwards with x; funext n; simp
    | succ m ih =>
      have hpull := hTinv_mp.quasiMeasurePreserving.ae ih
      filter_upwards [heq_inv, hpull] with x hx1 hx2
      rw [Function.iterate_succ_apply, hx2, hx1]
      funext n
      apply congrArg (φ x); push_cast; ring
  let m : ℕ := d.natAbs
  have hm_pos : 0 < m := Int.natAbs_pos.mpr hd
  let sgn : ℤ := if 0 ≤ d then 1 else -1
  have hsgn_sq : sgn * sgn = 1 := by dsimp [sgn]; split_ifs <;> norm_num
  let e : ℤ × Fin m ≃ ℤ :=
    { toFun := fun qr => sgn * (qr.1 * (m : ℤ) + (qr.2 : ℤ))
      invFun := fun z =>
        let z' := sgn * z
        (z' / (m : ℤ), ⟨(z' % (m : ℤ)).toNat, by
          have hmZ : (0 : ℤ) < (m : ℤ) := by exact_mod_cast hm_pos
          have h1 : 0 ≤ z' % (m : ℤ) := Int.emod_nonneg z' hmZ.ne'
          have h2 : z' % (m : ℤ) < (m : ℤ) := Int.emod_lt_of_pos z' hmZ
          omega⟩)
      left_inv := fun ⟨q, r⟩ => by
        have hmZ : (0 : ℤ) < (m : ℤ) := by exact_mod_cast hm_pos
        have hr1 : (0 : ℤ) ≤ (r : ℤ) := by positivity
        have hr2 : (r : ℤ) < (m : ℤ) := by exact_mod_cast r.isLt
        have hz : sgn * (sgn * (q * (m : ℤ) + (r : ℤ))) = q * (m : ℤ) + (r : ℤ) := by
          rw [← mul_assoc, hsgn_sq, one_mul]
        apply Prod.ext
        · dsimp only
          rw [hz, mul_comm q (m : ℤ), Int.mul_add_ediv_left _ _ hmZ.ne', Int.ediv_eq_zero_of_lt hr1 hr2, add_zero]
        · apply Fin.ext
          dsimp only
          rw [hz, mul_comm q (m : ℤ), Int.mul_add_emod_self_left, Int.emod_eq_of_lt hr1 hr2]
          exact Int.toNat_natCast r.1
      right_inv := fun z => by
        have hmZ : (0 : ℤ) < (m : ℤ) := by exact_mod_cast hm_pos
        have hnn : 0 ≤ (sgn * z) % (m : ℤ) := Int.emod_nonneg _ hmZ.ne'
        dsimp only
        rw [Int.toNat_of_nonneg hnn, mul_comm ((sgn * z) / (m : ℤ)) (m : ℤ), Int.mul_ediv_add_emod,
          ← mul_assoc, hsgn_sq, one_mul] }
  letI : MeasurableSpace B := mB
  haveI : StandardBorelSpace B := hSB
  let B' := Fin m → B
  let β' : Measure B' := Measure.infinitePi (fun _ : Fin m => β)
  have hSB' : StandardBorelSpace B' := inferInstance
  have hPβ' : IsProbabilityMeasure β' := inferInstance
  -- Pack `ω : ℤ → B` into `pack ω : ℤ → (Fin m → B)` via `pack ω q r := ω (e (q, r))`.
  let pack : (ℤ → B) → (ℤ → B') := fun ω q r => ω (e (q, r))
  let unpack : (ℤ → B') → (ℤ → B) := fun ω' z => ω' (e.symm z).1 (e.symm z).2
  have hpack_meas : Measurable pack :=
    Measurable.of_eval fun q => Measurable.of_eval fun r => measurable_pi_apply (e (q, r))
  have hunpack_meas : Measurable unpack :=
    Measurable.of_eval fun z => (measurable_pi_apply (e.symm z).2).comp (measurable_pi_apply (e.symm z).1)
  have hpack_map : Measure.map pack (Measure.infinitePi (fun _ : ℤ => β)) =
      Measure.infinitePi (fun _ : ℤ => β') := by
    have h1 : pack = (fun (f : ℤ × Fin m → B) q r => f (q, r)) ∘ (fun ω p => ω (e p)) := rfl
    have hm1 : Measurable (fun (f : ℤ × Fin m → B) q r => f (q, r)) :=
      Measurable.of_eval fun q => Measurable.of_eval fun r => measurable_pi_apply (q, r)
    have hm2 : Measurable (fun (ω : ℤ → B) (p : ℤ × Fin m) => ω (e p)) :=
      Measurable.of_eval fun p => measurable_pi_apply (e p)
    rw [h1, ← Measure.map_map hm1 hm2]
    have hreidx : Measure.map (fun (ω : ℤ → B) (p : ℤ × Fin m) => ω (e p))
        (Measure.infinitePi (fun _ : ℤ => β)) = Measure.infinitePi (fun _ : ℤ × Fin m => β) := by
      have hmap := Measure.infinitePi_map_piCongrLeft (μ := fun _ : ℤ × Fin m => β) e.symm
      have hfun : (fun (ω : ℤ → B) (p : ℤ × Fin m) => ω (e p)) =
          (MeasurableEquiv.piCongrLeft (fun _ : ℤ × Fin m => B) e.symm) := by
        funext ω p; simp [MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft]
      rw [hfun]; exact hmap
    rw [hreidx]
    exact infinitePi_map_curry β
  have hunpack_map : Measure.map unpack (Measure.infinitePi (fun _ : ℤ => β')) =
      Measure.infinitePi (fun _ : ℤ => β) := by
    rw [← hpack_map, Measure.map_map hunpack_meas hpack_meas]
    have hcomp : unpack ∘ pack = id := by
      funext ω z; simp [unpack, pack]
    rw [hcomp, Measure.map_id]
  have hφ' : MeasurePreserving (pack ∘ φ) μ (Measure.infinitePi (fun _ : ℤ => β')) :=
    MeasurePreserving.comp ⟨hpack_meas, hpack_map⟩ hφ
  have hψ' : MeasurePreserving (ψ ∘ unpack) (Measure.infinitePi (fun _ : ℤ => β')) μ :=
    hψ.comp ⟨hunpack_meas, hunpack_map⟩
  refine ⟨B', inferInstance, hSB', β', hPβ', pack ∘ φ, ψ ∘ unpack, hφ', hψ', ?_, ?_, ?_⟩
  · filter_upwards [hψφ] with x hx
    simp only [Function.comp_apply]
    have : unpack (pack (φ x)) = φ x := by funext z; simp [unpack, pack]
    rw [this, hx]
  · have hpull := (MeasurePreserving.quasiMeasurePreserving ⟨hunpack_meas, hunpack_map⟩).ae hφψ
    filter_upwards [hpull] with ω' hω'
    simp only [Function.comp_apply, hω']
    funext q r; simp [pack, unpack]
  · by_cases hd0 : 0 ≤ d
    · filter_upwards [hiter_pos m] with x hx
      simp only [Function.comp_apply, hd0, ↓reduceIte]
      rw [hx]
      funext q r
      dsimp [pack, e, sgn]
      simp only [hd0, ↓reduceIte]
      congr 1; ring
    · filter_upwards [hiter_neg m] with x hx
      simp only [Function.comp_apply, hd0, ↓reduceIte]
      rw [hx]
      funext q r
      dsimp [pack, e, sgn]
      simp only [hd0, ↓reduceIte]
      congr 1; ring

/-- Any nonidentity element `w ∈ F_k` has infinite order (`n ↦ w^n` is injective on `ℤ`). -/
lemma freeGen_zpow_injective {k : ℕ} {w : FreeGen k} (hw : w ≠ 1) :
    Function.Injective (fun n : ℤ => w ^ n) := by
  intro a b hab
  by_contra hne
  have hpow1 : w ^ (a - b) = 1 := by
    have hab' : w ^ a = w ^ b := hab
    rw [zpow_sub, hab', mul_inv_cancel]
  have hne0 : a - b ≠ 0 := sub_ne_zero.mpr hne
  let c : FreeGen k := FreeGroup.mk (FreeGroup.reduceCyclically w.toWord)
  let u : FreeGen k := FreeGroup.mk (FreeGroup.reduceCyclically.conjugator w.toWord)
  have hconj : u * c * u⁻¹ = w := by
    have h := FreeGroup.reduceCyclically.conj_conjugator_reduceCyclically w.toWord
    have hmk : FreeGroup.mk (FreeGroup.reduceCyclically.conjugator w.toWord ++
        FreeGroup.reduceCyclically w.toWord ++
        FreeGroup.invRev (FreeGroup.reduceCyclically.conjugator w.toWord)) = w := by
      rw [h, FreeGroup.mk_toWord]
    dsimp [u, c]
    exact hmk
  have hc_ne1 : c ≠ 1 := by
    intro hc1; apply hw; rw [← hconj, hc1, mul_one, mul_inv_cancel]
  have hc_cr : FreeGroup.IsCyclicallyReduced (FreeGroup.reduceCyclically w.toWord) :=
    FreeGroup.reduceCyclically.isCyclicallyReduced FreeGroup.isReduced_toWord
  have hc_word_ne : FreeGroup.reduceCyclically w.toWord ≠ [] := by
    intro hnil; apply hc_ne1; dsimp [c]; rw [hnil]; rfl
  have hc_pow1 : c ^ (a - b) = 1 := by
    have : u * c ^ (a - b) * u⁻¹ = (u * c * u⁻¹) ^ (a - b) := by
      rw [conj_zpow]
    rw [hconj, hpow1] at this
    calc c ^ (a - b) = u⁻¹ * (u * c ^ (a - b) * u⁻¹) * u := by group
      _ = u⁻¹ * 1 * u := by rw [this]
      _ = 1 := by group
  have hm_pos : 0 < (a - b).natAbs := Int.natAbs_pos.mpr hne0
  have hc_nat1 : c ^ (a - b).natAbs = 1 := by
    by_cases hpos : 0 ≤ a - b
    · rw [← zpow_natCast, Int.natAbs_of_nonneg hpos]; exact hc_pow1
    · push Not at hpos
      have : (c ^ (a - b).natAbs)⁻¹ = 1 := by
        rw [← zpow_natCast, ← zpow_neg, show -((a - b).natAbs : ℤ) = a - b by omega]
        exact hc_pow1
      exact inv_eq_one.mp this
  have hflat_red : FreeGroup.IsReduced (List.replicate (a - b).natAbs (FreeGroup.reduceCyclically w.toWord)).flatten :=
    (hc_cr.flatten_replicate (a - b).natAbs).isReduced
  have hpow_mk : c ^ (a - b).natAbs =
      FreeGroup.mk (List.replicate (a - b).natAbs (FreeGroup.reduceCyclically w.toWord)).flatten := by
    induction (a - b).natAbs with
    | zero => simp [FreeGroup.one_eq_mk]
    | succ m ih =>
      rw [pow_succ', ih, List.replicate_succ, List.flatten_cons]; rfl
  have htw : (c ^ (a - b).natAbs).toWord =
      (List.replicate (a - b).natAbs (FreeGroup.reduceCyclically w.toWord)).flatten := by
    rw [hpow_mk, FreeGroup.toWord_mk, FreeGroup.IsReduced.reduce_eq hflat_red]
  rw [hc_nat1, FreeGroup.toWord_one] at htw
  have hlen := congrArg List.length htw
  simp only [List.length_nil, List.length_flatten, List.map_replicate, List.sum_replicate,
    smul_eq_mul] at hlen
  have hpos_len : 0 < (FreeGroup.reduceCyclically w.toWord).length := List.length_pos_of_ne_nil hc_word_ne
  exact absurd hlen.symm (Nat.mul_ne_zero hm_pos.ne' hpos_len.ne')

/-- If `Subgroup.closure {w}` (`w ≠ 1`) acts as a Bernoulli shift on `(SignSpace k, mu hk)`,
then `shiftAct w` is a Bernoulli transformation. -/
lemma isBernoulliTransform_of_subgroup_closure {k : ℕ} (hk : 2 ≤ k) {w : FreeGen k} (hw : w ≠ 1)
    (hB : IsBernoulliAction (H := Subgroup.closure ({w} : Set (FreeGen k)))
      (fun h x => shiftAct h.1 x) (mu hk)) :
    IsBernoulliTransform (shiftAct w) (mu hk) := by
  rcases hB with ⟨B, mB, hSB, β, hPβ, φ, ψ, hφ, hψ, hψφ, hφψ, heq⟩
  let H := Subgroup.closure ({w} : Set (FreeGen k))
  let powH (n : ℤ) : H := ⟨w ^ n, Subgroup.zpow_mem H (Subgroup.subset_closure (Set.mem_singleton w)) n⟩
  have hpow_bij : Function.Bijective powH := by
    constructor
    · intro a b hab
      exact freeGen_zpow_injective hw (congrArg Subtype.val hab)
    · rintro ⟨g, hg⟩
      rw [Subgroup.mem_closure_singleton] at hg
      rcases hg with ⟨n, rfl⟩
      exact ⟨n, rfl⟩
  let e : ℤ ≃ H := Equiv.ofBijective powH hpow_bij
  have he_mul : ∀ n : ℤ, (⟨w, Subgroup.subset_closure (Set.mem_singleton w)⟩ : H)⁻¹ * e n = e (n - 1) := by
    intro n
    apply Subtype.ext
    change w⁻¹ * w ^ n = w ^ (n - 1)
    rw [← zpow_neg_one, ← zpow_add, neg_add_eq_sub]
  let reidx : (H → B) → (ℤ → B) := fun ω n => ω (e n)
  let unreidx : (ℤ → B) → (H → B) := fun ω h => ω (e.symm h)
  have hreidx_meas : Measurable reidx := Measurable.of_eval fun n => measurable_pi_apply (e n)
  have hunreidx_meas : Measurable unreidx := Measurable.of_eval fun h => measurable_pi_apply (e.symm h)
  have hreidx_map : Measure.map reidx (Measure.infinitePi (fun _ : H => β)) =
      Measure.infinitePi (fun _ : ℤ => β) := by
    have hmap := Measure.infinitePi_map_piCongrLeft (μ := fun _ : ℤ => β) e.symm
    have hfun : reidx = (MeasurableEquiv.piCongrLeft (fun _ : ℤ => B) e.symm) := by
      funext ω n; simp [reidx, MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft]
    rw [hfun]; exact hmap
  have hunreidx_map : Measure.map unreidx (Measure.infinitePi (fun _ : ℤ => β)) =
      Measure.infinitePi (fun _ : H => β) := by
    have hmap := Measure.infinitePi_map_piCongrLeft (μ := fun _ : H => β) e
    have hfun : unreidx = (MeasurableEquiv.piCongrLeft (fun _ : H => B) e) := by
      funext ω h; simp [unreidx, MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft]
    rw [hfun]; exact hmap
  refine ⟨B, mB, hSB, β, hPβ, reidx ∘ φ, ψ ∘ unreidx,
    MeasurePreserving.comp ⟨hreidx_meas, hreidx_map⟩ hφ,
    hψ.comp ⟨hunreidx_meas, hunreidx_map⟩, ?_, ?_, ?_⟩
  · filter_upwards [hψφ] with x hx
    simp only [Function.comp_apply]
    have : unreidx (reidx (φ x)) = φ x := by funext h; simp [unreidx, reidx]
    rw [this, hx]
  · have hpull := MeasurePreserving.quasiMeasurePreserving ⟨hunreidx_meas, hunreidx_map⟩ |>.ae hφψ
    filter_upwards [hpull] with ω hω
    simp only [Function.comp_apply, hω]
    funext n; simp [reidx, unreidx]
  · filter_upwards [heq ⟨w, Subgroup.subset_closure (Set.mem_singleton w)⟩] with x hx
    simp only [Function.comp_apply, hx]
    funext n
    dsimp [reidx, bernoulliShift]
    rw [he_mul n]

/-! ### Part 3: Equivariant Tree-Recovery Criterion (`EquivariantTreeData`) -/

/-- Abstract equivariant tree-recovery data for a subgroup `H ≤ F_k` (`k ≥ 2`). -/
structure EquivariantTreeData {k : ℕ} (hk : 2 ≤ k) (H : Subgroup (FreeGen k)) where
  dist : FreeGen k → ℕ
  child : FreeGen k → Fin k
  dist_inv : ∀ h : H, ∀ g : FreeGen k, dist (h.1 * g) = dist g
  child_inv : ∀ h : H, ∀ g : FreeGen k, child (h.1 * g) = child g
  omit_inj : ∀ (g₁ : FreeGen k) (n₁ : ℕ+) (g₂ : FreeGen k) (n₂ : ℕ+),
    (child g₁, g₁ * (gen (child g₁)) ^ (n₁ : ℤ)) = (child g₂, g₂ * (gen (child g₂)) ^ (n₂ : ℤ)) →
    g₁ = g₂ ∧ n₁ = n₂
  desc : ∀ (g : FreeGen k) (n : ℕ+) (j : Fin k), j ≠ child g →
    ∀ (g' : FreeGen k) (m' : ℕ+),
      (j, g * (gen j) ^ (n : ℤ)) = (child g', g' * (gen (child g')) ^ (m' : ℤ)) →
      dist g' < dist g

namespace EquivariantTreeData

variable {k : ℕ} {hk : 2 ≤ k} {H : Subgroup (FreeGen k)} (T : EquivariantTreeData hk H)

def omitCoord (g : FreeGen k) (n : ℕ+) : Coord k :=
  (T.child g, g * (gen (T.child g)) ^ (n : ℤ))

def isOmitted (c : Coord k) : Prop :=
  ∃ g : FreeGen k, ∃ n : ℕ+, T.omitCoord g n = c

abbrev Retained : Type := {c : Coord k // ¬ T.isOmitted c}

noncomputable def rank (c : Coord k) : ℕ :=
  if h : T.isOmitted c then 2 * T.dist (Classical.choose h) + 1 else 0

lemma rank_lt_of_ne {c : Coord k} (h : T.isOmitted c) {j : Fin k} (hj : j ≠ c.1) :
    T.rank (j, Classical.choose h * (gen j) ^ ((Classical.choose (Classical.choose_spec h) : ℕ+) : ℤ)) <
      T.rank c := by
  set g := Classical.choose h
  set n := Classical.choose (Classical.choose_spec h)
  have hgn : T.omitCoord g n = c := Classical.choose_spec (Classical.choose_spec h)
  have hci : c.1 = T.child g := (congrArg Prod.fst hgn).symm
  have hj' : j ≠ T.child g := by rwa [← hci]
  have hrc : T.rank c = 2 * T.dist g + 1 := by unfold rank; rw [dif_pos h]
  rw [hrc]
  unfold rank
  split_ifs with h'
  · set g' := Classical.choose h'
    set m' := Classical.choose (Classical.choose_spec h')
    have hgm' : T.omitCoord g' m' = (j, g * (gen j) ^ (n : ℤ)) :=
      Classical.choose_spec (Classical.choose_spec h')
    have hlt := T.desc g n j hj' g' m' hgm'.symm
    omega
  · omega

/-- Explicit recursive recovery of `SignSpace k` from `(p, r)` relative to `T`. -/
noncomputable def recover (T : EquivariantTreeData hk H) (p : FreeGen k → ℕ+ → Sign) (r : T.Retained → Sign)
    (c : Coord k) : Sign :=
  if h : T.isOmitted c then
    let g := Classical.choose h
    let n := Classical.choose (Classical.choose_spec h)
    p g n + ∑ j : Fin k, if hj : j = c.1 then 0 else
      have _ : T.rank (j, g * (gen j) ^ (n : ℤ)) < T.rank c := T.rank_lt_of_ne h hj
      recover T p r (j, g * (gen j) ^ (n : ℤ))
  else
    r ⟨c, h⟩
termination_by T.rank c

def split (x : SignSpace k) : (FreeGen k → ℕ+ → Sign) × (T.Retained → Sign) :=
  (parityMap x, fun c => x c.1)

lemma recover_retained (p : FreeGen k → ℕ+ → Sign) (r : T.Retained → Sign) (c : T.Retained) :
    T.recover p r c.1 = r c := by
  unfold recover
  rw [dif_neg c.2]

lemma recover_omitted (p : FreeGen k → ℕ+ → Sign) (r : T.Retained → Sign)
    (g : FreeGen k) (n : ℕ+) :
    T.recover p r (T.omitCoord g n) =
      p g n + ∑ j : Fin k, if j = T.child g then 0
        else T.recover p r (j, g * (gen j) ^ (n : ℤ)) := by
  have h : T.isOmitted (T.omitCoord g n) := ⟨g, n, rfl⟩
  conv_lhs => unfold recover
  rw [dif_pos h]
  have hspec := Classical.choose_spec (Classical.choose_spec h)
  rcases T.omit_inj _ _ g n hspec with ⟨hg, hn⟩
  dsimp only
  generalize Classical.choose (Classical.choose_spec h) = n' at hn
  generalize Classical.choose h = g' at hg
  subst hg; subst hn
  congr 1

lemma parityMap_recover (p : FreeGen k → ℕ+ → Sign) (r : T.Retained → Sign) :
    parityMap (T.recover p r) = p := by
  funext g n
  unfold parityMap parity
  set i0 := T.child g
  have hsplit : (∑ i : Fin k, T.recover p r (i, g * (gen i) ^ (n : ℤ))) =
      T.recover p r (i0, g * (gen i0) ^ (n : ℤ)) +
      ∑ i : Fin k, if i = i0 then 0 else T.recover p r (i, g * (gen i) ^ (n : ℤ)) := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i0), sum_erase_eq_sum_ite]
  rw [hsplit]
  have homit := T.recover_omitted p r g n
  change T.recover p r (i0, g * (gen i0) ^ (n : ℤ)) =
    p g n + ∑ j : Fin k, if j = i0 then 0 else T.recover p r (j, g * (gen j) ^ (n : ℤ)) at homit
  rw [homit, add_assoc, sign_add_self, add_zero]

lemma split_recover (p : FreeGen k → ℕ+ → Sign) (r : T.Retained → Sign) :
    T.split (T.recover p r) = (p, r) := by
  apply Prod.ext
  · exact T.parityMap_recover p r
  · funext c; exact T.recover_retained p r c

lemma recover_split (x : SignSpace k) :
    T.recover (T.split x).1 (T.split x).2 = x := by
  funext c
  induction hr : T.rank c using Nat.strong_induction_on generalizing c with
  | _ m ih =>
    unfold recover
    split_ifs with h
    · set g := Classical.choose h
      set n := Classical.choose (Classical.choose_spec h)
      have hgn : T.omitCoord g n = c := Classical.choose_spec (Classical.choose_spec h)
      have hci : c.1 = T.child g := (congrArg Prod.fst hgn).symm
      have hcg : c.2 = g * (gen c.1) ^ (n : ℤ) := by
        calc c.2 = (T.omitCoord g n).2 := (congrArg Prod.snd hgn).symm
          _ = g * (gen (T.child g)) ^ (n : ℤ) := rfl
          _ = g * (gen c.1) ^ (n : ℤ) := by rw [hci]
      have hsum : (∑ j : Fin k, if hj : j = c.1 then (0 : Sign) else
          T.recover (T.split x).1 (T.split x).2 (j, g * (gen j) ^ (n : ℤ))) =
          ∑ j : Fin k, if j = c.1 then (0 : Sign) else x (j, g * (gen j) ^ (n : ℤ)) := by
        refine Finset.sum_congr rfl fun j _ => ?_
        by_cases hj : j = c.1
        · simp [hj]
        · simp only [hj, ↓reduceDIte, ↓reduceIte]
          have hlt : T.rank (j, g * (gen j) ^ (n : ℤ)) < m := by
            rw [← hr]; exact T.rank_lt_of_ne h hj
          exact ih _ hlt _ rfl
      dsimp only
      rw [hsum]
      change parity g (n : ℤ) x + (∑ j : Fin k, if j = c.1 then 0 else x (j, g * (gen j) ^ (n : ℤ))) = x c
      unfold parity
      have hpar : (∑ i : Fin k, x (i, g * (gen i) ^ (n : ℤ))) =
          x (c.1, g * (gen c.1) ^ (n : ℤ)) +
          ∑ j : Fin k, if j = c.1 then 0 else x (j, g * (gen j) ^ (n : ℤ)) := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ c.1), sum_erase_eq_sum_ite]
      rw [hpar, add_assoc, sign_add_self, add_zero, ← hcg]
    · rfl

lemma measurable_recover_coord (c : Coord k) :
    Measurable (fun pr : (FreeGen k → ℕ+ → Sign) × (T.Retained → Sign) => T.recover pr.1 pr.2 c) := by
  induction hr : T.rank c using Nat.strong_induction_on generalizing c with
  | _ m ih =>
    unfold recover
    split_ifs with h
    · refine measurable_sign_add
        ((measurable_pi_apply _).comp ((measurable_pi_apply _).comp measurable_fst))
        (measurable_sign_finset_sum Finset.univ _ fun j _ => ?_)
      by_cases hj : j = c.1
      · simp only [hj, ↓reduceDIte]; exact measurable_const
      · simp only [hj, ↓reduceDIte]
        have hlt : T.rank (j, Classical.choose h * (gen j) ^ ((Classical.choose (Classical.choose_spec h) : ℕ+) : ℤ)) < m := by
          rw [← hr]; exact T.rank_lt_of_ne h hj
        exact ih _ hlt _ rfl
    · exact (measurable_pi_apply _).comp measurable_snd

lemma measurable_recover :
    Measurable (fun pr : (FreeGen k → ℕ+ → Sign) × (T.Retained → Sign) => T.recover pr.1 pr.2) :=
  Measurable.of_eval fun c => T.measurable_recover_coord c

lemma measurable_split : Measurable T.split :=
  Measurable.prodMk
    (Measurable.of_eval fun g => Measurable.of_eval fun n => measurable_parity g (n : ℤ))
    (Measurable.of_eval fun c => measurable_pi_apply c.1)

/-- Finite linear coordinate expansion of `T.recover`. -/
lemma recover_finite_linear (c : Coord k) :
    ∃ (Dp : Finset (FreeGen k × ℕ+)) (Dr : Finset T.Retained),
      ∀ (p : FreeGen k → ℕ+ → Sign) (r : T.Retained → Sign),
        T.recover p r c = (∑ q ∈ Dp, p q.1 q.2) + (∑ u ∈ Dr, r u) := by
  induction hr : T.rank c using Nat.strong_induction_on generalizing c with
  | _ m ih =>
    by_cases h : T.isOmitted c
    · set g := Classical.choose h
      set n := Classical.choose (Classical.choose_spec h)
      have hgn : T.omitCoord g n = c := Classical.choose_spec (Classical.choose_spec h)
      have hci : c.1 = T.child g := (congrArg Prod.fst hgn).symm
      have hsub : ∀ j : Fin k, ∃ (Dp : Finset (FreeGen k × ℕ+)) (Dr : Finset T.Retained),
          ∀ (p : FreeGen k → ℕ+ → Sign) (r : T.Retained → Sign),
            (if j = c.1 then (0 : Sign) else T.recover p r (j, g * (gen j) ^ (n : ℤ))) =
              (∑ q ∈ Dp, p q.1 q.2) + (∑ u ∈ Dr, r u) := by
        intro j
        by_cases hj : j = c.1
        · exact ⟨∅, ∅, fun _ _ => by simp [hj]⟩
        · have hlt : T.rank (j, g * (gen j) ^ (n : ℤ)) < m := by
            rw [← hr]; exact T.rank_lt_of_ne h hj
          rcases ih _ hlt _ rfl with ⟨Dp, Dr, hDr⟩
          exact ⟨Dp, Dr, fun p r => by simp only [hj, ↓reduceIte]; exact hDr p r⟩
      choose Dpj Drj hDj using hsub
      let DpAll : Finset (FreeGen k × ℕ+) := symmDiff {(g, n)} (finsetSymmDiff Finset.univ Dpj)
      let DrAll : Finset T.Retained := finsetSymmDiff Finset.univ Drj
      refine ⟨DpAll, DrAll, fun p r => ?_⟩
      have hstep : T.recover p r c = p g n +
          ∑ j : Fin k, if j = c.1 then (0 : Sign) else T.recover p r (j, g * (gen j) ^ (n : ℤ)) := by
        rw [hci, ← hgn, T.recover_omitted]
      rw [hstep]
      have hsumj : (∑ j : Fin k, if j = c.1 then (0 : Sign) else T.recover p r (j, g * (gen j) ^ (n : ℤ))) =
          (∑ q ∈ finsetSymmDiff Finset.univ Dpj, p q.1 q.2) + (∑ u ∈ DrAll, r u) := by
        calc _ = ∑ j : Fin k, ((∑ q ∈ Dpj j, p q.1 q.2) + (∑ u ∈ Drj j, r u)) :=
              Finset.sum_congr rfl fun j _ => hDj j p r
          _ = (∑ j : Fin k, ∑ q ∈ Dpj j, p q.1 q.2) + (∑ j : Fin k, ∑ u ∈ Drj j, r u) :=
              Finset.sum_add_distrib
          _ = _ := by rw [sum_sign_finsetSymmDiff, sum_sign_finsetSymmDiff]
      rw [hsumj, ← add_assoc]
      congr 1
      set S := finsetSymmDiff Finset.univ Dpj
      by_cases hmem : (g, n) ∈ S
      · have hsd : symmDiff {(g, n)} S = S.erase (g, n) := by
          ext q; simp only [Finset.mem_symmDiff, Finset.mem_singleton, Finset.mem_erase]
          exact ⟨fun hq => by rcases hq with ⟨rfl, hn⟩ | ⟨h1, h2⟩; exact absurd hmem hn; exact ⟨h2, h1⟩,
            fun ⟨h1, h2⟩ => Or.inr ⟨h2, h1⟩⟩
        rw [show DpAll = S.erase (g, n) from hsd, ← Finset.add_sum_erase S (fun q => p q.1 q.2) hmem,
          ← add_assoc, sign_add_self, zero_add]
      · have hsd : symmDiff {(g, n)} S = insert (g, n) S := by
          ext q; simp only [Finset.mem_symmDiff, Finset.mem_singleton, Finset.mem_insert]
          exact ⟨fun hq => by rcases hq with ⟨rfl, _⟩ | ⟨h1, _⟩; left; rfl; right; exact h1,
            fun hq => by rcases hq with rfl | h1; left; exact ⟨rfl, hmem⟩; right; exact ⟨h1, fun he => hmem (he ▸ h1)⟩⟩
        rw [show DpAll = insert (g, n) S from hsd, Finset.sum_insert hmem]
    · let u0 : T.Retained := ⟨c, h⟩
      refine ⟨∅, {u0}, fun p r => ?_⟩
      simp only [Finset.sum_empty, zero_add]
      rw [Finset.sum_singleton]
      exact T.recover_retained p r u0

/-- Pushforward of `(parityLaw k).prod (fairProd T.Retained)` along `T.recover` equals `mu hk`! -/
theorem map_recover_eq_mu :
    Measure.map (fun pr : (FreeGen k → ℕ+ → Sign) × (T.Retained → Sign) => T.recover pr.1 pr.2)
      ((parityLaw k).prod (fairProd T.Retained)) = mu hk := by
  have : IsProbabilityMeasure (Measure.map
      (fun pr : (FreeGen k → ℕ+ → Sign) × (T.Retained → Sign) => T.recover pr.1 pr.2)
      ((parityLaw k).prod (fairProd T.Retained))) := by
    constructor
    rw [Measure.map_apply T.measurable_recover MeasurableSet.univ, Set.preimage_univ, measure_univ]
  apply measure_eq_of_signChar_eq
  intro A
  change ∫ x, signChar A x ∂Measure.map
    (fun pr : (FreeGen k → ℕ+ → Sign) × (T.Retained → Sign) => T.recover pr.1 pr.2) _ = ∫ x, signChar A x ∂mu hk
  have hmeas_char : Measurable (signChar A) :=
    Finset.measurable_prod A fun c _ => (measurable_of_countable signVal).comp (measurable_pi_apply c)
  rw [integral_map T.measurable_recover.aemeasurable hmeas_char.aestronglyMeasurable]
  choose Dpc Drc hc using fun c => T.recover_finite_linear c
  let Dp := finsetSymmDiff A Dpc
  let Dr := finsetSymmDiff A Drc
  have hlin : ∀ (p : FreeGen k → ℕ+ → Sign) (r : T.Retained → Sign),
      signChar A (T.recover p r) = (∏ q ∈ Dp, signVal (p q.1 q.2)) * (∏ u ∈ Dr, signVal (r u)) := by
    intro p r
    unfold signChar
    rw [← signVal_sum, ← signVal_sum, ← signVal_sum, ← signVal_add]
    congr 1
    calc ∑ c ∈ A, T.recover p r c
        = ∑ c ∈ A, ((∑ q ∈ Dpc c, p q.1 q.2) + (∑ u ∈ Drc c, r u)) := Finset.sum_congr rfl fun c _ => hc c p r
      _ = (∑ c ∈ A, ∑ q ∈ Dpc c, p q.1 q.2) + (∑ c ∈ A, ∑ u ∈ Drc c, r u) := Finset.sum_add_distrib
      _ = _ := by rw [sum_sign_finsetSymmDiff, sum_sign_finsetSymmDiff]
  simp_rw [hlin]
  rw [MeasureTheory.integral_prod_mul
      (f := fun p : FreeGen k → ℕ+ → Sign => ∏ q ∈ Dp, signVal (p q.1 q.2))
      (g := fun r : T.Retained → Sign => ∏ u ∈ Dr, signVal (r u)),
    integral_fairProd_prod_signVal]
  by_cases hDr : Dr = ∅
  · rw [if_pos hDr, mul_one]
    have hAeq : A = parityBoundary (Dp.image (fun q => (q.1, (q.2 : ℤ)))) := by
      set Dp' := Dp.image (fun q : FreeGen k × ℕ+ => (q.1, (q.2 : ℤ)))
      have hchar_eq : ∀ x : SignSpace k, signChar A x = signChar (parityBoundary Dp') x := by
        intro x
        rw [← prod_signVal_parity_eq_signChar]
        have h1 := hlin (T.split x).1 (T.split x).2
        rw [T.recover_split x, hDr, Finset.prod_empty, mul_one] at h1
        rw [h1]
        symm
        rw [Finset.prod_image]
        · rfl
        · rintro ⟨g₁, n₁⟩ _ ⟨g₂, n₂⟩ _ hq
          simp only [Prod.mk.injEq] at hq
          exact Prod.ext hq.1 (PNat.eq (Int.ofNat.inj hq.2))
      ext c
      by_contra hiff
      let xc : SignSpace k := fun c' => if c' = c then 1 else 0
      have hval : ∀ S : Finset (Coord k), signChar S xc = if c ∈ S then -1 else 1 := by
        intro S
        unfold signChar
        by_cases hc : c ∈ S
        · rw [if_pos hc, Finset.prod_eq_single c (fun d _ hdc => by simp [xc, hdc, signVal_zero])
              (fun hno => absurd hc hno)]
          simp [xc, signVal_one]
        · rw [if_neg hc]
          refine Finset.prod_eq_one fun d hd => ?_
          dsimp [xc]; have hdc : d ≠ c := fun h => hc (h ▸ hd); rw [if_neg hdc, signVal_zero]
      have hceq := hchar_eq xc
      rw [hval, hval] at hceq
      by_cases h1 : c ∈ A <;> by_cases h2 : c ∈ parityBoundary Dp'
      · exact hiff ⟨fun _ => h2, fun _ => h1⟩
      · rw [if_pos h1, if_neg h2] at hceq; norm_num at hceq
      · rw [if_neg h1, if_pos h2] at hceq; norm_num at hceq
      · exact hiff ⟨fun h => absurd h h1, fun h => absurd h h2⟩
    rw [hAeq, eq1_integral_signChar_boundary hk Dp]
  · rw [if_neg hDr, mul_zero]
    have hnot : ¬ ∃ D : Finset (FreeGen k × ℕ+),
        A = parityBoundary (D.image (fun q => (q.1, (q.2 : ℤ)))) := by
      rintro ⟨D, hAD⟩
      rcases Finset.ne_empty_iff_nonempty.mp hDr with ⟨u0, hu0⟩
      let r0 : T.Retained → Sign := fun u => if u = u0 then 1 else 0
      have h1 := hlin (fun _ _ => 0) r0
      have hlhs : signChar A (T.recover (fun _ _ => 0) r0) = 1 := by
        rw [hAD, ← prod_signVal_parity_eq_signChar, Finset.prod_image]
        · refine Finset.prod_eq_one fun q _ => ?_
          have hp := congrFun (congrFun (T.parityMap_recover (fun _ _ => 0) r0) q.1) q.2
          change parity q.1 (q.2 : ℤ) (T.recover (fun _ _ => 0) r0) = 0 at hp
          rw [hp, signVal_zero]
        · rintro ⟨g₁, n₁⟩ _ ⟨g₂, n₂⟩ _ hq
          simp only [Prod.mk.injEq] at hq
          exact Prod.ext hq.1 (PNat.eq (Int.ofNat.inj hq.2))
      have hrhs : (∏ q ∈ Dp, signVal (0 : Sign)) * (∏ u ∈ Dr, signVal (r0 u)) = -1 := by
        have h1' : (∏ q ∈ Dp, signVal (0 : Sign)) = 1 := by simp [signVal_zero]
        have h2' : (∏ u ∈ Dr, signVal (r0 u)) = -1 := by
          rw [Finset.prod_eq_single u0 (fun u _ hu => by simp [r0, hu, signVal_zero])
              (fun hno => absurd hu0 hno)]
          simp [r0, signVal_one]
        rw [h1', h2', one_mul]
      rw [hlhs, hrhs] at h1; norm_num at h1
    rw [eq1_integral_signChar_other hk A hnot]

/-- `H` preserves `T.Retained` under left translation `(i, g) ↦ (i, h * g)`. -/
lemma retained_mul_left (h : H) {c : Coord k} (hc : ¬ T.isOmitted c) :
    ¬ T.isOmitted (c.1, h.1 * c.2) := by
  rintro ⟨g, n, hgn⟩
  apply hc
  refine ⟨h.1⁻¹ * g, n, ?_⟩
  unfold omitCoord at hgn ⊢
  have hch : T.child (h.1⁻¹ * g) = T.child g := T.child_inv h⁻¹ g
  have h1 : T.child g = c.1 := congrArg Prod.fst hgn
  have h2 : g * (gen (T.child g)) ^ (n : ℤ) = h.1 * c.2 := congrArg Prod.snd hgn
  exact Prod.ext (by rw [hch, h1]) (by
    rw [hch]
    calc h.1⁻¹ * g * (gen (T.child g)) ^ (n : ℤ) = h.1⁻¹ * (g * (gen (T.child g)) ^ (n : ℤ)) := mul_assoc _ _ _
      _ = h.1⁻¹ * (h.1 * c.2) := by rw [h2]
      _ = c.2 := inv_mul_cancel_left _ _)

/-- **Main Equivariant Tree Bernoulli Theorem**: `EquivariantTreeData hk H` yields
`IsBernoulliAction (fun h : H => fun x => shiftAct h.1 x) (mu hk)` with an explicit everywhere-bijective
and everywhere-equivariant isomorphism! -/
theorem isBernoulliAction_of_treeData (T : EquivariantTreeData hk H) :
    IsBernoulliAction (H := H) (fun h x => shiftAct h.1 x) (mu hk) := by
  -- 1. Orbit decompositions for `FreeGen k` and `T.Retained` under left multiplication by `H`.
  let rC : Setoid (FreeGen k) :=
    { r := fun a b => ∃ h : H, h.1 * a = b
      iseqv := ⟨fun a => ⟨1, one_mul a⟩,
        fun ⟨h, hh⟩ => ⟨h⁻¹, by rw [← hh]; simp⟩,
        fun ⟨h₁, hh₁⟩ ⟨h₂, hh₂⟩ => ⟨h₂ * h₁, by change (h₂.1 * h₁.1) * _ = _; rw [mul_assoc, hh₁, hh₂]⟩⟩ }
  let OrbC := Quotient rC
  have hCountC : Countable OrbC := Quotient.mk_surjective.countable
  let eC : H × OrbC ≃ FreeGen k :=
    { toFun := fun ⟨h, q⟩ => h.1 * Quotient.out q
      invFun := fun g =>
        have hex : ∃ h : H, h.1 * Quotient.out (Quotient.mk rC g) = g :=
          Quotient.exact (Quotient.out_eq (Quotient.mk rC g))
        (Classical.choose hex, Quotient.mk rC g)
      left_inv := fun ⟨h, q⟩ => by
        have hq : Quotient.mk rC (h.1 * Quotient.out q) = q := by
          rw [← Quotient.out_eq q]
          exact Quotient.sound ⟨h⁻¹, by change h.1⁻¹ * (h.1 * _) = _; simp⟩
        apply Prod.ext
        · set h' : H := Classical.choose (Quotient.exact (Quotient.out_eq (Quotient.mk rC (h.1 * Quotient.out q))))
          have hspec : h'.1 * Quotient.out (Quotient.mk rC (h.1 * Quotient.out q)) = h.1 * Quotient.out q :=
            Classical.choose_spec (Quotient.exact (Quotient.out_eq (Quotient.mk rC (h.1 * Quotient.out q))))
          have hout : Quotient.out (Quotient.mk rC (h.1 * Quotient.out q)) = Quotient.out q := congrArg Quotient.out hq
          rw [hout] at hspec
          exact Subtype.ext (mul_right_cancel hspec)
        · exact hq
      right_inv := fun g => Classical.choose_spec (Quotient.exact (Quotient.out_eq (Quotient.mk rC g))) }
  have heC_eq : ∀ (h : H) (p : H × OrbC), h.1 * eC p = eC (h * p.1, p.2) := fun h ⟨h', q⟩ => by
    change h.1 * (h'.1 * Quotient.out q) = (h.1 * h'.1) * Quotient.out q
    rw [mul_assoc]
  let actR (h : H) (u : T.Retained) : T.Retained := ⟨(u.1.1, h.1 * u.1.2), T.retained_mul_left h u.2⟩
  let rR : Setoid T.Retained :=
    { r := fun a b => ∃ h : H, actR h a = b
      iseqv := ⟨fun a => ⟨1, Subtype.ext (Prod.ext rfl (one_mul _))⟩,
        fun ⟨h, hh⟩ => ⟨h⁻¹, Subtype.ext (Prod.ext (by rw [← hh]) (by rw [← hh]; exact inv_mul_cancel_left h.1 _))⟩,
        fun ⟨h₁, hh₁⟩ ⟨h₂, hh₂⟩ => ⟨h₂ * h₁, Subtype.ext (Prod.ext (by rw [← hh₂, ← hh₁]) (by
          rw [← hh₂, ← hh₁]; exact mul_assoc h₂.1 h₁.1 _))⟩⟩ }
  let OrbR := Quotient rR
  have hCountR : Countable OrbR := Quotient.mk_surjective.countable
  let eR : H × OrbR ≃ T.Retained :=
    { toFun := fun ⟨h, q⟩ => actR h (Quotient.out q)
      invFun := fun u =>
        have hex : ∃ h : H, actR h (Quotient.out (Quotient.mk rR u)) = u :=
          Quotient.exact (Quotient.out_eq (Quotient.mk rR u))
        (Classical.choose hex, Quotient.mk rR u)
      left_inv := fun ⟨h, q⟩ => by
        have hq : Quotient.mk rR (actR h (Quotient.out q)) = q := by
          conv_rhs => rw [← Quotient.out_eq q]
          exact Quotient.sound ⟨h⁻¹, Subtype.ext (Prod.ext rfl (inv_mul_cancel_left h.1 _))⟩
        apply Prod.ext
        · set h' : H := Classical.choose (Quotient.exact (Quotient.out_eq (Quotient.mk rR (actR h (Quotient.out q)))))
          have hspec : actR h' (Quotient.out (Quotient.mk rR (actR h (Quotient.out q)))) = actR h (Quotient.out q) :=
            Classical.choose_spec (Quotient.exact (Quotient.out_eq (Quotient.mk rR (actR h (Quotient.out q)))))
          have hout : Quotient.out (Quotient.mk rR (actR h (Quotient.out q))) = Quotient.out q := congrArg Quotient.out hq
          rw [hout] at hspec
          have h2 : h'.1 * (Quotient.out q).1.2 = h.1 * (Quotient.out q).1.2 :=
            congrArg (fun x : T.Retained => x.1.2) hspec
          exact Subtype.ext (mul_right_cancel h2)
        · exact hq
      right_inv := fun u => Classical.choose_spec (Quotient.exact (Quotient.out_eq (Quotient.mk rR u))) }
  have heR_eq : ∀ (h : H) (p : H × OrbR), actR h (eR p) = eR (h * p.1, p.2) := fun h ⟨h', q⟩ =>
    Subtype.ext (Prod.ext rfl (mul_assoc h.1 h'.1 _).symm)
  -- 2. Base space `B := (OrbC → ℕ+ → Sign) × (OrbR → Sign)` with product measure `β`.
  let B : Type := (OrbC → ℕ+ → Sign) × (OrbR → Sign)
  have hSB_C : StandardBorelSpace (OrbC → ℕ+ → Sign) := standardBorel_pi_seq OrbC
  have hSB_R : StandardBorelSpace (OrbR → Sign) := standardBorel_pi_sign OrbR
  have hSB_B : StandardBorelSpace B := inferInstance
  let βC : Measure (OrbC → ℕ+ → Sign) := Measure.infinitePi (fun _ : OrbC => singleCenterLaw)
  let βR : Measure (OrbR → Sign) := fairProd OrbR
  let β : Measure B := βC.prod βR
  have hPβ : IsProbabilityMeasure β := inferInstance
  -- 3. Explicit bijection `φ : SignSpace k → H → B` and `ψ : (H → B) → SignSpace k`.
  let pack : (FreeGen k → ℕ+ → Sign) × (T.Retained → Sign) → (H → B) :=
    fun pr h => (fun qC => pr.1 (eC (h, qC)), fun qR => pr.2 (eR (h, qR)))
  let unpack : (H → B) → (FreeGen k → ℕ+ → Sign) × (T.Retained → Sign) :=
    fun ω => (fun g => (ω (eC.symm g).1).1 (eC.symm g).2,
              fun u => (ω (eR.symm u).1).2 (eR.symm u).2)
  let φ : SignSpace k → (H → B) := pack ∘ T.split
  let ψ : (H → B) → SignSpace k := (fun pr => T.recover pr.1 pr.2) ∘ unpack
  have hpack_meas : Measurable pack :=
    Measurable.of_eval fun h =>
      Measurable.prodMk
        (Measurable.of_eval fun qC => (measurable_pi_apply (eC (h, qC))).comp measurable_fst)
        (Measurable.of_eval fun qR => (measurable_pi_apply (eR (h, qR))).comp measurable_snd)
  have hunpack_meas : Measurable unpack :=
    Measurable.prodMk
      (Measurable.of_eval fun g => (measurable_pi_apply (eC.symm g).2).comp
        (measurable_fst.comp (measurable_pi_apply (eC.symm g).1)))
      (Measurable.of_eval fun u => (measurable_pi_apply (eR.symm u).2).comp
        (measurable_snd.comp (measurable_pi_apply (eR.symm u).1)))
  have hpack_unpack : ∀ ω : H → B, pack (unpack ω) = ω := by
    intro ω; funext h
    apply Prod.ext <;> (funext q; simp [pack, unpack])
  have hunpack_pack : ∀ pr, unpack (pack pr) = pr := by
    intro ⟨p, r⟩
    apply Prod.ext
    · funext g; simp [pack, unpack]
    · funext u; simp [pack, unpack]
  -- 4. `pack` pushes `(parityLaw k).prod (fairProd T.Retained)` to `Measure.infinitePi (fun _ : H => β)`!
  have hpack_map : Measure.map pack ((parityLaw k).prod (fairProd T.Retained)) =
      Measure.infinitePi (fun _ : H => β) := by
    let packC : (FreeGen k → ℕ+ → Sign) → (H → OrbC → ℕ+ → Sign) := fun p h qC => p (eC (h, qC))
    let packR : (T.Retained → Sign) → (H → OrbR → Sign) := fun r h qR => r (eR (h, qR))
    have hmpC : Measure.map packC (parityLaw k) = Measure.infinitePi (fun _ : H => βC) := by
      have h1 : packC = (fun (f : H × OrbC → ℕ+ → Sign) h qC => f (h, qC)) ∘
          (fun p (p' : H × OrbC) => p (eC p')) := rfl
      have hm1 : Measurable (fun (f : H × OrbC → ℕ+ → Sign) h qC => f (h, qC)) :=
        Measurable.of_eval fun h => Measurable.of_eval fun qC => measurable_pi_apply (h, qC)
      have hm2 : Measurable (fun (p : FreeGen k → ℕ+ → Sign) (p' : H × OrbC) => p (eC p')) :=
        Measurable.of_eval fun p' => measurable_pi_apply (eC p')
      rw [h1, ← Measure.map_map hm1 hm2]
      have hreidx : Measure.map (fun (p : FreeGen k → ℕ+ → Sign) (p' : H × OrbC) => p (eC p')) (parityLaw k) =
          Measure.infinitePi (fun _ : H × OrbC => singleCenterLaw) := by
        unfold parityLaw
        have hmap := Measure.infinitePi_map_piCongrLeft (μ := fun _ : H × OrbC => singleCenterLaw) eC.symm
        have hfun : (fun (p : FreeGen k → ℕ+ → Sign) (p' : H × OrbC) => p (eC p')) =
            (MeasurableEquiv.piCongrLeft (fun _ : H × OrbC => ℕ+ → Sign) eC.symm) := by
          funext p p'; simp [MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft]
        rw [hfun]; exact hmap
      rw [hreidx]
      exact infinitePi_map_curry singleCenterLaw
    have hmpR : Measure.map packR (fairProd T.Retained) = Measure.infinitePi (fun _ : H => βR) := by
      have h1 : packR = (fun (f : H × OrbR → Sign) h qR => f (h, qR)) ∘
          (fun r (p' : H × OrbR) => r (eR p')) := rfl
      have hm1 : Measurable (fun (f : H × OrbR → Sign) h qR => f (h, qR)) :=
        Measurable.of_eval fun h => Measurable.of_eval fun qR => measurable_pi_apply (h, qR)
      have hm2 : Measurable (fun (r : T.Retained → Sign) (p' : H × OrbR) => r (eR p')) :=
        Measurable.of_eval fun p' => measurable_pi_apply (eR p')
      rw [h1, ← Measure.map_map hm1 hm2]
      have hreidx : Measure.map (fun (r : T.Retained → Sign) (p' : H × OrbR) => r (eR p')) (fairProd T.Retained) =
          Measure.infinitePi (fun _ : H × OrbR => fairCoin) := by
        unfold fairProd
        have hmap := Measure.infinitePi_map_piCongrLeft (μ := fun _ : H × OrbR => fairCoin) eR.symm
        have hfun : (fun (r : T.Retained → Sign) (p' : H × OrbR) => r (eR p')) =
            (MeasurableEquiv.piCongrLeft (fun _ : H × OrbR => Sign) eR.symm) := by
          funext r p'; simp [MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft]
        rw [hfun]; exact hmap
      rw [hreidx]
      exact infinitePi_map_curry fairCoin
    have hmC : Measurable packC := Measurable.of_eval fun h => Measurable.of_eval fun qC => measurable_pi_apply _
    have hmR : Measurable packR := Measurable.of_eval fun h => Measurable.of_eval fun qR => measurable_pi_apply _
    have hzip : pack = (fun (fg : (H → OrbC → ℕ+ → Sign) × (H → OrbR → Sign)) h => (fg.1 h, fg.2 h)) ∘
        Prod.map packC packR := rfl
    have hmzip : Measurable (fun (fg : (H → OrbC → ℕ+ → Sign) × (H → OrbR → Sign)) (h : H) => (fg.1 h, fg.2 h)) :=
      Measurable.of_eval fun h => ((measurable_pi_apply h).comp measurable_fst).prodMk
        ((measurable_pi_apply h).comp measurable_snd)
    rw [hzip, ← Measure.map_map hmzip (hmC.prodMap hmR), ← Measure.map_prod_map _ _ hmC hmR, hmpC, hmpR]
    exact infinitePi_prod_map_zip βC βR
  -- 5. Assemble `MeasurePreserving φ`, `MeasurePreserving ψ`, inverses, and `H`-equivariance!
  have hφ_mp : MeasurePreserving φ (mu hk) (Measure.infinitePi fun _ : H => β) := by
    refine ⟨hpack_meas.comp T.measurable_split, ?_⟩
    rw [← T.map_recover_eq_mu, Measure.map_map (hpack_meas.comp T.measurable_split) T.measurable_recover]
    have hcomp : φ ∘ (fun pr => T.recover pr.1 pr.2) = pack := by
      funext ⟨p, r⟩; simp [φ, T.split_recover]
    rw [hcomp, hpack_map]
  have hψ_mp : MeasurePreserving ψ (Measure.infinitePi fun _ : H => β) (mu hk) := by
    refine ⟨T.measurable_recover.comp hunpack_meas, ?_⟩
    rw [← hpack_map, Measure.map_map (T.measurable_recover.comp hunpack_meas) hpack_meas]
    have hcomp : ψ ∘ pack = fun pr => T.recover pr.1 pr.2 := by
      funext pr; simp [ψ, hunpack_pack]
    rw [hcomp, T.map_recover_eq_mu]
  refine ⟨B, inferInstance, hSB_B, β, hPβ, φ, ψ, hφ_mp, hψ_mp, ?_, ?_, ?_⟩
  · filter_upwards with x
    simp [φ, ψ, hunpack_pack, T.recover_split]
  · filter_upwards with ω
    simp [φ, ψ, T.split_recover, hpack_unpack]
  · intro h
    filter_upwards with x
    funext h'
    dsimp only [φ, pack, EquivariantTreeData.split, bernoulliShift, Function.comp_apply]
    apply Prod.ext
    · funext qC
      change parityMap (shiftAct h.1 x) (eC (h', qC)) = parityMap x (eC (h⁻¹ * h', qC))
      funext n
      unfold parityMap parity shiftAct
      refine Finset.sum_congr rfl fun i _ => ?_
      congr 2
      have hmul := heC_eq h⁻¹ (h', qC)
      change h.1⁻¹ * eC (h', qC) = eC (h⁻¹ * h', qC) at hmul
      rw [← mul_assoc, hmul]
    · funext qR
      change shiftAct h.1 x (eR (h', qR)).1 = x (eR (h⁻¹ * h', qR)).1
      unfold shiftAct
      have hmul := heR_eq h⁻¹ (h', qR)
      have h1 : (eR (h', qR)).1.1 = (eR (h⁻¹ * h', qR)).1.1 := by
        simpa [actR] using congrArg (fun u : T.Retained => u.1.1) hmul
      have h2 : h.1⁻¹ * (eR (h', qR)).1.2 = (eR (h⁻¹ * h', qR)).1.2 := by
        simpa [actR] using congrArg (fun u : T.Retained => u.1.2) hmul
      exact congrArg x (Prod.ext h1 h2)

end EquivariantTreeData

/-! ### Part 4: Proper Coordinate Subgroups (`Proposition 6`, Part 1) & Cyclic Powers -/

/-- For a nonempty proper subset `J ⊂ Fin k`, strip all leading letters with color in `J`
from a reduced word. -/
def dropLeadingColors {k : ℕ} (J : Finset (Fin k)) (l : List (Fin k × Bool)) : List (Fin k × Bool) :=
  l.dropWhile (fun p => decide (p.1 ∈ J))

/-- Concrete `EquivariantTreeData` for the proper coordinate subgroup `H_J = ⟨s_i : i ∈ J⟩`. -/
noncomputable def properSubgroupTreeData {k : ℕ} (hk : 2 ≤ k)
    (J : Finset (Fin k)) (hJ_ne : J ≠ Finset.univ) :
    EquivariantTreeData hk (Subgroup.closure (gen '' (J : Set (Fin k)))) := by
  have hex_out : ∃ i : Fin k, i ∉ J := by
    by_contra hall; push Not at hall
    exact hJ_ne (Finset.eq_univ_iff_forall.mpr hall)
  let iOut : Fin k := Classical.choose hex_out
  have hiOut : iOut ∉ J := Classical.choose_spec hex_out
  have hex_alt : ∃ j : Fin k, j ≠ iOut := by
    by_cases h0 : (⟨0, by omega⟩ : Fin k) = iOut
    · exact ⟨⟨1, by omega⟩, fun h => by have := congrArg Fin.val (h.trans h0.symm); dsimp at this; omega⟩
    · exact ⟨⟨0, by omega⟩, h0⟩
  let iAlt : Fin k := Classical.choose hex_alt
  have hiAlt : iAlt ≠ iOut := Classical.choose_spec hex_alt
  let HJ := Subgroup.closure (gen '' (J : Set (Fin k)))
  -- Every element `h ∈ HJ` has a reduced word using ONLY colors in `J`!
  have hHJ_colors : ∀ h ∈ HJ, ∀ p ∈ h.toWord, p.1 ∈ J := by
    intro h hh
    refine Subgroup.closure_induction
      (p := fun g _ => ∀ p ∈ g.toWord, p.1 ∈ J) ?_ ?_ ?_ ?_ hh
    · rintro _ ⟨i, hi, rfl⟩ p hp
      rw [gen, FreeGroup.toWord_of] at hp
      rcases List.mem_singleton.mp hp with rfl
      exact hi
    · intro p hp; simp [FreeGroup.toWord_one] at hp
    · intro a b _ _ ha hb p hp
      have heq : a * b = FreeGroup.mk (a.toWord ++ b.toWord) := by
        conv_lhs => rw [← FreeGroup.mk_toWord (x := a), ← FreeGroup.mk_toWord (x := b)]
        rfl
      rw [heq, FreeGroup.toWord_mk] at hp
      have hsub : ∀ {L₁ L₂ : List (Fin k × Bool)}, FreeGroup.Red L₁ L₂ → ∀ q ∈ L₂, q ∈ L₁ := by
        intro L₁ L₂ hr
        induction hr with
        | refl => intro q hq; exact hq
        | tail _ hs ih =>
          rcases hs with ⟨A, B, x, b⟩
          intro q hq
          exact ih q (by simp at hq ⊢; tauto)
      have hmem := hsub FreeGroup.reduce.red p hp
      rcases List.mem_append.mp hmem with hpa | hpb
      · exact ha p hpa
      · exact hb p hpb
    · intro a _ ha p hp
      rw [FreeGroup.toWord_inv] at hp
      rw [FreeGroup.invRev] at hp
      simp only [List.mem_reverse, List.mem_map] at hp
      rcases hp with ⟨q, hq, rfl⟩
      exact ha q hq
  -- Key invariance: left multiplying `g` by `h ∈ HJ` leaves `dropLeadingColors J g.toWord` UNCHANGED!
  have hdrop_inv : ∀ h : HJ, ∀ g : FreeGen k,
      dropLeadingColors J (h.1 * g).toWord = dropLeadingColors J g.toWord := by
    intro h g
    let pref := g.toWord.takeWhile (fun p => decide (p.1 ∈ J))
    let tail := dropLeadingColors J g.toWord
    have hsplit : pref ++ tail = g.toWord := List.takeWhile_append_dropWhile
    have hpref_col : ∀ p ∈ pref, p.1 ∈ J := fun p hp =>
      of_decide_eq_true (mem_takeWhile_prop (p := fun q : Fin k × Bool => decide (q.1 ∈ J)) hp)
    have htail_head : ∀ p, tail.head? = some p → p.1 ∉ J := by
      intro p hp
      have hfalse := List.head?_dropWhile_not (p := fun q : Fin k × Bool => decide (q.1 ∈ J)) (l := g.toWord)
      dsimp [tail, dropLeadingColors] at hp
      rw [hp] at hfalse
      simpa using hfalse
    have hpref_mem : FreeGroup.mk pref ∈ HJ := by
      have haux : ∀ L : List (Fin k × Bool), (∀ p ∈ L, p.1 ∈ J) → FreeGroup.mk L ∈ HJ := by
        intro L hL
        induction L with
        | nil => exact HJ.one_mem
        | cons p ps ih =>
          have h1 : FreeGroup.mk (p :: ps) = FreeGroup.mk [p] * FreeGroup.mk ps := rfl
          rw [h1]
          refine HJ.mul_mem ?_ (ih fun q hq => hL q (by simp [hq]))
          rcases p with ⟨col, b⟩
          have hcol : col ∈ J := hL (col, b) (by simp)
          cases b with
        | true => exact Subgroup.subset_closure ⟨col, hcol, rfl⟩
        | false =>
          have hinv : FreeGroup.mk [(col, false)] = (gen col)⁻¹ := by
            change FreeGroup.mk [(col, false)] = (FreeGroup.mk [(col, true)])⁻¹
            rw [FreeGroup.inv_mk]; rfl
          rw [hinv]; exact HJ.inv_mem (Subgroup.subset_closure ⟨col, hcol, rfl⟩)
      exact haux pref hpref_col
    have hg_eq : g = FreeGroup.mk pref * FreeGroup.mk tail := by
      calc g = FreeGroup.mk g.toWord := FreeGroup.mk_toWord.symm
        _ = FreeGroup.mk (pref ++ tail) := by rw [hsplit]
        _ = FreeGroup.mk pref * FreeGroup.mk tail := rfl
    set h' : FreeGen k := h.1 * FreeGroup.mk pref
    have hh'_mem : h' ∈ HJ := HJ.mul_mem h.2 hpref_mem
    have htail_red : FreeGroup.IsReduced tail := by
      have hred := FreeGroup.isReduced_toWord (x := g)
      rw [← hsplit] at hred
      exact List.IsChain.right_of_append hred
    have hcat_red : FreeGroup.IsReduced (h'.toWord ++ tail) := by
      rw [FreeGroup.IsReduced, List.isChain_append]
      refine ⟨FreeGroup.isReduced_toWord, htail_red, fun a ha b hb => ?_⟩
      have haJ : a.1 ∈ J := hHJ_colors h' hh'_mem a (List.mem_of_getLast? ha)
      have hbJ : b.1 ∉ J := htail_head b hb
      intro heq; exact absurd (heq ▸ haJ) hbJ
    have hmul_eq : h.1 * g = FreeGroup.mk (h'.toWord ++ tail) := by
      rw [hg_eq, ← mul_assoc]
      change h' * FreeGroup.mk tail = FreeGroup.mk (h'.toWord ++ tail)
      conv_lhs => rw [← FreeGroup.mk_toWord (x := h')]
      rfl
    have htw : (h.1 * g).toWord = h'.toWord ++ tail := by
      rw [hmul_eq, FreeGroup.toWord_mk, FreeGroup.IsReduced.reduce_eq hcat_red]
    unfold dropLeadingColors
    rw [htw]
    have hdrop_pref : ∀ (L : List (Fin k × Bool)), (∀ p ∈ L, p.1 ∈ J) →
        (L ++ tail).dropWhile (fun p => decide (p.1 ∈ J)) = tail.dropWhile (fun p => decide (p.1 ∈ J)) := by
      intro L hL
      induction L with
      | nil => rfl
      | cons x xs ih =>
        have hx : decide (x.1 ∈ J) = true := decide_eq_true (hL x (by simp))
        rw [List.cons_append, List.dropWhile_cons, hx]
        simp only [↓reduceIte]
        exact ih fun q hq => hL q (by simp [hq])
    rw [hdrop_pref h'.toWord (hHJ_colors h' hh'_mem)]
    change tail.dropWhile (fun p => decide (p.1 ∈ J)) = tail
    cases ht : tail with
    | nil => rfl
    | cons x xs =>
      have hx : decide (x.1 ∈ J) = false := decide_eq_false (htail_head x (by rw [ht]; rfl))
      simp [List.dropWhile_cons, hx]
  -- Define `dist g := runCount (dropLeadingColors J g.toWord)` and
  -- `child g := if tail = [] then iOut else if tail.last.1 = iOut then iAlt else iOut`.
  let distFn (g : FreeGen k) : ℕ := runCount (dropLeadingColors J g.toWord)
  let childFn (g : FreeGen k) : Fin k :=
    match (dropLeadingColors J g.toWord).getLast? with
    | none => iOut
    | some p => if p.1 = iOut then iAlt else iOut
  have hchild_ne_last : ∀ (g : FreeGen k) (p : Fin k × Bool), g.toWord.getLast? = some p → p.1 ≠ childFn g := by
    intro g p hp
    unfold childFn
    cases htl : (dropLeadingColors J g.toWord).getLast? with
    | none =>
      have hnil : dropLeadingColors J g.toWord = [] := List.getLast?_eq_none_iff.mp htl
      have htake : g.toWord.takeWhile (fun q => decide (q.1 ∈ J)) = g.toWord := by
        have := List.takeWhile_append_dropWhile (p := fun q : Fin k × Bool => decide (q.1 ∈ J)) (l := g.toWord)
        change g.toWord.takeWhile _ ++ dropLeadingColors J g.toWord = g.toWord at this
        rw [hnil, List.append_nil] at this; exact this
      have hp_in : p ∈ g.toWord.takeWhile (fun q => decide (q.1 ∈ J)) := by
        rw [htake]; exact List.mem_of_getLast? hp
      have hpJ : p.1 ∈ J := of_decide_eq_true (mem_takeWhile_prop
        (p := fun q : Fin k × Bool => decide (q.1 ∈ J)) hp_in)
      intro heq; dsimp only at heq; exact hiOut (heq ▸ hpJ)
    | some q =>
      -- Since `dropLeadingColors J g.toWord` is a nonempty suffix of `g.toWord`, its last element IS `p`!
      have hsuf : dropLeadingColors J g.toWord <:+ g.toWord := List.dropWhile_suffix _
      rcases hsuf with ⟨pref, hpref⟩
      have hne : dropLeadingColors J g.toWord ≠ [] := fun hn => by rw [hn] at htl; simp at htl
      have hpq : p = q := by
        rw [← hpref, List.getLast?_append_of_ne_nil _ hne, htl] at hp
        exact (Option.some.inj hp).symm
      subst hpq
      dsimp only
      split_ifs with h0
      · rw [h0]; exact hiAlt.symm
      · exact h0
  refine
    { dist := distFn
      child := childFn
      dist_inv := fun h g => by dsimp [distFn]; rw [hdrop_inv h g]
      child_inv := fun h g => by dsimp [childFn]; rw [hdrop_inv h g]
      omit_inj := fun g₁ n₁ g₂ n₂ heq => by
        have hc : childFn g₁ = childFn g₂ := congrArg Prod.fst heq
        have hmul : g₁ * (gen (childFn g₁)) ^ (n₁ : ℤ) = g₂ * (gen (childFn g₂)) ^ (n₂ : ℤ) :=
          congrArg Prod.snd heq
        rw [← hc] at hmul
        set i := childFn g₁
        have h1 := toWord_mul_gen_zpow_of_ne_last g₁ i n₁ (fun p hp => hchild_ne_last g₁ p hp)
        have h2 := toWord_mul_gen_zpow_of_ne_last g₂ i n₂ (fun p hp => by rw [hc]; exact hchild_ne_last g₂ p hp)
        have hweq : g₁.toWord ++ List.replicate (n₁ : ℕ) (i, true) =
            g₂.toWord ++ List.replicate (n₂ : ℕ) (i, true) := by rw [← h1, ← h2, hmul]
        have hd1 : dropTrailingColor i (g₁.toWord ++ List.replicate (n₁ : ℕ) (i, true)) = g₁.toWord := by
          rw [dropTrailingColor_idempotent_append _ _ _ (fun p hp => by rw [List.mem_replicate] at hp; simp [hp.2]),
            dropTrailingColor_eq_self _ _ (fun p hp => hchild_ne_last g₁ p hp)]
        have hd2 : dropTrailingColor i (g₂.toWord ++ List.replicate (n₂ : ℕ) (i, true)) = g₂.toWord := by
          rw [dropTrailingColor_idempotent_append _ _ _ (fun p hp => by rw [List.mem_replicate] at hp; simp [hp.2]),
            dropTrailingColor_eq_self _ _ (fun p hp => by rw [hc]; exact hchild_ne_last g₂ p hp)]
        have hgeq : g₁ = g₂ := by
          have htw : g₁.toWord = g₂.toWord := by rw [← hd1, hweq, hd2]
          rw [← FreeGroup.mk_toWord (x := g₁), htw, FreeGroup.mk_toWord]
        subst hgeq
        have hrep : List.replicate (n₁ : ℕ) (i, true) = List.replicate (n₂ : ℕ) (i, true) :=
          List.append_cancel_left hweq
        exact ⟨rfl, PNat.eq (by simpa using congrArg List.length hrep)⟩
      desc := fun g n j hj g' m' heq => by
        -- Compare `(j, g * (gen j)^n) = (childFn g', g' * (gen (childFn g'))^m')`!
        have hjc : j = childFn g' := congrArg Prod.fst heq
        have hmul : g * (gen j) ^ (n : ℤ) = g' * (gen (childFn g')) ^ (m' : ℤ) := congrArg Prod.snd heq
        rw [← hjc] at hmul
        have h2 := toWord_mul_gen_zpow_of_ne_last g' j m' (fun p hp => by rw [hjc]; exact hchild_ne_last g' p hp)
        have hd2 : dropTrailingColor j (g * (gen j) ^ (n : ℤ)).toWord = g'.toWord := by
          rw [hmul, h2, dropTrailingColor_idempotent_append _ _ _
            (fun p hp => by rw [List.mem_replicate] at hp; simp [hp.2]),
            dropTrailingColor_eq_self _ _ (fun p hp => by rw [hjc]; exact hchild_ne_last g' p hp)]
        -- Also `dropTrailingColor j (g * (gen j)^n).toWord = dropTrailingColor j g.toWord`!
        have hbase_eq : dropTrailingColor j g.toWord = g'.toWord := by
          -- Both equal `dropTrailingColor j (g * (gen j)^n).toWord`!
          -- Wait: we know `g = FreeGroup.mk (dropTrailingColor j g.toWord) * (gen j)^e`,
          -- so `g * (gen j)^n = FreeGroup.mk (dropTrailingColor j g.toWord) * (gen j)^(e + n)`,
          -- whose `dropTrailingColor j` IS `dropTrailingColor j g.toWord`!
          have hred_b : FreeGroup.IsReduced (dropTrailingColor j g.toWord) :=
            isReduced_dropTrailingColor j FreeGroup.isReduced_toWord
          have hlast_b : ∀ p, (dropTrailingColor j g.toWord).getLast? = some p → p.1 ≠ j := by
            intro p hp
            unfold dropTrailingColor at hp
            rw [List.getLast?_reverse] at hp
            have hfalse := List.head?_dropWhile_not (p := fun q : Fin k × Bool => q.1 == j) (l := g.toWord.reverse)
            rw [hp] at hfalse; simpa using hfalse
          -- Express `g * (gen j)^n = FreeGroup.mk (dropTrailingColor j g.toWord ++ R)`!
          -- Actually even faster: `g'.toWord` doesn't end in `j` and `g' * (gen j)^m' = g * (gen j)^n`,
          -- so `g = g' * (gen j)^(m' - n)`!
          have hg_eq : g = g' * (gen j) ^ ((m' : ℤ) - (n : ℤ)) := by
            rw [sub_eq_add_neg, zpow_add, ← mul_assoc, ← hmul, mul_assoc, ← zpow_add,
              add_neg_cancel, zpow_zero, mul_one]
          -- Write `(gen j)^(m' - n) = FreeGroup.mk R` reduced of color `j`.
          have hpowR : ∀ e : ℤ, ∃ R : List (Fin k × Bool),
              FreeGroup.mk R = (gen j) ^ e ∧ FreeGroup.IsReduced R ∧ (∀ p ∈ R, p.1 = j) := by
            intro e; cases e with
            | ofNat d => exact ⟨List.replicate d (j, true), mk_replicate_true j d,
                List.isChain_replicate_of_rel _ (by simp), fun p hp => by rw [List.mem_replicate] at hp; simp [hp.2]⟩
            | negSucc d => exact ⟨List.replicate (d + 1) (j, false), mk_replicate_false j d,
                List.isChain_replicate_of_rel _ (by simp), fun p hp => by rw [List.mem_replicate] at hp; simp [hp.2]⟩
          rcases hpowR ((m' : ℤ) - (n : ℤ)) with ⟨R, hRmk, hRred, hRcol⟩
          have hcat_red : FreeGroup.IsReduced (g'.toWord ++ R) := by
            rw [FreeGroup.IsReduced, List.isChain_append]
            refine ⟨FreeGroup.isReduced_toWord, hRred, fun a ha b hb => ?_⟩
            have ha_ne : a.1 ≠ j := by rw [hjc]; exact hchild_ne_last g' a ha
            have hb_eq : b.1 = j := hRcol b (List.mem_of_head? hb)
            intro heq'; exact absurd (heq'.trans hb_eq) ha_ne
          have hgtw : g.toWord = g'.toWord ++ R := by
            rw [hg_eq, ← hRmk]
            have hmk_eq : g' * FreeGroup.mk R = FreeGroup.mk (g'.toWord ++ R) := by
              conv_lhs => rw [← FreeGroup.mk_toWord (x := g')]
              rfl
            rw [hmk_eq, FreeGroup.toWord_mk, FreeGroup.IsReduced.reduce_eq hcat_red]
          rw [hgtw, dropTrailingColor_idempotent_append _ _ _ hRcol,
            dropTrailingColor_eq_self _ _ (fun p hp => by rw [hjc]; exact hchild_ne_last g' p hp)]
        -- Now we know `g'.toWord = dropTrailingColor j g.toWord`!
        -- Case A: `g.toWord` does NOT end in color `j` → then `g'.toWord = g.toWord`, so `g' = g`,
        -- forcing `j = childFn g`, contradicting `hj`!
        by_cases hlast : ∃ p, g.toWord.getLast? = some p ∧ p.1 = j
        · rcases hlast with ⟨p, hp, hpj⟩
          -- Case B: `g.toWord` DOES end in color `j`!
          -- Subcase B1: `dropLeadingColors J g.toWord = []` (so `g ∈ HJ`, all colors of `g.toWord` are in `J`,
          -- hence `j ∈ J` AND `g' ∈ HJ`, so `childFn g' = iOut ∉ J`, contradicting `j = childFn g'`!).
          by_cases htail_nil : dropLeadingColors J g.toWord = []
          · exfalso
            have htake : g.toWord.takeWhile (fun q => decide (q.1 ∈ J)) = g.toWord := by
              have := List.takeWhile_append_dropWhile (p := fun q : Fin k × Bool => decide (q.1 ∈ J)) (l := g.toWord)
              change g.toWord.takeWhile _ ++ dropLeadingColors J g.toWord = g.toWord at this
              rw [htail_nil, List.append_nil] at this; exact this
            have hjJ : j ∈ J := hpj ▸ of_decide_eq_true (mem_takeWhile_prop
              (p := fun q : Fin k × Bool => decide (q.1 ∈ J)) (by rw [htake]; exact List.mem_of_getLast? hp))
            have hsub_pref : g'.toWord <+: g.toWord := by
              rw [← hbase_eq]
              unfold dropTrailingColor
              have hsuf : g.toWord.reverse.dropWhile (fun q => q.1 == j) <:+ g.toWord.reverse := List.dropWhile_suffix _
              rw [← List.reverse_prefix, List.reverse_reverse] at hsuf; exact hsuf
            have hg'J : ∀ q ∈ g'.toWord, q.1 ∈ J := fun q hq =>
              of_decide_eq_true (mem_takeWhile_prop (p := fun q : Fin k × Bool => decide (q.1 ∈ J))
                (by rw [htake]; exact hsub_pref.subset hq))
            have htail'_nil : dropLeadingColors J g'.toWord = [] := by
              unfold dropLeadingColors
              have haux : ∀ L : List (Fin k × Bool), (∀ q ∈ L, q.1 ∈ J) →
                  L.dropWhile (fun q => decide (q.1 ∈ J)) = [] := by
                intro L hL; induction L with
                | nil => rfl
                | cons x xs ih =>
                  rw [List.dropWhile_cons, decide_eq_true (hL x (by simp))]
                  simp only [↓reduceIte]
                  exact ih fun q hq => hL q (by simp [hq])
              exact haux g'.toWord hg'J
            have hch' : childFn g' = iOut := by unfold childFn; rw [htail'_nil]; rfl
            exact hiOut (hch' ▸ hjc ▸ hjJ)
          · -- Subcase B2: `tail := dropLeadingColors J g.toWord` is nonempty!
            dsimp [distFn]
            have hsplit : g.toWord.takeWhile (fun q => decide (q.1 ∈ J)) ++ dropLeadingColors J g.toWord = g.toWord :=
              List.takeWhile_append_dropWhile
            have hp_tail : (dropLeadingColors J g.toWord).getLast? = some p := by
              rw [← hsplit, List.getLast?_append_of_ne_nil _ htail_nil] at hp; exact hp
            have hpref_col : ∀ q ∈ g.toWord.takeWhile (fun q => decide (q.1 ∈ J)), q.1 ∈ J := fun q hq =>
              of_decide_eq_true (mem_takeWhile_prop (p := fun q : Fin k × Bool => decide (q.1 ∈ J)) hq)
            have htail_head : ∀ q, (dropLeadingColors J g.toWord).head? = some q → q.1 ∉ J := by
              intro q hq
              have hf := List.head?_dropWhile_not (p := fun r : Fin k × Bool => decide (r.1 ∈ J)) (l := g.toWord)
              dsimp [dropLeadingColors] at hq
              rw [hq] at hf; simpa using hf
            rw [← hbase_eq]
            by_cases hdt_nil : dropTrailingColor j (dropLeadingColors J g.toWord) = []
            · have hj_notJ : j ∉ J := by
                cases ht : dropLeadingColors J g.toWord with
                | nil => exact absurd ht htail_nil
                | cons x xs =>
                  have hx_notJ : x.1 ∉ J := htail_head x (by rw [ht]; rfl)
                  have hx_j : x.1 = j := by
                    by_contra hxj
                    have hdrop_ne : (x :: xs).reverse.dropWhile (fun q => q.1 == j) ≠ [] := by
                      intro hemp
                      have hmem : x ∈ (x :: xs).reverse := by simp
                      have hall : ∀ q ∈ (x :: xs).reverse, (q.1 == j) = true := by
                        have htw := List.takeWhile_append_dropWhile (p := fun q : Fin k × Bool => q.1 == j)
                          (l := (x :: xs).reverse)
                        rw [hemp, List.append_nil] at htw
                        intro q hq; rw [← htw] at hq
                        exact mem_takeWhile_prop (p := fun r : Fin k × Bool => r.1 == j) hq
                      exact hxj (beq_iff_eq.mp (hall x hmem))
                    unfold dropTrailingColor at hdt_nil
                    rw [ht] at hdt_nil
                    exact hdrop_ne (List.reverse_eq_nil_iff.mp hdt_nil)
                  rwa [← hx_j]
              have hall_tail_j : ∀ q ∈ dropLeadingColors J g.toWord, q.1 = j := by
                unfold dropTrailingColor at hdt_nil
                have hdw : (dropLeadingColors J g.toWord).reverse.dropWhile (fun q => q.1 == j) = [] :=
                  List.reverse_eq_nil_iff.mp hdt_nil
                have htw := List.takeWhile_append_dropWhile (p := fun q : Fin k × Bool => q.1 == j)
                  (l := (dropLeadingColors J g.toWord).reverse)
                rw [hdw, List.append_nil] at htw
                intro q hq
                have hqr : q ∈ (dropLeadingColors J g.toWord).reverse := by simpa using hq
                rw [← htw] at hqr
                exact beq_iff_eq.mp (mem_takeWhile_prop (p := fun r : Fin k × Bool => r.1 == j) hqr)
              have hdt_eq : dropTrailingColor j g.toWord = g.toWord.takeWhile (fun q => decide (q.1 ∈ J)) := by
                conv_lhs => rw [← hsplit]
                rw [dropTrailingColor_idempotent_append _ _ _ hall_tail_j]
                exact dropTrailingColor_eq_self _ _ fun q hq (heq : q.1 = j) =>
                  hj_notJ (heq ▸ hpref_col q (List.mem_of_getLast? hq))
              have hdl_nil : dropLeadingColors J (dropTrailingColor j g.toWord) = [] := by
                rw [hdt_eq]
                unfold dropLeadingColors
                have haux : ∀ L : List (Fin k × Bool), (∀ q ∈ L, q.1 ∈ J) →
                    L.dropWhile (fun q => decide (q.1 ∈ J)) = [] := by
                  intro L hL; induction L with
                  | nil => rfl
                  | cons x xs ih =>
                    rw [List.dropWhile_cons, decide_eq_true (hL x (by simp))]
                    simp only [↓reduceIte]
                    exact ih fun q hq => hL q (by simp [hq])
                exact haux _ hpref_col
              rw [hdl_nil, show runCount ([] : List (Fin k × Bool)) = 0 from rfl]
              have hpos_rc : ∀ (L : List (Fin k × Bool)), L ≠ [] → 0 < runCount L := by
                intro L; induction L with
                | nil => intro h; exact absurd rfl h
                | cons a as ih =>
                  intro _
                  cases as with
                  | nil => simp [runCount]
                  | cons b bs =>
                    have := ih (by simp)
                    simp only [runCount]; omega
              exact hpos_rc _ htail_nil
            · have hdt_append : dropTrailingColor j g.toWord =
                  g.toWord.takeWhile (fun q => decide (q.1 ∈ J)) ++
                  dropTrailingColor j (dropLeadingColors J g.toWord) := by
                conv_lhs => rw [← hsplit]
                unfold dropTrailingColor
                rw [List.reverse_append]
                have hne_dw : (dropLeadingColors J g.toWord).reverse.dropWhile (fun q => q.1 == j) ≠ [] :=
                  fun hn => hdt_nil (by unfold dropTrailingColor; rw [hn]; rfl)
                have hdw_app : ∀ (A B : List (Fin k × Bool)) (p : Fin k × Bool → Bool),
                    A.dropWhile p ≠ [] → (A ++ B).dropWhile p = A.dropWhile p ++ B := by
                  intro A B p hA
                  induction A with
                  | nil => simp at hA
                  | cons x xs ih =>
                    rw [List.cons_append, List.dropWhile_cons, List.dropWhile_cons]
                    cases hpx : p x with
                    | false => simp
                    | true =>
                      simp only [↓reduceIte]
                      apply ih
                      rw [List.dropWhile_cons, hpx] at hA
                      simpa using hA
                rw [hdw_app _ _ _ hne_dw, List.reverse_append, List.reverse_reverse]
              have hhead_dt : ∀ q, (dropTrailingColor j (dropLeadingColors J g.toWord)).head? = some q → q.1 ∉ J := by
                intro q hq
                have hpref_dt : dropTrailingColor j (dropLeadingColors J g.toWord) <+: dropLeadingColors J g.toWord := by
                  unfold dropTrailingColor
                  have hsuf := List.dropWhile_suffix (p := fun r : Fin k × Bool => r.1 == j)
                    (l := (dropLeadingColors J g.toWord).reverse)
                  rw [← List.reverse_prefix, List.reverse_reverse] at hsuf; exact hsuf
                rcases hpref_dt with ⟨rest, hrest⟩
                cases hdt : dropTrailingColor j (dropLeadingColors J g.toWord) with
                | nil => exact absurd hdt hdt_nil
                | cons x xs =>
                  rw [hdt, List.head?_cons, Option.some.injEq] at hq
                  subst hq
                  rw [hdt, List.cons_append] at hrest
                  exact htail_head x (by rw [← hrest]; rfl)
              have hdl_eq : dropLeadingColors J (dropTrailingColor j g.toWord) =
                  dropTrailingColor j (dropLeadingColors J g.toWord) := by
                rw [hdt_append]
                unfold dropLeadingColors
                have hdrop_pref : ∀ (L : List (Fin k × Bool)), (∀ q ∈ L, q.1 ∈ J) →
                    (L ++ dropTrailingColor j (dropLeadingColors J g.toWord)).dropWhile (fun q => decide (q.1 ∈ J)) =
                    (dropTrailingColor j (dropLeadingColors J g.toWord)).dropWhile (fun q => decide (q.1 ∈ J)) := by
                  intro L hL; induction L with
                  | nil => rfl
                  | cons x xs ih =>
                    rw [List.cons_append, List.dropWhile_cons, decide_eq_true (hL x (by simp))]
                    simp only [↓reduceIte]
                    exact ih fun q hq => hL q (by simp [hq])
                change (g.toWord.takeWhile (fun q => decide (q.1 ∈ J)) ++
                    dropTrailingColor j (dropLeadingColors J g.toWord)).dropWhile (fun q => decide (q.1 ∈ J)) =
                    dropTrailingColor j (dropLeadingColors J g.toWord)
                rw [hdrop_pref _ hpref_col]
                cases hdt : dropTrailingColor j (dropLeadingColors J g.toWord) with
                | nil => rfl
                | cons x xs =>
                  have hx : decide (x.1 ∈ J) = false := decide_eq_false (hhead_dt x (by rw [hdt]; rfl))
                  simp [hx]
              rw [hdl_eq]
              exact runCount_dropTrailingColor_lt j (dropLeadingColors J g.toWord) hp_tail hpj
        · exfalso
          have hno : ∀ p, g.toWord.getLast? = some p → p.1 ≠ j := fun p hp heq => hlast ⟨p, hp, heq⟩
          rw [dropTrailingColor_eq_self j g.toWord hno] at hbase_eq
          have hgeq : g = g' := by
            rw [← FreeGroup.mk_toWord (x := g), hbase_eq, FreeGroup.mk_toWord]
          subst hgeq
          exact hj hjc }

/-- **Proposition 6 (Part 1)**: For every `k ≥ 2` and every nonempty proper subset
`J ⊂ {1, ..., k}`, the subgroup generated by `{s_i : i ∈ J}` acts as a Bernoulli shift. -/
theorem prop6_proper_subgroup_bernoulli {k : ℕ} (hk : 2 ≤ k)
    (J : Finset (Fin k)) (hJ_ne : J ≠ Finset.univ) :
    IsBernoulliAction (H := Subgroup.closure (gen '' (J : Set (Fin k))))
      (fun h x => shiftAct h.1 x) (mu hk) :=
  (properSubgroupTreeData hk J hJ_ne).isBernoulliAction_of_treeData

/-! ### Part 5: Lemma 5 — General Center-Line Tree and Subtree Bernoulli Criterion -/

/-- A generator line `(i, g ⟨s_i⟩)` represented canonically by its color `i` and base word
`FreeGroup.mk (dropTrailingColor i g.toWord)` (which does not end in color `i`). -/
abbrev GenLine (k : ℕ) : Type :=
  {p : Fin k × FreeGen k // dropTrailingColor p.1 p.2.toWord = p.2.toWord}

/-- Canonical line of color `i` passing through center `g`. -/
def lineOf {k : ℕ} (i : Fin k) (g : FreeGen k) : GenLine k :=
  ⟨(i, FreeGroup.mk (dropTrailingColor i g.toWord)), by
    have hred := isReduced_dropTrailingColor i (FreeGroup.isReduced_toWord (x := g))
    rw [FreeGroup.toWord_mk, FreeGroup.IsReduced.reduce_eq hred]
    apply dropTrailingColor_eq_self
    intro p hp
    unfold dropTrailingColor at hp
    rw [List.getLast?_reverse] at hp
    have hf := List.head?_dropWhile_not (p := fun q : Fin k × Bool => q.1 == i) (l := g.toWord.reverse)
    rw [hp] at hf; simpa using hf⟩

lemma lineOf_eq_iff {k : ℕ} (i : Fin k) (g₁ g₂ : FreeGen k) :
    lineOf i g₁ = lineOf i g₂ ↔ ∃ d : ℤ, g₂ = g₁ * (gen i) ^ d := by
  constructor
  · intro h
    have heq : dropTrailingColor i g₁.toWord = dropTrailingColor i g₂.toWord := by
      have hmk : FreeGroup.mk (dropTrailingColor i g₁.toWord) = FreeGroup.mk (dropTrailingColor i g₂.toWord) :=
        congrArg (fun L : GenLine k => L.1.2) h
      have h1 := isReduced_dropTrailingColor i (FreeGroup.isReduced_toWord (x := g₁))
      have h2 := isReduced_dropTrailingColor i (FreeGroup.isReduced_toWord (x := g₂))
      have htw := congrArg FreeGroup.toWord hmk
      rw [FreeGroup.toWord_mk, FreeGroup.toWord_mk, FreeGroup.IsReduced.reduce_eq h1,
        FreeGroup.IsReduced.reduce_eq h2] at htw
      exact htw
    have hfactor : ∀ g : FreeGen k, ∃ e : ℤ, g = FreeGroup.mk (dropTrailingColor i g.toWord) * (gen i) ^ e := by
      intro g
      let trail := (g.toWord.reverse.takeWhile (fun p => p.1 == i)).reverse
      have hsplit : dropTrailingColor i g.toWord ++ trail = g.toWord := by
        dsimp [dropTrailingColor, trail]
        rw [← List.reverse_append, List.takeWhile_append_dropWhile, List.reverse_reverse]
      have hcol : ∀ p ∈ trail, p.1 = i := fun p hp =>
        beq_iff_eq.mp (mem_takeWhile_prop (p := fun q : Fin k × Bool => q.1 == i) (by simpa [trail] using hp))
      have hmk_pow : ∀ L : List (Fin k × Bool), (∀ p ∈ L, p.1 = i) → ∃ e : ℤ, FreeGroup.mk L = (gen i) ^ e := by
        intro L hL; induction L with
        | nil => exact ⟨0, by simp [FreeGroup.one_eq_mk]⟩
        | cons p ps ih =>
          rcases ih (fun q hq => hL q (by simp [hq])) with ⟨e, he⟩
          rcases p with ⟨col, b⟩
          have hc : col = i := hL (col, b) (by simp); subst hc
          have hcons : FreeGroup.mk ((col, b) :: ps) = FreeGroup.mk [(col, b)] * FreeGroup.mk ps := rfl
          rw [hcons, he]
          cases b with
          | true => exact ⟨1 + e, by rw [zpow_add, zpow_one]; rfl⟩
          | false =>
            refine ⟨-1 + e, ?_⟩
            rw [zpow_add, zpow_neg_one]
            have hinv : FreeGroup.mk [(col, false)] = (gen col)⁻¹ := by
              change FreeGroup.mk [(col, false)] = (FreeGroup.mk [(col, true)])⁻¹
              rw [FreeGroup.inv_mk]; rfl
            rw [hinv]
      rcases hmk_pow trail hcol with ⟨e, he⟩
      refine ⟨e, ?_⟩
      calc g = FreeGroup.mk g.toWord := FreeGroup.mk_toWord.symm
        _ = FreeGroup.mk (dropTrailingColor i g.toWord ++ trail) := by rw [hsplit]
        _ = FreeGroup.mk (dropTrailingColor i g.toWord) * FreeGroup.mk trail := rfl
        _ = FreeGroup.mk (dropTrailingColor i g.toWord) * (gen i) ^ e := by rw [he]
    rcases hfactor g₁ with ⟨e₁, hg₁⟩
    rcases hfactor g₂ with ⟨e₂, hg₂⟩
    refine ⟨e₂ - e₁, ?_⟩
    rw [hg₁, hg₂, heq, mul_assoc, ← zpow_add, add_sub_cancel]
  · rintro ⟨d, rfl⟩
    have hbase : dropTrailingColor i (g₁ * (gen i) ^ d).toWord = dropTrailingColor i g₁.toWord := by
      let baseL := dropTrailingColor i g₁.toWord
      let trail := (g₁.toWord.reverse.takeWhile (fun p => p.1 == i)).reverse
      have hsplit : baseL ++ trail = g₁.toWord := by
        dsimp [baseL, trail, dropTrailingColor]
        rw [← List.reverse_append, List.takeWhile_append_dropWhile, List.reverse_reverse]
      have hcol : ∀ p ∈ trail, p.1 = i := fun p hp =>
        beq_iff_eq.mp (mem_takeWhile_prop (p := fun q : Fin k × Bool => q.1 == i) (by simpa [trail] using hp))
      have hbase_last : ∀ p, baseL.getLast? = some p → p.1 ≠ i := by
        intro p hp
        dsimp [baseL, dropTrailingColor] at hp
        rw [List.getLast?_reverse] at hp
        have hf := List.head?_dropWhile_not (p := fun q : Fin k × Bool => q.1 == i) (l := g₁.toWord.reverse)
        rw [hp] at hf; simpa using hf
      have hmk_pow : ∀ L : List (Fin k × Bool), (∀ p ∈ L, p.1 = i) → ∃ e : ℤ, FreeGroup.mk L = (gen i) ^ e := by
        intro L hL; induction L with
        | nil => exact ⟨0, by simp [FreeGroup.one_eq_mk]⟩
        | cons p ps ih =>
          rcases ih (fun q hq => hL q (by simp [hq])) with ⟨e, he⟩
          rcases p with ⟨col, b⟩
          have hc : col = i := hL (col, b) (by simp); subst hc
          have hcons : FreeGroup.mk ((col, b) :: ps) = FreeGroup.mk [(col, b)] * FreeGroup.mk ps := rfl
          rw [hcons, he]
          cases b with
          | true => exact ⟨1 + e, by rw [zpow_add, zpow_one]; rfl⟩
          | false =>
            refine ⟨-1 + e, ?_⟩
            rw [zpow_add, zpow_neg_one]
            have hinv : FreeGroup.mk [(col, false)] = (gen col)⁻¹ := by
              change FreeGroup.mk [(col, false)] = (FreeGroup.mk [(col, true)])⁻¹
              rw [FreeGroup.inv_mk]; rfl
            rw [hinv]
      rcases hmk_pow trail hcol with ⟨m, hm⟩
      have hg1 : g₁ = FreeGroup.mk baseL * (gen i) ^ m := by
        calc g₁ = FreeGroup.mk g₁.toWord := FreeGroup.mk_toWord.symm
          _ = FreeGroup.mk (baseL ++ trail) := by rw [hsplit]
          _ = FreeGroup.mk baseL * FreeGroup.mk trail := rfl
          _ = FreeGroup.mk baseL * (gen i) ^ m := by rw [hm]
      have hpowR : ∀ e : ℤ, ∃ R : List (Fin k × Bool),
          FreeGroup.mk R = (gen i) ^ e ∧ FreeGroup.IsReduced R ∧ (∀ p ∈ R, p.1 = i) := by
        intro e; cases e with
        | ofNat r => exact ⟨List.replicate r (i, true), mk_replicate_true i r,
            List.isChain_replicate_of_rel _ (by simp), fun p hp => by rw [List.mem_replicate] at hp; simp [hp.2]⟩
        | negSucc r => exact ⟨List.replicate (r + 1) (i, false), mk_replicate_false i r,
            List.isChain_replicate_of_rel _ (by simp), fun p hp => by rw [List.mem_replicate] at hp; simp [hp.2]⟩
      rcases hpowR (m + d) with ⟨R, hRmk, hRred, hRcol⟩
      have hcat_red : FreeGroup.IsReduced (baseL ++ R) := by
        rw [FreeGroup.IsReduced, List.isChain_append]
        refine ⟨isReduced_dropTrailingColor i FreeGroup.isReduced_toWord, hRred, fun a ha b hb => ?_⟩
        intro heq; exact False.elim (hbase_last a ha (heq.trans (hRcol b (List.mem_of_head? hb))))
      have htw : (g₁ * (gen i) ^ d).toWord = baseL ++ R := by
        rw [hg1, mul_assoc, ← zpow_add, ← hRmk]
        change (FreeGroup.mk (baseL ++ R)).toWord = baseL ++ R
        rw [FreeGroup.toWord_mk, FreeGroup.IsReduced.reduce_eq hcat_red]
      rw [htw, dropTrailingColor_idempotent_append _ _ _ hRcol, dropTrailingColor_eq_self _ _ hbase_last]
    exact Subtype.ext (Prod.ext rfl (by dsimp [lineOf]; rw [hbase]))

lemma lineOf_mul_gen_zpow {k : ℕ} (i : Fin k) (g : FreeGen k) (d : ℤ) :
    lineOf i (g * (gen i) ^ d) = lineOf i g :=
  ((lineOf_eq_iff i g (g * (gen i) ^ d)).mpr ⟨d, rfl⟩).symm

/-- Vertices of the center/generator-line tree (Lemma 5). -/
abbrev TreeVert (k : ℕ) : Type := FreeGen k ⊕ GenLine k

/-- Left action of `F_k` on vertices of the center/generator-line tree. -/
def actVert {k : ℕ} (a : FreeGen k) : TreeVert k → TreeVert k
  | Sum.inl g => Sum.inl (a * g)
  | Sum.inr L => Sum.inr (lineOf L.1.1 (a * L.1.2))

lemma actVert_inr_lineOf {k : ℕ} (a g : FreeGen k) (i : Fin k) :
    actVert a (Sum.inr (lineOf i g)) = Sum.inr (lineOf i (a * g)) := by
  dsimp [actVert]
  congr 1
  have h1 : lineOf i (lineOf i g).1.2 = lineOf i g := by
    have hbase : dropTrailingColor i (lineOf i g).1.2.toWord = (lineOf i g).1.2.toWord := (lineOf i g).2
    exact Subtype.ext (Prod.ext rfl (by
      change FreeGroup.mk (dropTrailingColor i (lineOf i g).1.2.toWord) = (lineOf i g).1.2
      rw [hbase, FreeGroup.mk_toWord]))
  rcases (lineOf_eq_iff i g (lineOf i g).1.2).mp h1.symm with ⟨d, hd⟩
  change lineOf i (a * (lineOf i g).1.2) = lineOf i (a * g)
  rw [hd, ← mul_assoc, lineOf_mul_gen_zpow]

lemma actVert_one {k : ℕ} (v : TreeVert k) : actVert (1 : FreeGen k) v = v := by
  cases v with
  | inl g => simp [actVert]
  | inr L =>
    dsimp [actVert]
    congr 1
    exact Subtype.ext (Prod.ext rfl (by dsimp [lineOf]; rw [one_mul, L.2, FreeGroup.mk_toWord]))

lemma actVert_mul {k : ℕ} (a b : FreeGen k) (v : TreeVert k) :
    actVert (a * b) v = actVert a (actVert b v) := by
  cases v with
  | inl g => simp [actVert, mul_assoc]
  | inr L =>
    change Sum.inr (lineOf L.1.1 ((a * b) * L.1.2)) = actVert a (Sum.inr (lineOf L.1.1 (b * L.1.2)))
    rw [actVert_inr_lineOf, mul_assoc]

/-- Adjacency in the bipartite center/generator-line tree. -/
def treeEdge {k : ℕ} (u v : TreeVert k) : Prop :=
  (∃ g i, u = Sum.inl g ∧ v = Sum.inr (lineOf i g)) ∨
  (∃ g i, v = Sum.inl g ∧ u = Sum.inr (lineOf i g))

lemma treeEdge_symm {k : ℕ} {u v : TreeVert k} (h : treeEdge u v) : treeEdge v u :=
  h.symm

lemma treeEdge_actVert {k : ℕ} (a : FreeGen k) {u v : TreeVert k} (h : treeEdge u v) :
    treeEdge (actVert a u) (actVert a v) := by
  rcases h with ⟨g, i, rfl, rfl⟩ | ⟨g, i, rfl, rfl⟩
  · left; exact ⟨a * g, i, rfl, actVert_inr_lineOf a g i⟩
  · right; exact ⟨a * g, i, rfl, actVert_inr_lineOf a g i⟩

/-- A path in the center/generator-line tree is a list of vertices with consecutive `treeEdge`. -/
def IsTreePath {k : ℕ} (L : List (TreeVert k)) : Prop :=
  L ≠ [] ∧ L.IsChain treeEdge

/-- Non-backtracking path: no immediate reversal `u, v, u`. -/
def IsNonBacktracking {k : ℕ} : List (TreeVert k) → Prop
  | [] => True
  | [_] => True
  | [_, _] => True
  | a :: b :: c :: rest => a ≠ c ∧ IsNonBacktracking (b :: c :: rest)

/-- Helper for `tree_acyclic`: every non-backtracking path of length `2*m + 3` starting at a center
ends at a DIFFERENT center (by `alternating_zpow_prod_spec`). -/
lemma tree_acyclic_center {k : ℕ} (hk : 2 ≤ k) :
    ∀ (m : ℕ) (P : List (TreeVert k)),
      P.length = 2 * (m + 1) + 1 → P.IsChain treeEdge → IsNonBacktracking P →
      ∀ g₀ L₁ rest, P = Sum.inl g₀ :: Sum.inr L₁ :: rest →
      ∃ g_end : FreeGen k, P.getLast? = some (Sum.inl g_end) ∧
        (g₀⁻¹ * g_end).toWord ≠ [] ∧
        ∃ p, (g₀⁻¹ * g_end).toWord.head? = some p ∧ p.1 = L₁.1.1 := by
  intro m
  induction m with
  | zero =>
    intro P hPlen hPch hPnb g₀ L₁ rest hPeq
    rcases rest with _ | ⟨v₂, _ | ⟨_, _⟩⟩
    · simp [hPeq] at hPlen
    · subst hPeq
      have he1 : treeEdge (Sum.inl g₀) (Sum.inr L₁) := List.IsChain.rel hPch
      have he2 : treeEdge (Sum.inr L₁) v₂ := List.IsChain.rel (List.IsChain.tail hPch)
      rcases he1 with ⟨g₀', i₀, hg0', hL1⟩ | ⟨_, _, _, hcon⟩
      · have hg0eq : g₀' = g₀ := (Sum.inl.inj hg0').symm; subst g₀'
        cases hL1
        rcases he2 with ⟨_, _, hcon, _⟩ | ⟨g₁, i₁, hv2, hline⟩
        · cases hcon
        · subst hv2
          have hi : i₁ = i₀ := congrArg (fun L : GenLine k => L.1.1) (Sum.inr.inj hline).symm
          subst hi
          rcases (lineOf_eq_iff i₁ g₀ g₁).mp (Sum.inr.inj hline) with ⟨d, hd⟩
          have hne_g : g₀ ≠ g₁ := fun h => hPnb.1 (by rw [h])
          have hd_ne : d ≠ 0 := fun h => hne_g (by rw [hd, h, zpow_zero, mul_one])
          have hdiff : g₀⁻¹ * g₁ = (gen i₁) ^ d := by rw [hd, inv_mul_cancel_left]
          have ⟨hne_w, hmem_w⟩ := zpow_gen_toWord_spec i₁ hd_ne
          refine ⟨g₁, rfl, by rw [hdiff]; exact hne_w, ?_⟩
          cases hh : ((gen i₁) ^ d).toWord.head? with
          | none => exact absurd (List.head?_eq_none_iff.mp hh) hne_w
          | some p => exact ⟨p, by rw [hdiff]; exact hh, hmem_w p (List.mem_of_head? hh)⟩
      · cases hcon
    · simp [hPeq] at hPlen
  | succ m ih =>
    intro P hPlen hPch hPnb g₀ L₁ rest hPeq
    rcases rest with _ | ⟨v₂, _ | ⟨v₃, rest'⟩⟩
    · simp [hPeq] at hPlen
    · simp [hPeq] at hPlen
    · subst hPeq
      have he1 : treeEdge (Sum.inl g₀) (Sum.inr L₁) := List.IsChain.rel hPch
      have he2 : treeEdge (Sum.inr L₁) v₂ := List.IsChain.rel (List.IsChain.tail hPch)
      have he3 : treeEdge v₂ v₃ := List.IsChain.rel (List.IsChain.tail (List.IsChain.tail hPch))
      rcases he1 with ⟨g₀', i₀, hg0', hL1⟩ | ⟨_, _, _, hcon⟩
      · have hg0eq : g₀' = g₀ := (Sum.inl.inj hg0').symm; subst g₀'
        cases hL1
        rcases he2 with ⟨_, _, hcon, _⟩ | ⟨g₁, i₁, hv2, hline⟩
        · cases hcon
        · subst hv2
          have hi : i₁ = i₀ := congrArg (fun L : GenLine k => L.1.1) (Sum.inr.inj hline).symm
          subst hi
          rcases (lineOf_eq_iff i₁ g₀ g₁).mp (Sum.inr.inj hline) with ⟨d, hd⟩
          have hne_g : g₀ ≠ g₁ := fun h => hPnb.1 (by rw [h])
          have hd_ne : d ≠ 0 := fun h => hne_g (by rw [hd, h, zpow_zero, mul_one])
          rcases he3 with ⟨g₁', j₁, hg1', hv3⟩ | ⟨_, _, _, hcon⟩
          · have hg1eq : g₁' = g₁ := (Sum.inl.inj hg1').symm; subst g₁'
            subst hv3
            have hne_L : lineOf i₁ g₀ ≠ lineOf j₁ g₁ := fun h => hPnb.2.1 (by rw [h])
            have hji : j₁ ≠ i₁ := fun h => hne_L (by rw [h, Sum.inr.inj hline])
            have hsub_len : (Sum.inl g₁ :: Sum.inr (lineOf j₁ g₁) :: rest').length = 2 * (m + 1) + 1 := by
              simp at hPlen ⊢; omega
            have hsub_ch : (Sum.inl g₁ :: Sum.inr (lineOf j₁ g₁) :: rest').IsChain treeEdge :=
              List.IsChain.tail (List.IsChain.tail hPch)
            have hsub_nb : IsNonBacktracking (Sum.inl g₁ :: Sum.inr (lineOf j₁ g₁) :: rest') := hPnb.2.2
            rcases ih _ hsub_len hsub_ch hsub_nb g₁ (lineOf j₁ g₁) rest' rfl with
              ⟨g_end, hlast, hne_tail, q, hq_head, hq_col⟩
            -- Concatenate `(gen i₁)^d` and `g₁⁻¹ * g_end` — no cancellation because `i₁ ≠ j₁`!
            have ⟨hne_d, hmem_d⟩ := zpow_gen_toWord_spec i₁ hd_ne
            have hcat_red : FreeGroup.IsReduced (((gen i₁) ^ d).toWord ++ (g₁⁻¹ * g_end).toWord) := by
              rw [FreeGroup.IsReduced, List.isChain_append]
              refine ⟨FreeGroup.isReduced_toWord, FreeGroup.isReduced_toWord, fun a ha b hb => ?_⟩
              have ha_col : a.1 = i₁ := hmem_d a (List.mem_of_getLast? ha)
              rw [hq_head] at hb; simp only [Option.mem_def, Option.some.injEq] at hb; subst hb
              intro heq; exact absurd (hq_col.symm.trans (heq.symm.trans ha_col)) hji
            have hmul_eq : g₀⁻¹ * g_end = (gen i₁) ^ d * (g₁⁻¹ * g_end) := by
              rw [hd]; group
            have htw : (g₀⁻¹ * g_end).toWord = ((gen i₁) ^ d).toWord ++ (g₁⁻¹ * g_end).toWord := by
              rw [hmul_eq]
              have : (gen i₁) ^ d * (g₁⁻¹ * g_end) =
                  FreeGroup.mk (((gen i₁) ^ d).toWord ++ (g₁⁻¹ * g_end).toWord) := by
                conv_lhs => rw [← FreeGroup.mk_toWord (x := (gen i₁) ^ d),
                  ← FreeGroup.mk_toWord (x := g₁⁻¹ * g_end)]
                rfl
              rw [this, FreeGroup.toWord_mk, FreeGroup.IsReduced.reduce_eq hcat_red]
            refine ⟨g_end, by simpa using hlast, by rw [htw]; simp [hne_d], ?_⟩
            cases hh : ((gen i₁) ^ d).toWord with
            | nil => exact absurd hh hne_d
            | cons p ps =>
              refine ⟨p, by rw [htw, hh]; rfl, ?_⟩
              exact hmem_d p (by rw [hh]; simp)
          · cases hcon
      · cases hcon

/-- Clean parity lemma for bipartite `treeEdge`-chains by strong induction on length. -/
lemma treeEdge_chain_odd_of_same_side {k : ℕ} : ∀ (n : ℕ) (P : List (TreeVert k)),
    P.length = n → P.IsChain treeEdge →
    (∀ g g', P.head? = some (Sum.inl g) → P.getLast? = some (Sum.inl g') → Odd P.length) ∧
    (∀ l l', P.head? = some (Sum.inr l) → P.getLast? = some (Sum.inr l') → Odd P.length) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro P hlen hch
    rcases P with _ | ⟨u, _ | ⟨v, _ | ⟨w, ws⟩⟩⟩
    · simp
    · exact ⟨fun _ _ _ _ => ⟨0, by simp⟩, fun _ _ _ _ => ⟨0, by simp⟩⟩
    · have huv : treeEdge u v := List.IsChain.rel hch
      constructor
      · intro g g' h1 h2
        simp only [List.head?_cons, Option.some.injEq] at h1; subst h1
        simp only [List.getLast?_cons_cons, List.getLast?_singleton, Option.some.injEq] at h2; subst h2
        rcases huv with ⟨_, _, _, hcon⟩ | ⟨_, _, _, hcon⟩ <;> cases hcon
      · intro l l' h1 h2
        simp only [List.head?_cons, Option.some.injEq] at h1; subst h1
        simp only [List.getLast?_cons_cons, List.getLast?_singleton, Option.some.injEq] at h2; subst h2
        rcases huv with ⟨_, _, hcon, _⟩ | ⟨_, _, hcon, _⟩ <;> cases hcon
    · have huv : treeEdge u v := List.IsChain.rel hch
      have hvw : treeEdge v w := List.IsChain.rel (List.IsChain.tail hch)
      have hsub := ih (w :: ws).length (by simp at hlen ⊢; omega) (w :: ws) rfl
        (List.IsChain.tail (List.IsChain.tail hch))
      constructor
      · intro g g' h1 h2
        simp only [List.head?_cons, Option.some.injEq] at h1; subst h1
        rcases huv with ⟨_, _, _, hv⟩ | ⟨_, _, _, hcon⟩
        · subst hv
          rcases hvw with ⟨_, _, hcon, _⟩ | ⟨gw, _, hw, _⟩
          · cases hcon
          · subst hw
            rcases hsub.1 gw g' rfl (by simpa using h2) with ⟨m, hm⟩
            exact ⟨m + 1, by simp only [List.length_cons] at hm ⊢; omega⟩
        · cases hcon
      · intro l l' h1 h2
        simp only [List.head?_cons, Option.some.injEq] at h1; subst h1
        rcases huv with ⟨_, _, hcon, _⟩ | ⟨gv, _, hv, _⟩
        · cases hcon
        · subst hv
          rcases hvw with ⟨gv', iw, hgv', hw⟩ | ⟨_, _, _, hcon⟩
          · have hgeq : gv' = gv := (Sum.inl.inj hgv').symm; subst gv'
            subst hw
            rcases hsub.2 (lineOf iw gv) l' rfl (by simpa using h2) with ⟨m, hm⟩
            exact ⟨m + 1, by simp only [List.length_cons] at hm ⊢; omega⟩
          · cases hcon

/-- **Acyclicity of the center/generator-line tree**: no non-backtracking path of length ≥ 2
starts and ends at the same vertex. -/
theorem tree_acyclic_clean {k : ℕ} (hk : 2 ≤ k) : ∀ (L : List (TreeVert k)),
    L.IsChain treeEdge → IsNonBacktracking L → 2 ≤ L.length →
    L.head? ≠ L.getLast? := by
  intro L hch hnb hlen hsame
  rcases L with _ | ⟨v₀, _ | ⟨v₁, rest⟩⟩
  · simp at hlen
  · simp at hlen
  · cases v₀ with
    | inl g₀ =>
      have hodd := (treeEdge_chain_odd_of_same_side _ _ rfl hch).1 g₀ g₀ rfl hsame.symm
      rcases hodd with ⟨m, hm⟩
      have hm1 : 1 ≤ m := by simp at hlen hm; omega
      obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
      have he1 : treeEdge (Sum.inl g₀) v₁ := List.IsChain.rel hch
      rcases he1 with ⟨g₀', i₀, hg0', rfl⟩ | ⟨_, _, _, hcon⟩
      · have hg0eq : g₀' = g₀ := (Sum.inl.inj hg0').symm; subst g₀'
        rcases tree_acyclic_center hk m' (Sum.inl g₀ :: Sum.inr (lineOf i₀ g₀) :: rest)
            (by omega) hch hnb g₀ (lineOf i₀ g₀) rest rfl with ⟨g_end, hlast, hne_w, _⟩
        rw [hlast] at hsame
        have heq : g₀ = g_end := Sum.inl.inj (Option.some.inj hsame)
        rw [← heq, inv_mul_cancel, FreeGroup.toWord_one] at hne_w
        exact hne_w rfl
      · cases hcon
    | inr l₀ =>
      -- Rotate by 1 step: `v₁ :: rest ++ [v₁]`? Even simpler: `rest` starts with `v₂ = inr ...` or ends with `v_last = inr l₀`!
      -- `v₁ = inl g₁` is a center, and `rest` ends at `inr l₀`, so `rest = rest' ++ [inr l₀]`,
      -- and the predecessor `v_prev` of `inr l₀` in `L` is a center `inl g_prev`!
      -- Wait: `L` has odd length `2*(m'+1) + 1`, so `L = inr l₀ :: inl g₁ :: rest`,
      -- and `P := inl g₁ :: rest ++ [inl g₁]`? Only non-backtracking if `v_prev ≠ g₁`!
      -- Check: if `v_prev = g₁`, then `P_inner := inl g₁ :: rest.dropLast` starts and ends at `g₁`!
      -- If `v_prev ≠ g₁`, then `inl g₁ :: rest ++ [inl g₁]` is a non-backtracking cycle starting at `inl g₁`!
      have hodd := (treeEdge_chain_odd_of_same_side _ _ rfl hch).2 l₀ l₀ rfl hsame.symm
      rcases hodd with ⟨m, hm⟩
      have hm1 : 1 ≤ m := by simp at hlen hm; omega
      obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
      have he1 : treeEdge (Sum.inr l₀) v₁ := List.IsChain.rel hch
      rcases he1 with ⟨_, _, hcon, _⟩ | ⟨g₁, i₁, rfl, hl0⟩
      · cases hcon
      · -- Check whether `rest` has length `1` (`rest = [inr l₀]`) or `≥ 3` (`rest = inr l₁ :: ... ++ [inl g_prev, inr l₀]`).
        cases rest with
        | nil => simp at hm
        | cons v₂ rest' =>
          cases rest' with
          | nil =>
            -- `L = [inr l₀, inl g₁, inr l₀]` — contradicts `IsNonBacktracking` (`hnb.1`)!
            have hv2 : v₂ = Sum.inr l₀ := Option.some.inj (by simpa using hsame.symm)
            exact hnb.1 (by rw [hv2])
          | cons v₃ rest'' =>
            -- `L` has length ≥ 5 (`m' ≥ 1`). The second-to-last vertex of `L` is adjacent to `inr l₀`,
            -- so it's some center `inl g_last`!
            -- Take `P := Sum.inl g₁ :: v₂ :: v₃ :: rest'' ++ [Sum.inl g₁]` if `g_last ≠ g₁`,
            -- or `P := Sum.inl g₁ :: (v₂ :: v₃ :: rest'').dropLast` if `g_last = g₁`!
            have hrest_ne : (v₂ :: v₃ :: rest'') ≠ [] := by simp
            have hlast_eq : (v₂ :: v₃ :: rest'').getLast hrest_ne = Sum.inr l₀ := by
              have := List.getLast?_eq_some_getLast hrest_ne
              have h1 : (v₂ :: v₃ :: rest'').getLast? = some (Sum.inr l₀) := by simpa using hsame.symm
              rw [h1] at this; exact (Option.some.inj this).symm
            -- Express `v₂ :: v₃ :: rest'' = init ++ [v_prev, Sum.inr l₀]`!
            have hinit : ∃ (init : List (TreeVert k)) (v_prev : TreeVert k),
                v₂ :: v₃ :: rest'' = init ++ [v_prev, Sum.inr l₀] := by
              let M := (v₂ :: v₃ :: rest'').dropLast
              have hM_ne : M ≠ [] := by
                intro h0
                have := congrArg List.length h0
                simp [M] at this
              refine ⟨M.dropLast, M.getLast hM_ne, ?_⟩
              have h1 : M ++ [Sum.inr l₀] = v₂ :: v₃ :: rest'' := by
                rw [← hlast_eq]; exact List.dropLast_append_getLast hrest_ne
              have h2 : M.dropLast ++ [M.getLast hM_ne] = M := List.dropLast_append_getLast hM_ne
              calc v₂ :: v₃ :: rest'' = M ++ [Sum.inr l₀] := h1.symm
                _ = (M.dropLast ++ [M.getLast hM_ne]) ++ [Sum.inr l₀] := by rw [h2]
                _ = M.dropLast ++ [M.getLast hM_ne, Sum.inr l₀] := by rw [List.append_assoc]; rfl
            rcases hinit with ⟨init, v_prev, hinit_eq⟩
            have he2 : treeEdge (Sum.inl g₁) v₂ := List.IsChain.rel (List.IsChain.tail hch)
            rcases he2 with ⟨g₂, i₂, hg2, rfl⟩ | ⟨_, _, _, hcon⟩
            · have hg21 : g₁ = g₂ := Sum.inl.inj hg2
              subst hg21
              by_cases hprev : v_prev = Sum.inl g₁
              · subst hprev
                let P : List (TreeVert k) := Sum.inl g₁ :: (init ++ [Sum.inl g₁])
                have hP_pref : P <+: (Sum.inl g₁ :: Sum.inr (lineOf i₂ g₁) :: v₃ :: rest'') := by
                  refine ⟨[Sum.inr l₀], ?_⟩
                  dsimp [P]; rw [List.append_assoc]
                  exact congrArg (Sum.inl g₁ :: ·) hinit_eq.symm
                have hP_ch : P.IsChain treeEdge := by
                  rcases hP_pref with ⟨t, ht⟩
                  have := List.IsChain.tail hch
                  rw [← ht] at this
                  exact List.IsChain.left_of_append this
                have hP_nb : IsNonBacktracking P := by
                  have hnb_tail : IsNonBacktracking (Sum.inl g₁ :: Sum.inr (lineOf i₂ g₁) :: v₃ :: rest'') := hnb.2
                  rcases hP_pref with ⟨t, ht⟩
                  rw [← ht] at hnb_tail
                  have hnb_pref : ∀ (A B : List (TreeVert k)), IsNonBacktracking (A ++ B) → IsNonBacktracking A := by
                    intro A B; induction A with
                    | nil => intro _; trivial
                    | cons a as ih =>
                      cases as with
                      | nil => intro _; trivial
                      | cons b bs =>
                        cases bs with
                        | nil => intro _; trivial
                        | cons c cs =>
                          intro h; exact ⟨h.1, ih h.2⟩
                  exact hnb_pref P t hnb_tail
                have hP_len : P.length = 2 * m' + 1 := by
                  have h1 : (Sum.inl g₁ :: Sum.inr (lineOf i₂ g₁) :: v₃ :: rest'').length = P.length + 1 := by
                    dsimp [P]
                    have hlen_init := congrArg List.length hinit_eq
                    simp only [List.length_cons, List.length_append, List.length_singleton] at hlen_init ⊢
                    omega
                  simp at hm h1 ⊢; omega
                have hP_eq : ∃ restP, P = Sum.inl g₁ :: Sum.inr (lineOf i₂ g₁) :: restP := by
                  cases init with
                  | nil =>
                    simp only [List.nil_append, List.cons.injEq] at hinit_eq
                    exact absurd hinit_eq.1 (by simp)
                  | cons x xs =>
                    simp only [List.cons_append, List.cons.injEq] at hinit_eq
                    rcases hinit_eq with ⟨rfl, _⟩
                    exact ⟨xs ++ [Sum.inl g₁], rfl⟩
                rcases hP_eq with ⟨restP, hPeq⟩
                have hm'_pos : 1 ≤ m' := by
                  have : 3 ≤ P.length := by
                    rw [hPeq]; cases restP with
                    | nil =>
                      have h1 : P.length = 2 := by rw [hPeq]; simp
                      omega
                    | cons _ _ => simp
                  omega
                obtain ⟨m'', rfl⟩ : ∃ m'', m' = m'' + 1 := ⟨m' - 1, by omega⟩
                rcases tree_acyclic_center hk m'' P (by omega) hP_ch hP_nb g₁ (lineOf i₂ g₁) restP hPeq with
                  ⟨g_end, hlast, hne_w, _⟩
                have hPlast : P.getLast? = some (Sum.inl g₁) := by
                  dsimp [P]
                  rw [show Sum.inl g₁ :: (init ++ [Sum.inl g₁]) = (Sum.inl g₁ :: init) ++ [Sum.inl g₁] from rfl,
                    List.getLast?_concat]
                rw [hPlast] at hlast
                have heq : g₁ = g_end := Sum.inl.inj (Option.some.inj hlast)
                rw [← heq, inv_mul_cancel, FreeGroup.toWord_one] at hne_w
                exact hne_w rfl
              · let P : List (TreeVert k) := (Sum.inl g₁ :: Sum.inr (lineOf i₂ g₁) :: v₃ :: rest'') ++ [Sum.inl g₁]
                have hP_len : P.length = 2 * (m' + 1) + 1 := by simp [P] at hm ⊢; omega
                have hP_ch : P.IsChain treeEdge := by
                  rw [List.isChain_append]
                  refine ⟨List.IsChain.tail hch, List.isChain_singleton _, fun a ha b hb => ?_⟩
                  have ha' : a = Sum.inr l₀ := by
                    have : (Sum.inl g₁ :: Sum.inr (lineOf i₂ g₁) :: v₃ :: rest'').getLast? = some (Sum.inr l₀) := by
                      simpa using hsame.symm
                    rw [this] at ha; exact Option.some.inj (Option.mem_def.mp ha).symm
                  simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hb
                  subst ha'; subst hb
                  exact List.IsChain.rel hch
                have hP_nb : IsNonBacktracking P := by
                  have hnb_app : ∀ (A : List (TreeVert k)) (x y z : TreeVert k),
                      IsNonBacktracking (A ++ [x, y]) → x ≠ z → IsNonBacktracking (A ++ [x, y, z]) := by
                    intro A x y z
                    induction A with
                    | nil => intro _ hxz; exact ⟨hxz, trivial⟩
                    | cons a as ih =>
                      cases as with
                      | nil => intro h hxz; exact ⟨h.1, hxz, trivial⟩
                      | cons b bs =>
                        intro h hxz
                        cases bs with
                        | nil => exact ⟨h.1, ih h.2 hxz⟩
                        | cons c cs => exact ⟨h.1, ih h.2 hxz⟩
                  have hLtail : Sum.inl g₁ :: Sum.inr (lineOf i₂ g₁) :: v₃ :: rest'' =
                      (Sum.inl g₁ :: init) ++ [v_prev, Sum.inr l₀] := by
                    rw [List.cons_append, hinit_eq]
                  have hPeq2 : P = (Sum.inl g₁ :: init) ++ [v_prev, Sum.inr l₀, Sum.inl g₁] := by
                    change (Sum.inl g₁ :: Sum.inr (lineOf i₂ g₁) :: v₃ :: rest'') ++ [Sum.inl g₁] = _
                    rw [hLtail, List.append_assoc]; rfl
                  rw [hPeq2]
                  exact hnb_app (Sum.inl g₁ :: init) v_prev (Sum.inr l₀) (Sum.inl g₁)
                    (hLtail ▸ hnb.2) hprev
                rcases tree_acyclic_center hk m' P hP_len hP_ch hP_nb g₁ (lineOf i₂ g₁)
                    ((v₃ :: rest'') ++ [Sum.inl g₁]) rfl with ⟨g_end, hlast, hne_w, _⟩
                have hPlast : P.getLast? = some (Sum.inl g₁) := List.getLast?_concat
                rw [hPlast] at hlast
                have heq : g₁ = g_end := Sum.inl.inj (Option.some.inj hlast)
                rw [← heq, inv_mul_cancel, FreeGroup.toWord_one] at hne_w
                exact hne_w rfl
            · cases hcon

/-- Connectedness of the center/generator-line tree: every vertex has a `treeEdge`-chain to `Sum.inl 1`. -/
lemma tree_connected_to_one {k : ℕ} (v : TreeVert k) :
    ∃ P : List (TreeVert k), P.IsChain treeEdge ∧ P.head? = some v ∧ P.getLast? = some (Sum.inl 1) := by
  -- First prove for every center `g : FreeGen k` by induction on `g.toWord.length`.
  have hcenter : ∀ (n : ℕ) (g : FreeGen k), g.toWord.length = n →
      ∃ P : List (TreeVert k), P.IsChain treeEdge ∧ P.head? = some (Sum.inl g) ∧ P.getLast? = some (Sum.inl 1) := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro g hlen
      cases hw : g.toWord with
      | nil =>
        have hg1 : g = 1 := by rw [← FreeGroup.mk_toWord (x := g), hw]; rfl
        subst hg1
        exact ⟨[Sum.inl 1], List.isChain_singleton _, rfl, rfl⟩
      | cons p ps =>
        -- Drop the last letter of `g.toWord`!
        have hne : g.toWord ≠ [] := by rw [hw]; simp
        let last := g.toWord.getLast hne
        let pref := g.toWord.dropLast
        have hsplit : pref ++ [last] = g.toWord := List.dropLast_append_getLast hne
        have hpred_red : FreeGroup.IsReduced pref := by
          have := FreeGroup.isReduced_toWord (x := g)
          rw [← hsplit] at this
          exact List.IsChain.left_of_append this
        let g' : FreeGen k := FreeGroup.mk pref
        have hg'_len : g'.toWord.length < n := by
          rw [FreeGroup.toWord_mk, FreeGroup.IsReduced.reduce_eq hpred_red]
          have := congrArg List.length hsplit
          simp at this; omega
        rcases ih g'.toWord.length hg'_len g' rfl with ⟨P, hPch, hPhead, hPlast⟩
        -- `g` and `g'` lie on the SAME line `lineOf last.1 g`!
        have hsame_line : lineOf last.1 g' = lineOf last.1 g := by
          rw [lineOf_eq_iff]
          have hg_eq : g = g' * FreeGroup.mk [last] := by
            calc g = FreeGroup.mk g.toWord := FreeGroup.mk_toWord.symm
              _ = FreeGroup.mk (pref ++ [last]) := by rw [hsplit]
              _ = g' * FreeGroup.mk [last] := rfl
          rcases last with ⟨i, b⟩
          cases b with
          | true => exact ⟨1, by rw [hg_eq, zpow_one]; rfl⟩
          | false =>
            refine ⟨-1, ?_⟩
            rw [hg_eq, zpow_neg_one]
            have hinv : FreeGroup.mk [(i, false)] = (gen i)⁻¹ := by
              change FreeGroup.mk [(i, false)] = (FreeGroup.mk [(i, true)])⁻¹
              rw [FreeGroup.inv_mk]; rfl
            rw [hinv]
        refine ⟨Sum.inl g :: Sum.inr (lineOf last.1 g) :: P, ?_, rfl, ?_⟩
        · cases P with
          | nil => simp at hPhead
          | cons u us =>
            simp only [List.head?_cons, Option.some.injEq] at hPhead; subst hPhead
            exact List.IsChain.cons_cons (Or.inl ⟨g, last.1, rfl, rfl⟩)
              (List.IsChain.cons_cons (Or.inr ⟨g', last.1, rfl, congrArg Sum.inr hsame_line.symm⟩) hPch)
        · cases P with
          | nil => simp at hPhead
          | cons u us => simpa using hPlast
  cases v with
  | inl g => exact hcenter g.toWord.length g rfl
  | inr L =>
    rcases hcenter L.1.2.toWord.length L.1.2 rfl with ⟨P, hPch, hPhead, hPlast⟩
    have hline_eq : lineOf L.1.1 L.1.2 = L :=
      Subtype.ext (Prod.ext rfl (by dsimp [lineOf]; rw [L.2, FreeGroup.mk_toWord]))
    refine ⟨Sum.inr L :: P, ?_, rfl, ?_⟩
    · cases P with
      | nil => simp at hPhead
      | cons u us =>
        simp only [List.head?_cons, Option.some.injEq] at hPhead; subst hPhead
        exact List.IsChain.cons_cons (Or.inr ⟨L.1.2, L.1.1, rfl, congrArg Sum.inr hline_eq.symm⟩) hPch
    · cases P with
      | nil => simp at hPhead
      | cons u us => simpa using hPlast

/-- Any two vertices in `TreeVert k` are connected by a `treeEdge`-chain. -/
lemma tree_connected {k : ℕ} (u v : TreeVert k) :
    ∃ P : List (TreeVert k), P.IsChain treeEdge ∧ P.head? = some u ∧ P.getLast? = some v := by
  rcases tree_connected_to_one u with ⟨P₁, h1ch, h1h, h1l⟩
  rcases tree_connected_to_one v with ⟨P₂, h2ch, h2h, h2l⟩
  have hrev_ch : P₂.reverse.IsChain treeEdge := by
    rw [List.isChain_reverse]
    exact h2ch.imp fun _ _ h => h.symm
  cases h2rev : P₂.reverse with
  | nil =>
    have : P₂ = [] := List.reverse_eq_nil_iff.mp h2rev
    rw [this] at h2h; simp at h2h
  | cons a as =>
    have ha : a = Sum.inl 1 := by
      have : P₂.reverse.head? = P₂.getLast? := List.head?_reverse
      rw [h2rev, h2l] at this; exact Option.some.inj this
    subst ha
    refine ⟨P₁ ++ as, ?_, ?_, ?_⟩
    · cases as with
      | nil => simpa using h1ch
      | cons b bs =>
        rw [List.isChain_append]
        rw [h2rev] at hrev_ch
        refine ⟨h1ch, List.IsChain.tail hrev_ch, fun x hx y hy => ?_⟩
        rw [h1l] at hx; simp only [Option.mem_def, Option.some.injEq] at hx; subst hx
        simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hy; subst hy
        exact List.IsChain.rel hrev_ch
    · cases P₁ with
      | nil => simp at h1h
      | cons x xs => simpa using h1h
    · cases as with
      | nil =>
        have hP2 : P₂ = [Sum.inl 1] := by
          have := congrArg List.reverse h2rev; simpa using this
        rw [hP2] at h2h
        have hv1 : v = Sum.inl 1 := (Option.some.inj h2h).symm
        simpa [hv1] using h1l
      | cons b bs =>
        rw [List.getLast?_append_of_ne_nil _ (by simp)]
        have : P₂.reverse.getLast? = P₂.head? := List.getLast?_reverse
        rw [h2rev, h2h] at this
        simpa using this

/-- **Lemma 5 (General Subtree Bernoulli Criterion)**: Suppose `k ≥ 2`, `H ≤ F_k`, and `S` is an
`H`-invariant connected subtree of the center/generator-line tree containing a center, with at
least one incident line outside `S` at every center in `S`. Then `H` acts as a Bernoulli shift
on `(SignSpace k, mu hk)`. -/
theorem lemma5_subtree_bernoulli {k : ℕ} (hk : 2 ≤ k) (H : Subgroup (FreeGen k))
    (S : Set (TreeVert k))
    (hS_inv : ∀ h : H, ∀ v ∈ S, actVert h.1 v ∈ S)
    (hS_conn : ∀ u ∈ S, ∀ v ∈ S,
      ∃ P : List (TreeVert k), P.IsChain treeEdge ∧ P.head? = some u ∧ P.getLast? = some v ∧ ∀ w ∈ P, w ∈ S)
    (hS_center : ∃ g₀ : FreeGen k, Sum.inl g₀ ∈ S)
    (hS_child : ∀ g : FreeGen k, Sum.inl g ∈ S → ∃ i : Fin k, Sum.inr (lineOf i g) ∉ S) :
    IsBernoulliAction (H := H) (fun h x => shiftAct h.1 x) (mu hk) := by
  -- 1. Every vertex `v : TreeVert k` has a path to `S`.
  have hex_path : ∀ v : TreeVert k, ∃ d : ℕ, ∃ P : List (TreeVert k),
      P.length = d + 1 ∧ P.IsChain treeEdge ∧ P.head? = some v ∧ ∃ s ∈ S, P.getLast? = some s := by
    intro v
    rcases hS_center with ⟨g₀, hg₀⟩
    rcases tree_connected v (Sum.inl g₀) with ⟨P, hch, hh, hl⟩
    have hne : P ≠ [] := fun hn => by rw [hn] at hh; simp at hh
    exact ⟨P.length - 1, P, (Nat.sub_add_cancel (List.length_pos_of_ne_nil hne)).symm, hch, hh, Sum.inl g₀, hg₀, hl⟩
  let vertDist (v : TreeVert k) : ℕ := Nat.find (hex_path v)
  have hvertDist_spec : ∀ v, ∃ P : List (TreeVert k),
      P.length = vertDist v + 1 ∧ P.IsChain treeEdge ∧ P.head? = some v ∧ ∃ s ∈ S, P.getLast? = some s :=
    fun v => Nat.find_spec (hex_path v)
  have hvertDist_le : ∀ {v : TreeVert k} {P : List (TreeVert k)},
      P.IsChain treeEdge → P.head? = some v → (∃ s ∈ S, P.getLast? = some s) →
      vertDist v ≤ P.length - 1 := by
    intro v P hch hh hl
    have hne : P ≠ [] := fun hn => by rw [hn] at hh; simp at hh
    exact Nat.find_min' (hex_path v) ⟨P, (Nat.sub_add_cancel (List.length_pos_of_ne_nil hne)).symm, hch, hh, hl⟩
  have hvertDist_zero_iff : ∀ v, vertDist v = 0 ↔ v ∈ S := by
    intro v; constructor
    · intro h0
      rcases hvertDist_spec v with ⟨P, hlen, _, hh, s, hs, hl⟩
      rw [h0] at hlen
      cases P with
      | nil => simp at hlen
      | cons x xs =>
        cases xs with
        | nil =>
          simp only [List.head?_cons, Option.some.injEq] at hh
          simp only [List.getLast?_singleton, Option.some.injEq] at hl
          rw [← hh, hl]; exact hs
        | cons _ _ => simp at hlen
    · intro hv
      have hle := hvertDist_le (P := [v]) (List.isChain_singleton v) rfl ⟨v, hv, rfl⟩
      simp at hle; exact hle
  have hvertDist_inv : ∀ (h : H) (v : TreeVert k), vertDist (actVert h.1 v) = vertDist v := by
    have hle : ∀ (h : H) (v : TreeVert k), vertDist (actVert h.1 v) ≤ vertDist v := by
      intro h v
      rcases hvertDist_spec v with ⟨P, hlen, hch, hh, s, hs, hl⟩
      have hP' : (P.map (actVert h.1)).IsChain treeEdge :=
        List.isChain_map_of_isChain _ (fun _ _ he => treeEdge_actVert h.1 he) hch
      have hh' : (P.map (actVert h.1)).head? = some (actVert h.1 v) := by rw [List.head?_map, hh]; rfl
      have hl' : (P.map (actVert h.1)).getLast? = some (actVert h.1 s) := by rw [List.getLast?_map, hl]; rfl
      have := hvertDist_le hP' hh' ⟨actVert h.1 s, hS_inv h s hs, hl'⟩
      rw [List.length_map, hlen] at this; omega
    intro h v
    apply le_antisymm (hle h v)
    have := hle h⁻¹ (actVert h.1 v)
    rwa [← actVert_mul, show h⁻¹.1 * h.1 = 1 from inv_mul_cancel h.1, actVert_one] at this
  have hvertDist_edge : ∀ {u v : TreeVert k}, treeEdge u v → vertDist u ≤ vertDist v + 1 := by
    intro u v huv
    rcases hvertDist_spec v with ⟨P, hlen, hch, hh, s, hs, hl⟩
    cases P with
    | nil => simp at hlen
    | cons x xs =>
      simp only [List.head?_cons, Option.some.injEq] at hh; subst hh
      have hle := hvertDist_le (P := u :: x :: xs) (List.IsChain.cons_cons huv hch) rfl ⟨s, hs, by simpa using hl⟩
      simp only [List.length_cons] at hlen hle; omega
  -- Shortest path to `S` is non-backtracking and meets `S` ONLY at its last vertex!
  have hshortest_props : ∀ {v : TreeVert k} {P : List (TreeVert k)},
      P.length = vertDist v + 1 → P.IsChain treeEdge → P.head? = some v → (∃ s ∈ S, P.getLast? = some s) →
      IsNonBacktracking P ∧ (∀ w ∈ P.dropLast, w ∉ S) := by
    intro v P hlen hch hh hl
    constructor
    · -- If `P` backtracks (`a :: b :: a :: rest`), dropping `a :: b` gives a strictly shorter path to `S`!
      by_contra hbt
      have hcut : ∀ (L : List (TreeVert k)), L.IsChain treeEdge → ¬ IsNonBacktracking L →
          ∃ L' : List (TreeVert k), L'.length < L.length ∧ L'.IsChain treeEdge ∧
            L'.head? = L.head? ∧ L'.getLast? = L.getLast? := by
        intro L
        induction L with
        | nil => intro _ h; exact absurd trivial h
        | cons a as ih =>
          cases as with
          | nil => intro _ h; exact absurd trivial h
          | cons b bs =>
            cases bs with
            | nil => intro _ h; exact absurd trivial h
            | cons c cs =>
              intro hL hnb
              by_cases hac : a = c
              · subst hac
                refine ⟨a :: cs, by simp, List.IsChain.tail (List.IsChain.tail hL), rfl, by simp⟩
              · have hnot : ¬ IsNonBacktracking (b :: c :: cs) := fun hb => hnb ⟨hac, hb⟩
                rcases ih (List.IsChain.tail hL) hnot with ⟨L', hL'len, hL'ch, hL'h, hL'l⟩
                cases L' with
                | nil => simp at hL'h
                | cons y ys =>
                  simp only [List.head?_cons, Option.some.injEq] at hL'h; subst y
                  refine ⟨a :: b :: ys, by simp at hL'len ⊢; omega,
                    List.IsChain.cons_cons (List.IsChain.rel hL) hL'ch, rfl, by simpa using hL'l⟩
      rcases hcut P hch hbt with ⟨P', hP'len, hP'ch, hP'h, hP'l⟩
      have hP'ne : P' ≠ [] := fun hn => by rw [hn] at hP'h; rw [hh] at hP'h; simp at hP'h
      have hP'pos : 1 ≤ P'.length := List.length_pos_of_ne_nil hP'ne
      have := hvertDist_le hP'ch (hP'h.trans hh) (by rcases hl with ⟨s, hs, hsl⟩; exact ⟨s, hs, hP'l.trans hsl⟩)
      omega
    · -- No vertex of `P.dropLast` lies in `S` (else prefix up to that vertex is strictly shorter!).
      intro w hw hwS
      rcases List.append_of_mem hw with ⟨A, B, hAB⟩
      have hP_ne : P ≠ [] := fun hn => by rw [hn] at hlen; simp at hlen
      have hP_eq : P = A ++ [w] ++ (B ++ [P.getLast hP_ne]) := by
        have h1 := List.dropLast_append_getLast hP_ne
        rw [hAB] at h1; simpa [List.append_assoc] using h1.symm
      have hpref_ch : (A ++ [w]).IsChain treeEdge := by
        rw [hP_eq] at hch; exact List.IsChain.left_of_append hch
      have hpref_h : (A ++ [w]).head? = some v := by
        rw [hP_eq] at hh
        cases A with
        | nil => simpa using hh
        | cons x xs => simpa using hh
      have hle := hvertDist_le hpref_ch hpref_h ⟨w, hwS, by simp⟩
      have hlen_lt : (A ++ [w]).length < P.length := by rw [hP_eq]; simp
      have hlen_pos : 1 ≤ (A ++ [w]).length := by simp
      omega
  -- **Key tree separation lemma**: if `v ∉ S` and `w₀ ≠ w₁` are two distinct neighbors of `v`,
  -- they CANNOT both have paths to `S` avoiding `v`!
  have hno_two_avoiding : ∀ {v w₀ w₁ : TreeVert k}, v ∉ S →
      treeEdge v w₀ → treeEdge v w₁ → w₀ ≠ w₁ →
      ∀ {P₀ P₁ : List (TreeVert k)},
        P₀.IsChain treeEdge → P₀.head? = some w₀ → (∃ s ∈ S, P₀.getLast? = some s) → v ∉ P₀ →
        P₁.IsChain treeEdge → P₁.head? = some w₁ → (∃ s ∈ S, P₁.getLast? = some s) → v ∉ P₁ →
        False := by
    intro v w₀ w₁ hvS hw0_edge hw1_edge hne P₀ P₁ h0ch h0h ⟨s₀, hs₀, h0l⟩ hv_not_P0
      h1ch h1h ⟨s₁, hs₁, h1l⟩ hv_not_P1
    rcases hS_conn s₀ hs₀ s₁ hs₁ with ⟨Q, hQch, hQh, hQl, hQS⟩
    have hv_not_Q : v ∉ Q := fun h => hvS (hQS v h)
    have hex_walk : ∃ d : ℕ, ∃ R : List (TreeVert k), R.length = d + 1 ∧ R.IsChain treeEdge ∧
        R.head? = some w₀ ∧ R.getLast? = some w₁ ∧ v ∉ R := by
      cases hQcons : Q with
      | nil => rw [hQcons] at hQh; simp at hQh
      | cons q0 qs =>
        rw [hQcons] at hQh; simp only [List.head?_cons, Option.some.injEq] at hQh; subst hQh
        have hP0Q_ch : (P₀ ++ qs).IsChain treeEdge := by
          cases qs with
          | nil => simpa using h0ch
          | cons q1 qs' =>
            rw [List.isChain_append]
            rw [hQcons] at hQch
            refine ⟨h0ch, List.IsChain.tail hQch, fun a ha b hb => ?_⟩
            rw [h0l] at ha; simp only [Option.mem_def, Option.some.injEq] at ha; subst ha
            simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hb; subst hb
            exact List.IsChain.rel hQch
        have hP0Q_last : (P₀ ++ qs).getLast? = some s₁ := by
          cases qs with
          | nil =>
            rw [hQcons] at hQl; simp only [List.getLast?_singleton, Option.some.injEq] at hQl
            simpa [hQl] using h0l
          | cons q1 qs' =>
            rw [List.getLast?_append_of_ne_nil _ (by simp)]
            rw [hQcons] at hQl; simpa using hQl
        have hP1rev_ch : P₁.reverse.IsChain treeEdge := by
          rw [List.isChain_reverse]; exact h1ch.imp fun _ _ h => h.symm
        cases hP1r : P₁.reverse with
        | nil =>
          have : P₁ = [] := List.reverse_eq_nil_iff.mp hP1r
          rw [this] at h1h; simp at h1h
        | cons r0 rs =>
          have hr0 : r0 = s₁ := by
            have := List.head?_reverse (l := P₁); rw [hP1r, h1l] at this; exact Option.some.inj this
          subst r0
          let W := (P₀ ++ qs) ++ rs
          have hW_ch : W.IsChain treeEdge := by
            cases rs with
            | nil => simpa [W] using hP0Q_ch
            | cons r1 rs' =>
              dsimp [W]; rw [List.isChain_append]
              rw [hP1r] at hP1rev_ch
              refine ⟨hP0Q_ch, List.IsChain.tail hP1rev_ch, fun a ha b hb => ?_⟩
              rw [hP0Q_last] at ha; simp only [Option.mem_def, Option.some.injEq] at ha; subst ha
              simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hb; subst hb
              exact List.IsChain.rel hP1rev_ch
          have hW_h : W.head? = some w₀ := by
            cases P₀ with
            | nil => simp at h0h
            | cons x xs => simpa [W] using h0h
          have hW_l : W.getLast? = some w₁ := by
            cases rs with
            | nil =>
              have hP1_sing : P₁ = [s₁] := by
                have := congrArg List.reverse hP1r; simpa using this
              rw [hP1_sing] at h1h
              have hw1s : w₁ = s₁ := (Option.some.inj h1h).symm
              simpa [W, hw1s] using hP0Q_last
            | cons r1 rs' =>
              dsimp [W]; rw [List.getLast?_append_of_ne_nil _ (by simp)]
              have := List.getLast?_reverse (l := P₁); rw [hP1r, h1h] at this; simpa using this
          have hv_not_W : v ∉ W := by
            intro hvW
            simp only [W, List.mem_append] at hvW
            rcases hvW with (h | h) | h
            · exact hv_not_P0 h
            · exact hv_not_Q (by rw [hQcons]; exact List.mem_cons_of_mem _ h)
            · exact hv_not_P1 (List.mem_reverse.mp (by rw [hP1r]; exact List.mem_cons_of_mem _ h))
          have hW_ne : W ≠ [] := fun hn => by rw [hn] at hW_h; simp at hW_h
          exact ⟨W.length - 1, W, (Nat.sub_add_cancel (List.length_pos_of_ne_nil hW_ne)).symm,
            hW_ch, hW_h, hW_l, hv_not_W⟩
    rcases Nat.find_spec hex_walk with ⟨R, hRlen, hRch, hRh, hRl, hv_not_R⟩
    have hR_nb : IsNonBacktracking R := by
      by_contra hbt
      have hcut : ∀ (L : List (TreeVert k)), L.IsChain treeEdge → ¬ IsNonBacktracking L →
          ∃ L' : List (TreeVert k), L'.length < L.length ∧ L'.IsChain treeEdge ∧
            L'.head? = L.head? ∧ L'.getLast? = L.getLast? ∧ ∀ z ∈ L', z ∈ L := by
        intro L; induction L with
        | nil => intro _ h; exact absurd trivial h
        | cons a as ih =>
          cases as with
          | nil => intro _ h; exact absurd trivial h
          | cons b bs =>
            cases bs with
            | nil => intro _ h; exact absurd trivial h
            | cons c cs =>
              intro hL hnb
              by_cases hac : a = c
              · subst hac
                exact ⟨a :: cs, by simp, List.IsChain.tail (List.IsChain.tail hL), rfl, by simp,
                  fun z hz => by simp at hz ⊢; tauto⟩
              · rcases ih (List.IsChain.tail hL) (fun hb => hnb ⟨hac, hb⟩) with ⟨L', h1, h2, h3, h4, h5⟩
                cases L' with
                | nil => simp at h3
                | cons y ys =>
                  simp only [List.head?_cons, Option.some.injEq] at h3; subst y
                  exact ⟨a :: b :: ys, by simp at h1 ⊢; omega,
                    List.IsChain.cons_cons (List.IsChain.rel hL) h2, rfl, by simpa using h4,
                    fun z hz => by
                      simp only [List.mem_cons] at hz ⊢
                      rcases hz with rfl | rfl | hys
                      · left; rfl
                      · right; left; rfl
                      · have hmem := h5 z (by simp [hys])
                        simp only [List.mem_cons] at hmem
                        tauto⟩
      rcases hcut R hRch hbt with ⟨R', h1, h2, h3, h4, h5⟩
      have hR'ne : R' ≠ [] := fun hn => by rw [hn] at h3; rw [hRh] at h3; simp at h3
      have hR'pos : 1 ≤ R'.length := List.length_pos_of_ne_nil hR'ne
      have hmin := Nat.find_min' hex_walk ⟨R', (Nat.sub_add_cancel hR'pos).symm,
        h2, h3.trans hRh, h4.trans hRl, fun hv => hv_not_R (h5 v hv)⟩
      omega
    let C := (v :: R) ++ [v]
    have hC_ch : C.IsChain treeEdge := by
      have hvR_ch : (v :: R).IsChain treeEdge := by
        cases R with
        | nil => simp at hRh
        | cons r0 rs =>
          simp only [List.head?_cons, Option.some.injEq] at hRh; subst hRh
          exact List.IsChain.cons_cons hw0_edge hRch
      rw [List.isChain_append]
      refine ⟨hvR_ch, List.isChain_singleton v, fun a ha b hb => ?_⟩
      have ha' : a = w₁ := by
        cases R with
        | nil => simp at hRh
        | cons r0 rs =>
          have : (v :: r0 :: rs).getLast? = (r0 :: rs).getLast? := rfl
          rw [this, hRl] at ha; exact Option.some.inj (Option.mem_def.mp ha).symm
      simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hb
      subst ha'; subst hb
      exact hw1_edge.symm
    have hC_nb : IsNonBacktracking C := by
      have happ_nb : ∀ (L : List (TreeVert k)) (x : TreeVert k),
          IsNonBacktracking L → x ∉ L → IsNonBacktracking (L ++ [x]) := by
        intro L x; induction L with
        | nil => intro _ _; trivial
        | cons a as ih =>
          cases as with
          | nil => intro _ _; trivial
          | cons b bs =>
            cases bs with
            | nil => intro _ hx; exact ⟨fun heq => hx (by simp [heq]), trivial⟩
            | cons c cs => intro hL hx; exact ⟨hL.1, ih hL.2 (fun h => hx (List.mem_cons_of_mem a h))⟩
      have h1 : IsNonBacktracking (R ++ [v]) := happ_nb R v hR_nb hv_not_R
      cases R with
      | nil => simp at hRh
      | cons r0 rs =>
        cases rs with
        | nil =>
          simp only [List.head?_cons, Option.some.injEq] at hRh
          simp only [List.getLast?_singleton, Option.some.injEq] at hRl
          exact absurd (hRh.symm.trans hRl) hne
        | cons r1 rs' =>
          dsimp [C]
          exact ⟨fun heq => hv_not_R (by simp [heq]), h1⟩
    have hC_len : 2 ≤ C.length := by simp [C]
    exact tree_acyclic_clean hk C hC_ch hC_nb hC_len (by
      have hl : C.getLast? = some v := List.getLast?_concat
      rw [hl]; rfl)
  -- Helper: along a shortest path `Q` from `u` to `S`, every non-initial vertex has strictly smaller `vertDist`!
  have hdist_avoid : ∀ {u v : TreeVert k} {Q : List (TreeVert k)},
      Q.length = vertDist u + 1 → Q.IsChain treeEdge → Q.head? = some u → (∃ s ∈ S, Q.getLast? = some s) →
      u ≠ v → vertDist u ≤ vertDist v → v ∉ Q := by
    intro u v Q hQlen hQch hQh hQl huv hle hvQ
    rcases List.append_of_mem hvQ with ⟨A, B, rfl⟩
    have hA_ne : A ≠ [] := by
      intro h0; subst h0; simp only [List.nil_append, List.head?_cons, Option.some.injEq] at hQh
      exact huv hQh.symm
    have htail_ch : (v :: B).IsChain treeEdge := List.IsChain.right_of_append hQch
    have htail_l : ∃ s ∈ S, (v :: B).getLast? = some s := by
      rcases hQl with ⟨s, hs, hsl⟩
      exact ⟨s, hs, by rw [List.getLast?_append_of_ne_nil _ (by simp)] at hsl; exact hsl⟩
    have hlt := hvertDist_le htail_ch rfl htail_l
    have hAlen : 1 ≤ A.length := List.length_pos_of_ne_nil hA_ne
    simp only [List.length_append, List.length_cons] at hQlen hlt; omega
  -- Corollary 1: Every `v ∉ S` has a UNIQUE neighbor `w` with `vertDist w ≤ vertDist v` (and it has `vertDist w = vertDist v - 1`)!
  have huniq_parent : ∀ v : TreeVert k, v ∉ S →
      ∃! w : TreeVert k, treeEdge v w ∧ vertDist w ≤ vertDist v := by
    intro v hvS
    have hvd_pos : 0 < vertDist v := Nat.pos_of_ne_zero (fun h0 => hvS ((hvertDist_zero_iff v).mp h0))
    rcases hvertDist_spec v with ⟨P, hPlen, hPch, hPh, s, hs, hPl⟩
    rcases P with _ | ⟨x, _ | ⟨w₀, ws⟩⟩
    · simp at hPlen
    · simp at hPlen; omega
    · simp only [List.head?_cons, Option.some.injEq] at hPh; subst x
      have hw0_edge : treeEdge v w₀ := List.IsChain.rel hPch
      have hw0_lt : vertDist w₀ < vertDist v := by
        have hle := hvertDist_le (P := w₀ :: ws) (List.IsChain.tail hPch) rfl ⟨s, hs, by simpa using hPl⟩
        simp only [List.length_cons] at hPlen hle; omega
      refine ⟨w₀, ⟨hw0_edge, hw0_lt.le⟩, fun w₁ ⟨hw1_edge, hw1_le⟩ => ?_⟩
      by_contra hne
      have hw0_ne : w₀ ≠ v := fun h => by rw [h] at hw0_lt; exact lt_irrefl _ hw0_lt
      have hw1_ne : w₁ ≠ v := fun h => by
        subst h
        rcases hw1_edge with ⟨_, _, h1, h2⟩ | ⟨_, _, h1, h2⟩ <;> (rw [h1] at h2; cases h2)
      rcases hvertDist_spec w₀ with ⟨P₀, h0len, h0ch, h0h, h0l⟩
      rcases hvertDist_spec w₁ with ⟨P₁, h1len, h1ch, h1h, h1l⟩
      exact hno_two_avoiding hvS hw0_edge hw1_edge (Ne.symm hne)
        h0ch h0h h0l (hdist_avoid h0len h0ch h0h h0l hw0_ne hw0_lt.le)
        h1ch h1h h1l (hdist_avoid h1len h1ch h1h h1l hw1_ne hw1_le)
  -- Corollary 2: For any edge `treeEdge u v` with `v ∉ S` and `vertDist u < vertDist v`, `u` is the UNIQUE parent of `v`,
  -- and `vertDist u + 1 = vertDist v`!
  have hvertDist_parent_eq : ∀ {v w : TreeVert k}, v ∉ S → treeEdge v w → vertDist w ≤ vertDist v →
      vertDist w + 1 = vertDist v := by
    intro v w hvS hvw hle
    have hvd_pos : 0 < vertDist v := Nat.pos_of_ne_zero (fun h0 => hvS ((hvertDist_zero_iff v).mp h0))
    rcases hvertDist_spec v with ⟨P, hPlen, hPch, hPh, s, hs, hPl⟩
    rcases P with _ | ⟨x, _ | ⟨w₀, ws⟩⟩
    · simp at hPlen
    · simp at hPlen; omega
    · simp only [List.head?_cons, Option.some.injEq] at hPh; subst x
      have hw0_edge : treeEdge v w₀ := List.IsChain.rel hPch
      have hw0_lt : vertDist w₀ + 1 ≤ vertDist v := by
        have h := hvertDist_le (P := w₀ :: ws) (List.IsChain.tail hPch) rfl ⟨s, hs, by simpa using hPl⟩
        simp only [List.length_cons] at hPlen h; omega
      have hweq : w = w₀ := (huniq_parent v hvS).unique ⟨hvw, hle⟩ ⟨hw0_edge, by omega⟩
      subst hweq
      have hge := hvertDist_edge hw0_edge
      omega
  -- 2. Designate `child g := least color i : Fin k` with `Sum.inr (lineOf i g) ∉ S ∧ vertDist (Sum.inl g) < vertDist (Sum.inr (lineOf i g))`!
  have hex_child : ∀ g : FreeGen k, ∃ i : Fin k,
      Sum.inr (lineOf i g) ∉ S ∧ vertDist (Sum.inl g) < vertDist (Sum.inr (lineOf i g)) := by
    intro g
    by_cases hgS : Sum.inl g ∈ S
    · rcases hS_child g hgS with ⟨i, hi⟩
      refine ⟨i, hi, ?_⟩
      rw [(hvertDist_zero_iff (Sum.inl g)).mpr hgS]
      exact Nat.pos_of_ne_zero (fun h0 => hi ((hvertDist_zero_iff _).mp h0))
    · rcases (huniq_parent (Sum.inl g) hgS).exists with ⟨w_p, hw_edge, hw_le⟩
      rcases hw_edge with ⟨g', ip, hg', rfl⟩ | ⟨_, _, _, hcon⟩
      · have hg'eq : g' = g := (Sum.inl.inj hg').symm; subst g'
        have hex_ne : ∃ i : Fin k, i ≠ ip := by
          by_cases h0 : (⟨0, by omega⟩ : Fin k) = ip
          · exact ⟨⟨1, by omega⟩, fun h => by have := congrArg Fin.val (h.trans h0.symm); dsimp at this; omega⟩
          · exact ⟨⟨0, by omega⟩, h0⟩
        rcases hex_ne with ⟨i, hi⟩
        have hne_w : (Sum.inr (lineOf i g) : TreeVert k) ≠ Sum.inr (lineOf ip g) := fun h =>
          hi (congrArg (fun L : GenLine k => L.1.1) (Sum.inr.inj h))
        have hgt : vertDist (Sum.inl g) < vertDist (Sum.inr (lineOf i g)) := by
          by_contra hle; push Not at hle
          exact hne_w ((huniq_parent (Sum.inl g) hgS).unique
            ⟨Or.inl ⟨g, i, rfl, rfl⟩, hle⟩ ⟨Or.inl ⟨g, ip, rfl, rfl⟩, hw_le⟩)
        refine ⟨i, fun h => ?_, hgt⟩
        rw [(hvertDist_zero_iff _).mpr h] at hgt; omega
      · cases hcon
  let isChildCol (g : FreeGen k) (i : Fin k) : Prop :=
    Sum.inr (lineOf i g) ∉ S ∧ vertDist (Sum.inl g) < vertDist (Sum.inr (lineOf i g))
  have hisChildCol_inv : ∀ (h : H) (g : FreeGen k) (i : Fin k),
      isChildCol (h.1 * g) i ↔ isChildCol g i := by
    intro h g i
    unfold isChildCol
    have hact_L : actVert h.1 (Sum.inr (lineOf i g)) = Sum.inr (lineOf i (h.1 * g)) := actVert_inr_lineOf h.1 g i
    have hact_g : actVert h.1 (Sum.inl g) = Sum.inl (h.1 * g) := rfl
    have hS_iff : Sum.inr (lineOf i (h.1 * g)) ∈ S ↔ Sum.inr (lineOf i g) ∈ S := by
      constructor
      · intro hmem
        have := hS_inv h⁻¹ _ hmem
        rwa [← hact_L, ← actVert_mul, show h⁻¹.1 * h.1 = 1 from inv_mul_cancel h.1, actVert_one] at this
      · intro hmem; rw [← hact_L]; exact hS_inv h _ hmem
    rw [hS_iff, ← hact_L, ← hact_g, hvertDist_inv h, hvertDist_inv h]
  have hex_nat : ∀ g : FreeGen k, ∃ n : ℕ, ∃ hn : n < k, isChildCol g ⟨n, hn⟩ := fun g => by
    rcases hex_child g with ⟨i, hi⟩; exact ⟨i.1, i.2, hi⟩
  let childFn (g : FreeGen k) : Fin k := ⟨Nat.find (hex_nat g), (Nat.find_spec (hex_nat g)).1⟩
  have hchild_spec : ∀ g : FreeGen k, isChildCol g (childFn g) := fun g => (Nat.find_spec (hex_nat g)).2
  have hchild_inv : ∀ (h : H) (g : FreeGen k), childFn (h.1 * g) = childFn g := by
    intro h g
    apply Fin.ext
    dsimp [childFn]
    exact Nat.find_congr' (by simp [hisChildCol_inv h g])
  -- 3. Assemble `EquivariantTreeData hk H`!
  let T : EquivariantTreeData hk H :=
    { dist := fun g => vertDist (Sum.inl g)
      child := childFn
      dist_inv := fun h g => hvertDist_inv h (Sum.inl g)
      child_inv := hchild_inv
      omit_inj := fun g₁ n₁ g₂ n₂ heq => by
        have hc : childFn g₁ = childFn g₂ := congrArg Prod.fst heq
        have hmul : g₁ * (gen (childFn g₁)) ^ (n₁ : ℤ) = g₂ * (gen (childFn g₂)) ^ (n₂ : ℤ) :=
          congrArg Prod.snd heq
        rw [← hc] at hmul
        set i := childFn g₁
        -- Both `g₁` and `g₂` lie on the SAME line `L := lineOf i g₁ = lineOf i g₂`!
        have hsame_L : lineOf i g₁ = lineOf i g₂ := by
          rw [← lineOf_mul_gen_zpow i g₁ (n₁ : ℤ), hmul, lineOf_mul_gen_zpow]
        have h1 := hchild_spec g₁
        have h2 := hchild_spec g₂
        rw [← hc] at h2
        -- Both `Sum.inl g₁` and `Sum.inl g₂` are parents of `Sum.inr (lineOf i g₁) ∉ S`!
        have hgeq : Sum.inl g₁ = Sum.inl g₂ :=
          (huniq_parent (Sum.inr (lineOf i g₁)) h1.1).unique
            ⟨Or.inr ⟨g₁, i, rfl, rfl⟩, h1.2.le⟩
            ⟨Or.inr ⟨g₂, i, rfl, congrArg Sum.inr hsame_L⟩, by rw [hsame_L]; exact h2.2.le⟩
        have hg : g₁ = g₂ := Sum.inl.inj hgeq
        subst hg
        have hpow : (gen i) ^ (n₁ : ℤ) = (gen i) ^ (n₂ : ℤ) := mul_left_cancel hmul
        have hne1 : gen i ≠ (1 : FreeGen k) := fun h => by
          have := congrArg FreeGroup.toWord h; simp [gen, FreeGroup.toWord_of, FreeGroup.toWord_one] at this
        have hn : (n₁ : ℤ) = (n₂ : ℤ) := freeGen_zpow_injective hne1 hpow
        exact ⟨rfl, PNat.eq (Int.ofNat.inj hn)⟩
      desc := fun g n j hj g' m' heq => by
        have hjc : j = childFn g' := congrArg Prod.fst heq
        have hmul : g * (gen j) ^ (n : ℤ) = g' * (gen (childFn g')) ^ (m' : ℤ) := congrArg Prod.snd heq
        rw [← hjc] at hmul
        have hsame_L : lineOf j g = lineOf j g' := by
          rw [← lineOf_mul_gen_zpow j g (n : ℤ), hmul, lineOf_mul_gen_zpow]
        have h' := hchild_spec g'
        rw [← hjc] at h'
        have hne_gg' : g ≠ g' := fun h => hj (h ▸ hjc)
        have hlt_Lg : vertDist (Sum.inr (lineOf j g)) < vertDist (Sum.inl g) := by
          by_contra hle; push Not at hle
          have hsame := (huniq_parent (Sum.inr (lineOf j g)) (hsame_L ▸ h'.1)).unique
            ⟨Or.inr ⟨g, j, rfl, rfl⟩, hle⟩
            ⟨Or.inr ⟨g', j, rfl, congrArg Sum.inr hsame_L⟩, by rw [hsame_L]; exact h'.2.le⟩
          exact hne_gg' (Sum.inl.inj hsame)
        have hlt_g'L : vertDist (Sum.inl g') < vertDist (Sum.inr (lineOf j g)) := by
          rw [hsame_L]; exact h'.2
        exact lt_trans hlt_g'L hlt_Lg }
  exact T.isBernoulliAction_of_treeData

/-! ### Part 6: Proposition 6 (Part 2) — Every Nonidentity Element is Bernoulli for `k ≥ 3` -/

/-- Rotate a cyclically reduced word with at least two distinct colors so its first and last
letters have distinct colors (combining end powers cyclically). -/
lemma exists_conj_alternating_ends {k : ℕ} {g : FreeGen k} (hg : g ≠ 1) :
    (∃ (u : FreeGen k) (i : Fin k) (d : ℤ), d ≠ 0 ∧ u * (gen i) ^ d * u⁻¹ = g) ∨
    (∃ (u w : FreeGen k), u * w * u⁻¹ = g ∧ w.toWord ≠ [] ∧
      ∀ a ∈ w.toWord.head?, ∀ b ∈ w.toWord.getLast?, a.1 ≠ b.1) := by
  let L := FreeGroup.reduceCyclically g.toWord
  let c : FreeGen k := FreeGroup.mk L
  let u₀ : FreeGen k := FreeGroup.mk (FreeGroup.reduceCyclically.conjugator g.toWord)
  have hconj0 : u₀ * c * u₀⁻¹ = g := by
    have h := FreeGroup.reduceCyclically.conj_conjugator_reduceCyclically g.toWord
    have hmk : FreeGroup.mk (FreeGroup.reduceCyclically.conjugator g.toWord ++ L ++
        FreeGroup.invRev (FreeGroup.reduceCyclically.conjugator g.toWord)) = g := by
      rw [h, FreeGroup.mk_toWord]
    dsimp [u₀, c]; exact hmk
  have hcr : FreeGroup.IsCyclicallyReduced L :=
    FreeGroup.reduceCyclically.isCyclicallyReduced FreeGroup.isReduced_toWord
  have hL_ne : L ≠ [] := fun hnil => hg (by
    rw [← hconj0]; dsimp [c]; rw [hnil, show FreeGroup.mk ([] : List (Fin k × Bool)) = 1 from rfl,
      mul_one, mul_inv_cancel])
  have hc_tw : c.toWord = L := by
    dsimp [c]; exact FreeGroup.IsReduced.reduce_eq hcr.isReduced
  cases hL : L with
  | nil => exact absurd hL hL_ne
  | cons a₀ as =>
    by_cases hall : ∀ p ∈ a₀ :: as, p.1 = a₀.1
    · left
      have hmk_pow : ∀ M : List (Fin k × Bool), (∀ p ∈ M, p.1 = a₀.1) →
          ∃ d : ℤ, FreeGroup.mk M = (gen a₀.1) ^ d := by
        intro M hM; induction M with
        | nil => exact ⟨0, by simp [FreeGroup.one_eq_mk]⟩
        | cons p ps ih =>
          rcases ih (fun q hq => hM q (by simp [hq])) with ⟨d, hd⟩
          rcases p with ⟨col, b⟩
          have hc : col = a₀.1 := hM (col, b) (by simp); subst hc
          have hcons : FreeGroup.mk ((a₀.1, b) :: ps) = FreeGroup.mk [(a₀.1, b)] * FreeGroup.mk ps := rfl
          rw [hcons, hd]
          cases b with
          | true => exact ⟨1 + d, by rw [zpow_add, zpow_one]; rfl⟩
          | false =>
            refine ⟨-1 + d, ?_⟩
            rw [zpow_add, zpow_neg_one]
            have hinv : FreeGroup.mk [(a₀.1, false)] = (gen a₀.1)⁻¹ := by
              change FreeGroup.mk [(a₀.1, false)] = (FreeGroup.mk [(a₀.1, true)])⁻¹
              rw [FreeGroup.inv_mk]; rfl
            rw [hinv]
      rcases hmk_pow (a₀ :: as) hall with ⟨d, hd⟩
      have hd_ne : d ≠ 0 := by
        intro hd0; subst hd0; rw [zpow_zero] at hd
        apply hg; rw [← hconj0]; dsimp [c]; rw [hL, hd, mul_one, mul_inv_cancel]
      exact ⟨u₀, a₀.1, d, hd_ne, by rw [← hd, ← hL]; exact hconj0⟩
    · -- At least two distinct colors! Rotate trailing run of color `a₀.1` to the front!
      right
      let trail := ((a₀ :: as).reverse.takeWhile (fun p => p.1 == a₀.1)).reverse
      let base := dropTrailingColor a₀.1 (a₀ :: as)
      have hsplit : base ++ trail = a₀ :: as := by
        dsimp [base, trail, dropTrailingColor]
        rw [← List.reverse_append, List.takeWhile_append_dropWhile, List.reverse_reverse]
      have hbase_ne : base ≠ [] := by
        intro hnil
        rw [hnil, List.nil_append] at hsplit
        apply hall
        intro p hp
        rw [← hsplit] at hp
        exact beq_iff_eq.mp (mem_takeWhile_prop (p := fun q : Fin k × Bool => q.1 == a₀.1) (by simpa [trail] using hp))
      have hbase_last : ∀ b ∈ base.getLast?, b.1 ≠ a₀.1 := by
        intro b hb
        dsimp [base, dropTrailingColor] at hb
        rw [List.getLast?_reverse] at hb
        have hf := List.head?_dropWhile_not (p := fun q : Fin k × Bool => q.1 == a₀.1) (l := (a₀ :: as).reverse)
        rw [Option.mem_def.mp hb] at hf; simpa using hf
      have htrail_col : ∀ p ∈ trail, p.1 = a₀.1 := fun p hp =>
        beq_iff_eq.mp (mem_takeWhile_prop (p := fun q : Fin k × Bool => q.1 == a₀.1) (by simpa [trail] using hp))
      have hbase_head : base.head? = some a₀ := by
        cases hb : base with
        | nil => exact absurd hb hbase_ne
        | cons x xs =>
          rw [hb, List.cons_append] at hsplit
          have hx : x = a₀ := (List.cons.inj hsplit).1
          rw [hx]; rfl
      -- Since `a₀ :: as` is cyclically reduced, `trail ++ base` is STILL reduced!
      have htb_red : FreeGroup.IsReduced (trail ++ base) := by
        have hred_L : FreeGroup.IsReduced (base ++ trail) := by rw [hsplit, ← hL]; exact hcr.isReduced
        rw [FreeGroup.IsReduced, List.isChain_append]
        refine ⟨List.IsChain.right_of_append hred_L, List.IsChain.left_of_append hred_L, fun a ha b hb => ?_⟩
        -- `a` is the last element of `trail` (hence last element of `a₀ :: as` = `L`), `b = a₀` is the head of `L`!
        have hb' : b = a₀ := (Option.some.inj (hbase_head.symm.trans (Option.mem_def.mp hb))).symm
        subst b
        have htrail_ne : trail ≠ [] := fun h0 => by rw [h0] at ha; simp at ha
        have ha_last : a ∈ L.getLast? := by
          rw [hL, ← hsplit, List.getLast?_append_of_ne_nil _ htrail_ne]; exact ha
        have hb_head : a₀ ∈ L.head? := by rw [hL]; rfl
        exact hcr.2 a ha_last a₀ hb_head
      let w : FreeGen k := FreeGroup.mk (trail ++ base)
      let r : FreeGen k := FreeGroup.mk trail
      have hw_tw : w.toWord = trail ++ base := by
        dsimp [w]; exact FreeGroup.IsReduced.reduce_eq htb_red
      have hcw : r⁻¹ * w * r = c := by
        have hc_eq : c = FreeGroup.mk base * r := by
          dsimp [c, r]; rw [hL, ← hsplit]
        have hw_eq : w = r * FreeGroup.mk base := rfl
        rw [hw_eq, hc_eq]; group
      refine ⟨u₀ * r⁻¹, w, ?_, by rw [hw_tw]; simp [hbase_ne], ?_⟩
      · calc (u₀ * r⁻¹) * w * (u₀ * r⁻¹)⁻¹ = u₀ * (r⁻¹ * w * r) * u₀⁻¹ := by group
          _ = u₀ * c * u₀⁻¹ := by rw [hcw]
          _ = g := hconj0
      · intro a ha b hb
        rw [hw_tw] at ha hb
        have hb_base : b ∈ base.getLast? := by
          rw [List.getLast?_append_of_ne_nil _ hbase_ne] at hb; exact hb
        have ha_col : a.1 = a₀.1 := by
          cases ht : trail with
          | nil =>
            rw [ht, List.nil_append, hbase_head] at ha
            rw [Option.some.inj (Option.mem_def.mp ha).symm]
          | cons x xs =>
            rw [ht, List.cons_append] at ha
            have hx : a = x := Option.some.inj (Option.mem_def.mp ha).symm
            rw [hx]; exact htrail_col x (by rw [ht]; simp)
        rw [ha_col]
        exact (hbase_last b hb_base).symm

/-- **Proposition 6 (Part 2)**: For `k ≥ 3`, every nonidentity element `g ∈ F_k` acts as a
Bernoulli transformation on `(SignSpace k, mu hk)`. -/
theorem prop6_cyclic_bernoulli_of_ge_three {k : ℕ} (hk : 3 ≤ k) {g : FreeGen k} (hg : g ≠ 1) :
    IsBernoulliTransform (shiftAct g) (mu (by omega : 2 ≤ k)) := by
  have hk2 : 2 ≤ k := by omega
  rcases exists_conj_alternating_ends hg with ⟨u, i, d, hd, hconj⟩ | ⟨u, w, hconj, hw_ne, hw_alt⟩
  · -- Case 1: `g = u * (gen i)^d * u⁻¹` (`d ≠ 0`).
    have hne_univ : ({i} : Finset (Fin k)) ≠ Finset.univ := by
      intro heq
      have hcard := congrArg Finset.card heq
      simp at hcard; omega
    have hBi_sub : IsBernoulliAction (H := Subgroup.closure (gen '' (({i} : Finset (Fin k)) : Set (Fin k))))
        (fun h x => shiftAct h.1 x) (mu hk2) :=
      prop6_proper_subgroup_bernoulli hk2 {i} hne_univ
    have hBi_cl : IsBernoulliAction (H := Subgroup.closure ({gen i} : Set (FreeGen k)))
        (fun h x => shiftAct h.1 x) (mu hk2) := by
      have hset : gen '' (({i} : Finset (Fin k)) : Set (Fin k)) = {gen i} := by simp
      rwa [hset] at hBi_sub
    have hgi_ne1 : gen i ≠ (1 : FreeGen k) := fun h => by
      have := congrArg FreeGroup.toWord h; simp [gen, FreeGroup.toWord_of, FreeGroup.toWord_one] at this
    have hBi : IsBernoulliTransform (shiftAct (gen i)) (mu hk2) :=
      isBernoulliTransform_of_subgroup_closure hk2 hgi_ne1 hBi_cl
    have hBid := isBernoulliTransform_zpow hBi
      (measurePreserving_shiftAct hk2 (gen i)) (measurePreserving_shiftAct hk2 (gen i)⁻¹)
      (fun x => by rw [← shiftAct_mul, mul_inv_cancel, shiftAct_one])
      (fun x => by rw [← shiftAct_mul, inv_mul_cancel, shiftAct_one]) d hd
    have hpow_eq : (fun x => if 0 ≤ d then (shiftAct (gen i))^[d.natAbs] x else (shiftAct (gen i)⁻¹)^[d.natAbs] x) =
        shiftAct ((gen i) ^ d) := by
      have hiter : ∀ (a : FreeGen k) (m : ℕ) (x : SignSpace k), (shiftAct a)^[m] x = shiftAct (a ^ m) x := by
        intro a m; induction m with
        | zero => intro x; simp [shiftAct_one]
        | succ m ih => intro x; rw [Function.iterate_succ_apply', ih, ← shiftAct_mul, pow_succ']
      funext x
      by_cases hd0 : 0 ≤ d
      · rw [if_pos hd0, hiter, ← zpow_natCast, Int.natAbs_of_nonneg hd0]
      · rw [if_neg hd0, hiter, inv_pow, ← zpow_natCast, ← zpow_neg]
        congr 2; omega
    rw [hpow_eq] at hBid
    have hBg := isBernoulliTransform_conj hBid
      (measurePreserving_shiftAct hk2 u) (measurePreserving_shiftAct hk2 u⁻¹)
      (fun x => by rw [← shiftAct_mul, mul_inv_cancel, shiftAct_one])
      (fun x => by rw [← shiftAct_mul, inv_mul_cancel, shiftAct_one])
    have hact_conj : (fun x => shiftAct u (shiftAct ((gen i) ^ d) (shiftAct u⁻¹ x))) = shiftAct g := by
      funext x; rw [← shiftAct_mul, ← shiftAct_mul, hconj]
    rwa [hact_conj] at hBg
  · -- Case 2: `g = u * w * u⁻¹` where `w.toWord` is nonempty with distinct first and last colors!
    -- Build the bi-infinite axis subtree `S_w` of `TreeVert k` preserved by `H := Subgroup.closure {w}`!
    let H := Subgroup.closure ({w} : Set (FreeGen k))
    have hw_ne1 : w ≠ 1 := fun h => hw_ne (by rw [h, FreeGroup.toWord_one])
    -- Vertices of `S_w` are all vertices lying on the shortest `treeEdge`-path between `w^t` and `w^(t+1)`
    -- (namely, centers `w^t * FreeGroup.mk pref` where `pref` is a prefix of `w.toWord` at a block boundary,
    -- and the lines connecting consecutive block-boundary centers!).
    -- Even cleaner: represent `w.toWord` as a list of monochromatic runs `(c_0, d_0), ..., (c_{m-1}, d_{m-1})`
    -- (`m ≥ 2`, `c_r ≠ c_{r+1}`, `c_{m-1} ≠ c_0`, `d_r ≠ 0`)!
    have hblocks : ∃ (m : ℕ) (hm : 2 ≤ m) (col : Fin m → Fin k) (exp : Fin m → ℤ),
        (∀ r : Fin m, exp r ≠ 0) ∧
        (∀ r : Fin m, col r ≠ col ⟨(r.1 + 1) % m, Nat.mod_lt _ (by omega)⟩) ∧
        w = (List.finRange m).foldl (fun acc r => acc * (gen (col r)) ^ (exp r)) 1 := by
      -- Decompose any reduced word `L` with `L ≠ []` and `head.1 ≠ last.1` into monochromatic runs!
      have hdecomp : ∀ (n : ℕ) (L : List (Fin k × Bool)),
          L.length = n → FreeGroup.IsReduced L → L ≠ [] →
          ∃ (m : ℕ) (hm : 1 ≤ m) (col : Fin m → Fin k) (exp : Fin m → ℤ),
            (∀ r : Fin m, exp r ≠ 0) ∧
            (∀ r : ℕ, (hr : r + 1 < m) → col ⟨r, by omega⟩ ≠ col ⟨r + 1, hr⟩) ∧
            (∀ a ∈ L.head?, col ⟨0, by omega⟩ = a.1) ∧
            (∀ b ∈ L.getLast?, col ⟨m - 1, by omega⟩ = b.1) ∧
            FreeGroup.mk L = (List.finRange m).foldl (fun acc r => acc * (gen (col r)) ^ (exp r)) 1 := by
        intro n
        induction n using Nat.strong_induction_on with
        | _ n ih =>
          intro L hlen hred hne
          cases L with
          | nil => exact absurd rfl hne
          | cons a₀ as =>
            let run := (a₀ :: as).takeWhile (fun p => p.1 == a₀.1)
            let rest := (a₀ :: as).dropWhile (fun p => p.1 == a₀.1)
            have hsplit : run ++ rest = a₀ :: as := List.takeWhile_append_dropWhile
            have hrun_ne : run ≠ [] := by dsimp [run]; simp [List.takeWhile_cons]
            have hrun_col : ∀ p ∈ run, p.1 = a₀.1 := fun p hp =>
              beq_iff_eq.mp (mem_takeWhile_prop (p := fun q : Fin k × Bool => q.1 == a₀.1) hp)
            have hrun_red : FreeGroup.IsReduced run := by
              rw [← hsplit] at hred; exact List.IsChain.left_of_append hred
            -- Since `run` is reduced and monochromatic of color `a₀.1` and nonempty, all signs in `run` agree!
            have hrun_pow : ∃ e : ℤ, e ≠ 0 ∧ FreeGroup.mk run = (gen a₀.1) ^ e := by
              have hsame_b : ∀ p ∈ run, p.2 = a₀.2 := by
                have hrun_head : run.head? = some a₀ := by dsimp [run]; simp [List.takeWhile_cons]
                have haux : ∀ (M : List (Fin k × Bool)) (x : Fin k × Bool),
                    FreeGroup.IsReduced (x :: M) → (∀ q ∈ x :: M, q.1 = x.1) → ∀ q ∈ x :: M, q.2 = x.2 := by
                  intro M; induction M with
                  | nil => intro x _ _ q hq; rw [List.mem_singleton.mp hq]
                  | cons y ys ihM =>
                    intro x hredM hcolM q hq
                    have hrel : x.1 = y.1 → x.2 = y.2 := List.IsChain.rel hredM
                    have hxy1 : x.1 = y.1 := (hcolM y (by simp)).symm
                    have hxy2 : x.2 = y.2 := hrel hxy1
                    rcases List.mem_cons.mp hq with rfl | hq'
                    · rfl
                    · have := ihM y (List.IsChain.tail hredM)
                        (fun r hr => by rw [← hxy1]; exact hcolM r (List.mem_cons_of_mem _ hr)) q hq'
                      exact this.trans hxy2.symm
                cases hr : run with
                | nil => exact absurd hr hrun_ne
                | cons x xs =>
                  rw [hr] at hrun_head; have hx : x = a₀ := Option.some.inj hrun_head; subst x
                  rw [hr] at hrun_red hrun_col
                  exact haux xs a₀ hrun_red hrun_col
              have hrun_rep : run = List.replicate run.length a₀ :=
                List.eq_replicate_iff.mpr ⟨rfl, fun p hp => Prod.ext (hrun_col p hp) (hsame_b p hp)⟩
              have hpos : 0 < run.length := List.length_pos_of_ne_nil hrun_ne
              rcases a₀ with ⟨i₀, b₀⟩
              have hrun_rep' : run = List.replicate run.length (i₀, b₀) := hrun_rep
              cases b₀ with
              | true =>
                refine ⟨(run.length : ℤ), by omega, ?_⟩
                rw [hrun_rep', mk_replicate_true]; simp
              | false =>
                refine ⟨-(run.length : ℤ), by omega, ?_⟩
                have hneg : -(run.length : ℤ) = Int.negSucc (run.length - 1) := by omega
                rw [hneg, ← mk_replicate_false i₀ (run.length - 1), Nat.sub_add_cancel hpos, ← hrun_rep']
            rcases hrun_pow with ⟨e₀, he0_ne, he0_mk⟩
            cases hrest : rest with
            | nil =>
              have hrun_eq : run = a₀ :: as := by rw [← hsplit, hrest, List.append_nil]
              refine ⟨1, le_rfl, fun _ => a₀.1, fun _ => e₀, fun _ => he0_ne, fun _ hr => by omega,
                fun a ha => by simp at ha; rw [ha],
                fun b hb => (hrun_col b (by rw [hrun_eq]; exact List.mem_of_getLast? hb)).symm, ?_⟩
              rw [← hrun_eq, he0_mk]; simp [List.finRange_succ]
            | cons b₀ bs =>
              have hrest_red : FreeGroup.IsReduced (b₀ :: bs) := by
                rw [← hsplit, hrest] at hred; exact List.IsChain.right_of_append hred
              have hrest_len : (b₀ :: bs).length < n := by
                have := congrArg List.length hsplit
                rw [hrest, List.length_append] at this
                have := List.length_pos_of_ne_nil hrun_ne
                omega
              have hb0_ne : b₀.1 ≠ a₀.1 := by
                have hf := List.head?_dropWhile_not (p := fun q : Fin k × Bool => q.1 == a₀.1) (l := a₀ :: as)
                dsimp [rest] at hrest
                rw [hrest] at hf; simpa using hf
              rcases ih (b₀ :: bs).length hrest_len (b₀ :: bs) rfl hrest_red (by simp) with
                ⟨m', hm'1, col', exp', hexp', hcol', hhead', hlast', hmk'⟩
              let col : Fin (m' + 1) → Fin k := Fin.cons a₀.1 col'
              let exp : Fin (m' + 1) → ℤ := Fin.cons e₀ exp'
              refine ⟨m' + 1, by omega, col, exp, ?_, ?_, ?_, ?_, ?_⟩
              · intro r; refine Fin.cases he0_ne hexp' r
              · intro r hr
                cases r with
                | zero =>
                  change a₀.1 ≠ col' ⟨0, by omega⟩
                  rw [hhead' b₀ rfl]; exact hb0_ne.symm
                | succ r' =>
                  exact hcol' r' (by omega)
              · intro a ha; simp at ha; rw [← ha]; rfl
              · intro b hb
                have hbl : b ∈ (b₀ :: bs).getLast? := by
                  rw [← hsplit, hrest, List.getLast?_append_of_ne_nil _ (by simp)] at hb; exact hb
                have h1 := hlast' b hbl
                change col ⟨m', by omega⟩ = b.1
                have : (⟨m', by omega⟩ : Fin (m' + 1)) = Fin.succ ⟨m' - 1, by omega⟩ := by
                  apply Fin.ext; dsimp; omega
                rw [this]; exact h1
              · have hmk_split : FreeGroup.mk (a₀ :: as) = FreeGroup.mk run * FreeGroup.mk (b₀ :: bs) := by
                  rw [← hsplit, hrest]; rfl
                rw [hmk_split, he0_mk, hmk', List.finRange_succ, List.foldl_cons, one_mul]
                change (gen a₀.1) ^ e₀ * (List.finRange m').foldl (fun acc r => acc * (gen (col' r)) ^ (exp' r)) 1 =
                  (List.map Fin.succ (List.finRange m')).foldl (fun acc r => acc * (gen (col r)) ^ (exp r)) ((gen a₀.1) ^ e₀)
                rw [List.foldl_map]
                have hfold_mul : ∀ (L' : List (Fin m')) (init : FreeGen k),
                    L'.foldl (fun acc r => acc * (gen (col' r)) ^ (exp' r)) init =
                    init * L'.foldl (fun acc r => acc * (gen (col' r)) ^ (exp' r)) 1 := by
                  intro L'; induction L' with
                  | nil => intro init; simp
                  | cons x xs ihL =>
                    intro init
                    simp only [List.foldl_cons, one_mul]
                    rw [ihL (init * (gen (col' x)) ^ (exp' x)), ihL ((gen (col' x)) ^ (exp' x)), mul_assoc]
                exact (hfold_mul (List.finRange m') ((gen a₀.1) ^ e₀)).symm
      rcases hdecomp w.toWord.length w.toWord rfl FreeGroup.isReduced_toWord hw_ne with
        ⟨m, hm1, col, exp, hexp, hcol, hhead, hlast, hmk⟩
      have hfirst_ne_last : col ⟨0, by omega⟩ ≠ col ⟨m - 1, by omega⟩ := by
        cases h1 : w.toWord.head? with
        | none => exact absurd (List.head?_eq_none_iff.mp h1) hw_ne
        | some a =>
          cases h2 : w.toWord.getLast? with
          | none => exact absurd (List.getLast?_eq_none_iff.mp h2) hw_ne
          | some b =>
            rw [hhead a h1, hlast b h2]
            exact hw_alt a h1 b h2
      have hm2 : 2 ≤ m := by
        by_contra hlt; have hm_eq : m = 1 := by omega
        subst hm_eq; exact hfirst_ne_last rfl
      refine ⟨m, hm2, col, exp, hexp, fun r => ?_, by rw [← FreeGroup.mk_toWord (x := w)]; exact hmk⟩
      by_cases hr : r.1 + 1 < m
      · have hmod : (r.1 + 1) % m = r.1 + 1 := Nat.mod_eq_of_lt hr
        have hfin : (⟨(r.1 + 1) % m, Nat.mod_lt _ (by omega)⟩ : Fin m) = ⟨r.1 + 1, hr⟩ := Fin.ext hmod
        rw [hfin]; exact hcol r.1 hr
      · have hrend : r.1 = m - 1 := by have := r.isLt; omega
        have hmod : (r.1 + 1) % m = 0 := by rw [hrend, Nat.sub_add_cancel (by omega), Nat.mod_self]
        have hfin : (⟨(r.1 + 1) % m, Nat.mod_lt _ (by omega)⟩ : Fin m) = ⟨0, by omega⟩ := Fin.ext hmod
        have hrfin : r = ⟨m - 1, by omega⟩ := Fin.ext hrend
        rw [hfin]
        rw [show col r = col ⟨m - 1, by omega⟩ from congrArg col hrfin]
        exact hfirst_ne_last.symm
    rcases hblocks with ⟨m, hm2, col, exp, hexp, hcol_cyc, hw_eq⟩
    -- Define the axis centers `c (t, r) := w^t * ∏_{j < r} (gen (col j))^(exp j)` (`t : ℤ`, `r : Fin m`)!
    let pref (r : ℕ) : FreeGen k :=
      ((List.finRange m).take r).foldl (fun acc j => acc * (gen (col j)) ^ (exp j)) 1
    let axCenter (t : ℤ) (r : Fin m) : FreeGen k := w ^ t * pref r.1
    -- Next step along the axis: `axCenter t r * (gen (col r))^(exp r) = axCenter (next t r)`!
    have hpref_succ : ∀ r : Fin m, pref (r.1 + 1) = pref r.1 * (gen (col r)) ^ (exp r) := by
      intro r
      dsimp [pref]
      have hlt : r.1 < (List.finRange m).length := by simp [r.isLt]
      rw [List.take_succ_eq_append_getElem hlt, List.foldl_append, List.foldl_cons, List.foldl_nil]
      simp
    have hpref_m : pref m = w := by
      dsimp [pref]
      rw [List.take_of_length_le (by simp), hw_eq]
    have hax_step : ∀ (t : ℤ) (r : Fin m),
        axCenter t r * (gen (col r)) ^ (exp r) =
          if hr : r.1 + 1 < m then axCenter t ⟨r.1 + 1, hr⟩ else axCenter (t + 1) ⟨0, by omega⟩ := by
      intro t r
      dsimp [axCenter]
      rw [mul_assoc, ← hpref_succ r]
      split_ifs with hr
      · rfl
      · have hrm : r.1 + 1 = m := by have := r.isLt; omega
        rw [hrm, hpref_m, show pref 0 = 1 from rfl, mul_one, zpow_add, zpow_one]
    -- Define the axis subtree `S_w : Set (TreeVert k)`:
    -- centers are `{Sum.inl (axCenter t r) | t : ℤ, r : Fin m}` and
    -- lines are `{Sum.inr (lineOf (col r) (axCenter t r)) | t : ℤ, r : Fin m}`!
    let S_w : Set (TreeVert k) :=
      {v | (∃ (t : ℤ) (r : Fin m), v = Sum.inl (axCenter t r)) ∨
           (∃ (t : ℤ) (r : Fin m), v = Sum.inr (lineOf (col r) (axCenter t r)))}
    -- 1. `H`-invariance of `S_w`:
    have hSw_inv : ∀ h : H, ∀ v ∈ S_w, actVert h.1 v ∈ S_w := by
      intro ⟨h, hh⟩ v hv
      rw [Subgroup.mem_closure_singleton] at hh
      rcases hh with ⟨s, rfl⟩
      rcases hv with ⟨t, r, rfl⟩ | ⟨t, r, rfl⟩
      · left; refine ⟨s + t, r, ?_⟩
        change Sum.inl (w ^ s * (w ^ t * pref r.1)) = Sum.inl (w ^ (s + t) * pref r.1)
        rw [← mul_assoc, ← zpow_add]
      · right; refine ⟨s + t, r, ?_⟩
        rw [actVert_inr_lineOf]
        congr 2
        change w ^ s * (w ^ t * pref r.1) = w ^ (s + t) * pref r.1
        rw [← mul_assoc, ← zpow_add]
    -- 2. Connectedness of `S_w`: every vertex in `S_w` connects inside `S_w` to `Sum.inl (axCenter 0 ⟨0, _⟩) = Sum.inl 1`!
    -- Index the axis linearly by `z : ℤ` via `axC z := axCenter (z / m) ⟨(z % m).toNat, _⟩`,
    -- where `axC z` and `axC (z + 1)` share the line `axL z := lineOf (col r) (axC z) ∈ S_w`!
    have hSw_conn : ∀ u ∈ S_w, ∀ v ∈ S_w,
        ∃ P : List (TreeVert k), P.IsChain treeEdge ∧ P.head? = some u ∧ P.getLast? = some v ∧ ∀ x ∈ P, x ∈ S_w := by
      have hmZ : (0 : ℤ) < (m : ℤ) := by exact_mod_cast (by omega : 0 < m)
      let axIdx (z : ℤ) : Fin m := ⟨(z % (m : ℤ)).toNat, by
        have h1 := Int.emod_nonneg z hmZ.ne'; have h2 := Int.emod_lt_of_pos z hmZ; omega⟩
      let axC (z : ℤ) : FreeGen k := axCenter (z / (m : ℤ)) (axIdx z)
      let axL (z : ℤ) : GenLine k := lineOf (col (axIdx z)) (axC z)
      have haxC_mem : ∀ z : ℤ, Sum.inl (axC z) ∈ S_w := fun z => Or.inl ⟨z / m, axIdx z, rfl⟩
      have haxL_mem : ∀ z : ℤ, Sum.inr (axL z) ∈ S_w := fun z => Or.inr ⟨z / m, axIdx z, rfl⟩
      have haxC_step : ∀ z : ℤ, lineOf (col (axIdx z)) (axC (z + 1)) = axL z := by
        intro z
        have hstep := hax_step (z / (m : ℤ)) (axIdx z)
        have hnext_eq : axC (z + 1) = axC z * (gen (col (axIdx z))) ^ (exp (axIdx z)) := by
          rw [hstep]
          have h1 := Int.emod_nonneg z hmZ.ne'; have h2 := Int.emod_lt_of_pos z hmZ
          by_cases hr : (axIdx z).1 + 1 < m
          · rw [dif_pos hr]
            have hrem : (z % (m : ℤ)) + 1 < (m : ℤ) := by dsimp [axIdx] at hr; omega
            have hdiv : (z + 1) / (m : ℤ) = z / (m : ℤ) := by
              have hq : z = (m : ℤ) * (z / (m : ℤ)) + z % (m : ℤ) := (Int.mul_ediv_add_emod z m).symm
              conv_lhs => rw [hq, add_assoc]
              rw [Int.mul_add_ediv_left _ _ hmZ.ne', Int.ediv_eq_zero_of_lt (by omega) hrem, add_zero]
            have hmod : (z + 1) % (m : ℤ) = z % (m : ℤ) + 1 := by
              have hq : z = (m : ℤ) * (z / (m : ℤ)) + z % (m : ℤ) := (Int.mul_ediv_add_emod z m).symm
              conv_lhs => rw [hq, add_assoc]
              rw [Int.mul_add_emod_self_left, Int.emod_eq_of_lt (by omega) hrem]
            dsimp [axC, axIdx]; rw [hdiv]
            congr 1; apply Fin.ext; dsimp; rw [hmod]; omega
          · rw [dif_neg hr]
            have hrem : z % (m : ℤ) + 1 = (m : ℤ) := by dsimp [axIdx] at hr; omega
            have hdiv : (z + 1) / (m : ℤ) = z / (m : ℤ) + 1 := by
              have hq : z = (m : ℤ) * (z / (m : ℤ)) + z % (m : ℤ) := (Int.mul_ediv_add_emod z m).symm
              conv_lhs => rw [hq, add_assoc, hrem]
              rw [Int.mul_add_ediv_left _ _ hmZ.ne', Int.ediv_self hmZ.ne']
            have hmod : (z + 1) % (m : ℤ) = 0 := by
              have hq : z = (m : ℤ) * (z / (m : ℤ)) + z % (m : ℤ) := (Int.mul_ediv_add_emod z m).symm
              conv_lhs => rw [hq, add_assoc, hrem]
              rw [Int.mul_add_emod_self_left, Int.emod_self]
            dsimp [axC, axIdx]; rw [hdiv]
            congr 1; apply Fin.ext; dsimp; rw [hmod]; simp
        rw [hnext_eq, lineOf_mul_gen_zpow]
      -- Connect `axC a` to `axC b` inside `S_w` for any `a, b : ℤ`!
      have hconn_C : ∀ a b : ℤ, ∃ P : List (TreeVert k), P.IsChain treeEdge ∧
          P.head? = some (Sum.inl (axC a)) ∧ P.getLast? = some (Sum.inl (axC b)) ∧ ∀ x ∈ P, x ∈ S_w := by
        have hstep_fwd : ∀ (a : ℤ) (d : ℕ), ∃ P : List (TreeVert k), P.IsChain treeEdge ∧
            P.head? = some (Sum.inl (axC a)) ∧ P.getLast? = some (Sum.inl (axC (a + d))) ∧ ∀ x ∈ P, x ∈ S_w := by
          intro a d
          induction d with
          | zero => exact ⟨[Sum.inl (axC a)], List.isChain_singleton _, rfl, by simp, fun x hx => by simp at hx; rw [hx]; exact haxC_mem a⟩
          | succ d ih =>
            rcases ih with ⟨P, hPch, hPh, hPl, hPS⟩
            refine ⟨P ++ [Sum.inr (axL (a + d)), Sum.inl (axC (a + (d + 1 : ℕ)))], ?_, ?_, by simp, ?_⟩
            · rw [List.isChain_append]
              refine ⟨hPch, List.IsChain.cons_cons (Or.inr ⟨axC (a + (d + 1 : ℕ)), col (axIdx (a + d)), rfl, ?_⟩)
                  (List.isChain_singleton _), fun x hx y hy => ?_⟩
              · rw [show a + ((d + 1 : ℕ) : ℤ) = (a + d) + 1 by push_cast; ring]
                exact congrArg Sum.inr (haxC_step (a + d)).symm
              · rw [hPl] at hx; simp only [Option.mem_def, Option.some.injEq] at hx; subst hx
                simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hy; subst hy
                exact Or.inl ⟨axC (a + d), col (axIdx (a + d)), rfl, rfl⟩
            · cases P with
              | nil => simp at hPh
              | cons x xs => simpa using hPh
            · intro x hx
              rcases List.mem_append.mp hx with h | h
              · exact hPS x h
              · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
                rcases h with rfl | rfl
                · exact haxL_mem _
                · exact haxC_mem _
        intro a b
        by_cases hab : a ≤ b
        · rcases hstep_fwd a (b - a).toNat with ⟨P, h1, h2, h3, h4⟩
          refine ⟨P, h1, h2, ?_, h4⟩
          rwa [Int.toNat_of_nonneg (sub_nonneg.mpr hab), add_sub_cancel] at h3
        · push Not at hab
          rcases hstep_fwd b (a - b).toNat with ⟨P, h1, h2, h3, h4⟩
          rw [Int.toNat_of_nonneg (sub_nonneg.mpr hab.le), add_sub_cancel] at h3
          refine ⟨P.reverse, ?_, by rw [List.head?_reverse, h3], by rw [List.getLast?_reverse, h2],
            fun x hx => h4 x (List.mem_reverse.mp hx)⟩
          rw [List.isChain_reverse]; exact h1.imp fun _ _ h => h.symm
      -- Every vertex `u ∈ S_w` is at distance ≤ 1 inside `S_w` from some `axC z`!
      have hto_C : ∀ u ∈ S_w, ∃ z : ℤ, ∃ P : List (TreeVert k), P.IsChain treeEdge ∧
          P.head? = some u ∧ P.getLast? = some (Sum.inl (axC z)) ∧ ∀ x ∈ P, x ∈ S_w := by
        intro u hu
        rcases hu with ⟨t, r, rfl⟩ | ⟨t, r, rfl⟩
        · let z : ℤ := t * (m : ℤ) + (r.1 : ℤ)
          have hzC : axC z = axCenter t r := by
            have hr1 : (0 : ℤ) ≤ (r.1 : ℤ) := by positivity
            have hr2 : (r.1 : ℤ) < (m : ℤ) := by exact_mod_cast r.isLt
            have hdiv : z / (m : ℤ) = t := by
              dsimp [z]; rw [mul_comm t (m : ℤ), Int.mul_add_ediv_left _ _ hmZ.ne',
                Int.ediv_eq_zero_of_lt hr1 hr2, add_zero]
            have hmod : z % (m : ℤ) = (r.1 : ℤ) := by
              dsimp [z]; rw [mul_comm t (m : ℤ), Int.mul_add_emod_self_left, Int.emod_eq_of_lt hr1 hr2]
            dsimp [axC, axIdx]; rw [hdiv]; congr 1; apply Fin.ext; dsimp; rw [hmod]; exact Int.toNat_natCast r.1
          exact ⟨z, [Sum.inl (axC z)], List.isChain_singleton _, by rw [hzC]; rfl, rfl,
            fun x hx => by simp at hx; rw [hx]; exact haxC_mem z⟩
        · let z : ℤ := t * (m : ℤ) + (r.1 : ℤ)
          have hr1 : (0 : ℤ) ≤ (r.1 : ℤ) := by positivity
          have hr2 : (r.1 : ℤ) < (m : ℤ) := by exact_mod_cast r.isLt
          have hdiv : z / (m : ℤ) = t := by
            dsimp [z]; rw [mul_comm t (m : ℤ), Int.mul_add_ediv_left _ _ hmZ.ne',
              Int.ediv_eq_zero_of_lt hr1 hr2, add_zero]
          have hmod : z % (m : ℤ) = (r.1 : ℤ) := by
            dsimp [z]; rw [mul_comm t (m : ℤ), Int.mul_add_emod_self_left, Int.emod_eq_of_lt hr1 hr2]
          have hzIdx : axIdx z = r := by apply Fin.ext; dsimp [axIdx]; rw [hmod]; exact Int.toNat_natCast r.1
          have hzC : axC z = axCenter t r := by dsimp [axC]; rw [hdiv, hzIdx]
          refine ⟨z, [Sum.inr (lineOf (col r) (axCenter t r)), Sum.inl (axC z)],
            List.IsChain.cons_cons (Or.inr ⟨axC z, col r, rfl, by rw [hzC]⟩) (List.isChain_singleton _),
            rfl, rfl, fun x hx => ?_⟩
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
          rcases hx with rfl | rfl
          · exact Or.inr ⟨t, r, rfl⟩
          · exact haxC_mem z
      intro u hu v hv
      rcases hto_C u hu with ⟨z₁, P₁, h1ch, h1h, h1l, h1S⟩
      rcases hto_C v hv with ⟨z₂, P₂, h2ch, h2h, h2l, h2S⟩
      rcases hconn_C z₁ z₂ with ⟨M, hMch, hMh, hMl, hMS⟩
      -- Stitch `P₁`, `M.tail`, `P₂.reverse.tail`!
      have hstitch : ∀ {a b c : TreeVert k} {A B : List (TreeVert k)},
          A.IsChain treeEdge → A.head? = some a → A.getLast? = some b → (∀ x ∈ A, x ∈ S_w) →
          B.IsChain treeEdge → B.head? = some b → B.getLast? = some c → (∀ x ∈ B, x ∈ S_w) →
          ∃ R : List (TreeVert k), R.IsChain treeEdge ∧ R.head? = some a ∧ R.getLast? = some c ∧ ∀ x ∈ R, x ∈ S_w := by
        intro a b c A B hAch hAh hAl hAS hBch hBh hBl hBS
        cases B with
        | nil => simp at hBh
        | cons x xs =>
          simp only [List.head?_cons, Option.some.injEq] at hBh; subst hBh
          refine ⟨A ++ xs, ?_, ?_, ?_, fun z hz => by
            rcases List.mem_append.mp hz with h | h
            · exact hAS z h
            · exact hBS z (List.mem_cons_of_mem _ h)⟩
          · cases xs with
            | nil => simpa using hAch
            | cons y ys =>
              rw [List.isChain_append]
              refine ⟨hAch, List.IsChain.tail hBch, fun p hp q hq => ?_⟩
              rw [hAl] at hp; simp only [Option.mem_def, Option.some.injEq] at hp; subst hp
              simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hq; subst hq
              exact List.IsChain.rel hBch
          · cases A with
            | nil => simp at hAh
            | cons y ys => simpa using hAh
          · cases xs with
            | nil =>
              simp only [List.getLast?_singleton, Option.some.injEq] at hBl
              simpa [hBl] using hAl
            | cons y ys =>
              rw [List.getLast?_append_of_ne_nil _ (by simp)]
              simpa using hBl
      rcases hstitch h1ch h1h h1l h1S hMch hMh hMl hMS with ⟨PM, hPMch, hPMh, hPMl, hPMS⟩
      have hP2r_ch : P₂.reverse.IsChain treeEdge := by
        rw [List.isChain_reverse]; exact h2ch.imp fun _ _ h => h.symm
      exact hstitch hPMch hPMh hPMl hPMS hP2r_ch (by rw [List.head?_reverse, h2l])
        (by rw [List.getLast?_reverse, h2h]) (fun x hx => h2S x (List.mem_reverse.mp hx))
    -- 3. Every center `g ∈ S_w` has ONLY 2 incident lines in `S_w`, so since `k ≥ 3`, some color is outside `S_w`!
    -- Wait: why does `axCenter t r` have ONLY 2 incident lines in `S_w` (colors `col r` and `col (r - 1)`)?
    -- Suppose `lineOf i (axCenter t r) = lineOf (col r') (axCenter t' r')`!
    -- First, `i = col r'`. Second, `axCenter t r` and `axCenter t' r'` lie on the same color-`i` line, so
    -- `(axCenter t r)⁻¹ * (axCenter t' r') = (gen i)^d`!
    -- Walk along the axis from `(t, r)` to `(t', r')`: since consecutive axis steps alternate colors (including across periods!),
    -- if `(t', r') ≠ (t, r)` and `(t', r') ≠ next(t, r)` and `(t', r') ≠ prev(t, r)`, then the axis product has ≥ 2 alternating
    -- color blocks, so it CANNOT equal a single generator power `(gen i)^d`!
    -- And if `(t', r') = (t, r)`: `i = col r`. If `(t', r') = prev(t, r)`: `i = col (prev r)`.
    -- If `(t', r') = next(t, r)`: `(axCenter t r)⁻¹ * axCenter (next t r) = (gen (col r))^(exp r)`, so `i = col r`!
    -- Therefore EVERY incident line in `S_w` at `axCenter t r` has color `i ∈ {col r, col (prev r)}`!!
    -- Since `k ≥ 3`, there is a 3rd color `i ∉ {col r, col (prev r)}`, so `Sum.inr (lineOf i (axCenter t r)) ∉ S_w`!!
    have hSw_child : ∀ c₀ : FreeGen k, Sum.inl c₀ ∈ S_w → ∃ i : Fin k, Sum.inr (lineOf i c₀) ∉ S_w := by
      intro c₀ hc₀
      rcases hc₀ with ⟨t, r, hceq⟩ | ⟨_, _, hcon⟩
      · cases hceq
        let rPrev : Fin m := ⟨(r.1 + m - 1) % m, Nat.mod_lt _ (by omega)⟩
        -- Since `k ≥ 3`, pick a color `i ∉ {col r, col rPrev}`!
        have hex_i : ∃ i : Fin k, i ≠ col r ∧ i ≠ col rPrev := by
          have hcard : ({col r, col rPrev} : Finset (Fin k)).card ≤ 2 :=
            le_trans (Finset.card_insert_le _ _) (by simp)
          have hlt : ({col r, col rPrev} : Finset (Fin k)).card < (Finset.univ : Finset (Fin k)).card := by
            rw [Finset.card_univ, Fintype.card_fin]; omega
          have hne : ({col r, col rPrev} : Finset (Fin k)) ≠ Finset.univ := fun h => by rw [h] at hlt; exact lt_irrefl _ hlt
          by_contra hnone; push Not at hnone
          apply hne
          ext i; simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_univ, iff_true]
          by_cases h1 : i = col r
          · exact Or.inl h1
          · exact Or.inr (hnone i h1)
        rcases hex_i with ⟨i, hi1, hi2⟩
        refine ⟨i, fun hmem => ?_⟩
        rcases hmem with ⟨_, _, hcon⟩ | ⟨t', r', hline⟩
        · cases hcon
        · have hi_eq : i = col r' := congrArg (fun L : GenLine k => L.1.1) (Sum.inr.inj hline)
          have hline' : lineOf i (axCenter t r) = lineOf i (axCenter t' r') := by
            have h1 := Sum.inr.inj hline
            rwa [← hi_eq] at h1
          rcases (lineOf_eq_iff i (axCenter t r) (axCenter t' r')).mp hline' with ⟨d, hd⟩
          have hmZ : (0 : ℤ) < (m : ℤ) := by exact_mod_cast (by omega : 0 < m)
          let axIdx (z : ℤ) : Fin m := ⟨(z % (m : ℤ)).toNat, by
            have h1 := Int.emod_nonneg z hmZ.ne'; have h2 := Int.emod_lt_of_pos z hmZ; omega⟩
          let axC (z : ℤ) : FreeGen k := axCenter (z / (m : ℤ)) (axIdx z)
          have haxC_step_mul : ∀ z : ℤ, axC (z + 1) = axC z * (gen (col (axIdx z))) ^ (exp (axIdx z)) := by
            intro z
            have hstep := hax_step (z / (m : ℤ)) (axIdx z)
            rw [hstep]
            have h1 := Int.emod_nonneg z hmZ.ne'; have h2 := Int.emod_lt_of_pos z hmZ
            by_cases hr : (axIdx z).1 + 1 < m
            · rw [dif_pos hr]
              have hrem : (z % (m : ℤ)) + 1 < (m : ℤ) := by dsimp [axIdx] at hr; omega
              have hdiv : (z + 1) / (m : ℤ) = z / (m : ℤ) := by
                have hq : z = (m : ℤ) * (z / (m : ℤ)) + z % (m : ℤ) := (Int.mul_ediv_add_emod z m).symm
                conv_lhs => rw [hq, add_assoc]
                rw [Int.mul_add_ediv_left _ _ hmZ.ne', Int.ediv_eq_zero_of_lt (by omega) hrem, add_zero]
              have hmod : (z + 1) % (m : ℤ) = z % (m : ℤ) + 1 := by
                have hq : z = (m : ℤ) * (z / (m : ℤ)) + z % (m : ℤ) := (Int.mul_ediv_add_emod z m).symm
                conv_lhs => rw [hq, add_assoc]
                rw [Int.mul_add_emod_self_left, Int.emod_eq_of_lt (by omega) hrem]
              dsimp [axC, axIdx]; rw [hdiv]; congr 1; apply Fin.ext; dsimp; rw [hmod]; omega
            · rw [dif_neg hr]
              have hrem : z % (m : ℤ) + 1 = (m : ℤ) := by dsimp [axIdx] at hr; omega
              have hdiv : (z + 1) / (m : ℤ) = z / (m : ℤ) + 1 := by
                have hq : z = (m : ℤ) * (z / (m : ℤ)) + z % (m : ℤ) := (Int.mul_ediv_add_emod z m).symm
                conv_lhs => rw [hq, add_assoc, hrem]
                rw [Int.mul_add_ediv_left _ _ hmZ.ne', Int.ediv_self hmZ.ne']
              have hmod : (z + 1) % (m : ℤ) = 0 := by
                have hq : z = (m : ℤ) * (z / (m : ℤ)) + z % (m : ℤ) := (Int.mul_ediv_add_emod z m).symm
                conv_lhs => rw [hq, add_assoc, hrem]
                rw [Int.mul_add_emod_self_left, Int.emod_self]
              dsimp [axC, axIdx]; rw [hdiv]; congr 1; apply Fin.ext; dsimp; rw [hmod]; simp
          have haxIdx_succ : ∀ z : ℤ, col (axIdx (z + 1)) ≠ col (axIdx z) := by
            intro z
            have h1 := Int.emod_nonneg z hmZ.ne'; have h2 := Int.emod_lt_of_pos z hmZ
            have hmod : ((axIdx z).1 + 1) % m = (axIdx (z + 1)).1 := by
              have hq : z = (m : ℤ) * (z / (m : ℤ)) + z % (m : ℤ) := (Int.mul_ediv_add_emod z m).symm
              have hmod_z : (z + 1) % (m : ℤ) = (z % (m : ℤ) + 1) % (m : ℤ) := by
                conv_lhs => rw [hq, add_assoc]
                rw [Int.mul_add_emod_self_left]
              dsimp [axIdx]; rw [hmod_z]
              have hcast : (((z % (m : ℤ)).toNat + 1 : ℕ) : ℤ) = z % (m : ℤ) + 1 := by
                push_cast; omega
              rw [← hcast, ← Int.natCast_emod, Int.toNat_natCast]
            have hfin : (⟨((axIdx z).1 + 1) % m, Nat.mod_lt _ (by omega)⟩ : Fin m) = axIdx (z + 1) :=
              Fin.ext hmod
            rw [← hfin]
            exact (hcol_cyc (axIdx z)).symm
          -- Key: for any `z₀` and `s ≥ 1`, `(axC z₀)⁻¹ * axC (z₀ + s)` has nonempty reduced word starting with
          -- color `col (axIdx z₀)` and ending with color `col (axIdx (z₀ + s - 1))`!
          have hax_prod : ∀ (z₀ : ℤ) (s : ℕ), 1 ≤ s →
              ((axC z₀)⁻¹ * axC (z₀ + s)).toWord ≠ [] ∧
              (∀ p ∈ ((axC z₀)⁻¹ * axC (z₀ + s)).toWord.head?, p.1 = col (axIdx z₀)) ∧
              (∀ p ∈ ((axC z₀)⁻¹ * axC (z₀ + s)).toWord.getLast?, p.1 = col (axIdx (z₀ + (s - 1 : ℕ)))) := by
            intro z₀ s hs
            induction s with
            | zero => omega
            | succ s ih =>
              cases s with
              | zero =>
                have heq1 : (axC z₀)⁻¹ * axC (z₀ + (1 : ℕ)) = (gen (col (axIdx z₀))) ^ (exp (axIdx z₀)) := by
                  rw [Nat.cast_one, haxC_step_mul z₀, inv_mul_cancel_left]
                rw [heq1]
                have ⟨hne, hmem⟩ := zpow_gen_toWord_spec (col (axIdx z₀)) (hexp (axIdx z₀))
                exact ⟨hne, fun p hp => hmem p (List.mem_of_head? hp),
                  fun p hp => by simp only [Nat.sub_self, Nat.cast_zero, add_zero]; exact hmem p (List.mem_of_getLast? hp)⟩
              | succ s' =>
                rcases ih (by omega) with ⟨hne_p, hh_p, hl_p⟩
                set prefG := (axC z₀)⁻¹ * axC (z₀ + ((s' + 1 : ℕ) : ℤ))
                set stepG := (gen (col (axIdx (z₀ + ((s' + 1 : ℕ) : ℤ))))) ^ (exp (axIdx (z₀ + ((s' + 1 : ℕ) : ℤ))))
                have ⟨hne_s, hmem_s⟩ := zpow_gen_toWord_spec (col (axIdx (z₀ + ((s' + 1 : ℕ) : ℤ))))
                  (hexp (axIdx (z₀ + ((s' + 1 : ℕ) : ℤ))))
                have hmul_eq : (axC z₀)⁻¹ * axC (z₀ + ((s' + 2 : ℕ) : ℤ)) = prefG * stepG := by
                  dsimp [prefG, stepG]
                  push_cast
                  have hadd : z₀ + ((s' : ℤ) + 2) = (z₀ + ((s' : ℤ) + 1)) + 1 := by ring
                  rw [hadd, haxC_step_mul]
                  dsimp [axC, axCenter]
                  group
                have hcat_red : FreeGroup.IsReduced (prefG.toWord ++ stepG.toWord) := by
                  rw [FreeGroup.IsReduced, List.isChain_append]
                  refine ⟨FreeGroup.isReduced_toWord, FreeGroup.isReduced_toWord, fun a ha b hb => ?_⟩
                  have ha_col : a.1 = col (axIdx (z₀ + (s' : ℕ))) := hl_p a ha
                  have hb_col : b.1 = col (axIdx (z₀ + ((s' + 1 : ℕ) : ℤ))) := hmem_s b (List.mem_of_head? hb)
                  have hne_col := haxIdx_succ (z₀ + (s' : ℕ))
                  rw [show z₀ + (s' : ℕ) + 1 = z₀ + ((s' + 1 : ℕ) : ℤ) by push_cast; ring] at hne_col
                  intro heq; exact False.elim (hne_col (by rw [← hb_col, ← heq, ha_col]))
                have htw : (prefG * stepG).toWord = prefG.toWord ++ stepG.toWord := by
                  have : prefG * stepG = FreeGroup.mk (prefG.toWord ++ stepG.toWord) := by
                    conv_lhs => rw [← FreeGroup.mk_toWord (x := prefG), ← FreeGroup.mk_toWord (x := stepG)]
                    rfl
                  rw [this, FreeGroup.toWord_mk, FreeGroup.IsReduced.reduce_eq hcat_red]
                rw [hmul_eq, htw]
                refine ⟨by simp [hne_p], fun p hp => ?_, fun p hp => ?_⟩
                · rw [List.head?_append_of_ne_nil _ hne_p] at hp; exact hh_p p hp
                · rw [List.getLast?_append_of_ne_nil _ hne_s] at hp
                  simp only [Nat.add_sub_cancel]
                  exact hmem_s p (List.mem_of_getLast? hp)
          let z : ℤ := t * (m : ℤ) + (r.1 : ℤ)
          let z' : ℤ := t' * (m : ℤ) + (r'.1 : ℤ)
          have hz_eq : axC z = axCenter t r ∧ axIdx z = r := by
            have hr1 : (0 : ℤ) ≤ (r.1 : ℤ) := by positivity
            have hr2 : (r.1 : ℤ) < (m : ℤ) := by exact_mod_cast r.isLt
            have hdiv : z / (m : ℤ) = t := by
              dsimp [z]; rw [mul_comm t (m : ℤ), Int.mul_add_ediv_left _ _ hmZ.ne', Int.ediv_eq_zero_of_lt hr1 hr2, add_zero]
            have hmod : z % (m : ℤ) = (r.1 : ℤ) := by
              dsimp [z]; rw [mul_comm t (m : ℤ), Int.mul_add_emod_self_left, Int.emod_eq_of_lt hr1 hr2]
            have hidx : axIdx z = r := by apply Fin.ext; dsimp [axIdx]; rw [hmod]; exact Int.toNat_natCast r.1
            exact ⟨by dsimp [axC]; rw [hdiv, hidx], hidx⟩
          have hz'_eq : axC z' = axCenter t' r' ∧ axIdx z' = r' := by
            have hr1 : (0 : ℤ) ≤ (r'.1 : ℤ) := by positivity
            have hr2 : (r'.1 : ℤ) < (m : ℤ) := by exact_mod_cast r'.isLt
            have hdiv : z' / (m : ℤ) = t' := by
              dsimp [z']; rw [mul_comm t' (m : ℤ), Int.mul_add_ediv_left _ _ hmZ.ne', Int.ediv_eq_zero_of_lt hr1 hr2, add_zero]
            have hmod : z' % (m : ℤ) = (r'.1 : ℤ) := by
              dsimp [z']; rw [mul_comm t' (m : ℤ), Int.mul_add_emod_self_left, Int.emod_eq_of_lt hr1 hr2]
            have hidx : axIdx z' = r' := by apply Fin.ext; dsimp [axIdx]; rw [hmod]; exact Int.toNat_natCast r'.1
            exact ⟨by dsimp [axC]; rw [hdiv, hidx], hidx⟩
          rcases lt_trichotomy z z' with hlt | heq_z | hgt
          · -- `z < z'`: `(axC z)⁻¹ * axC z' = (gen i)^d` starts with color `col (axIdx z) = col r`, so `i = col r`!
            set s := (z' - z).toNat
            have hs1 : 1 ≤ s := by omega
            have hzs : z + (s : ℤ) = z' := by omega
            rcases hax_prod z s hs1 with ⟨hne_w, hh_w, _⟩
            have hdiff : (axC z)⁻¹ * axC (z + (s : ℤ)) = (gen i) ^ d := by
              rw [hzs, hz_eq.1, hz'_eq.1, hd, inv_mul_cancel_left]
            rw [hdiff] at hne_w hh_w
            have hd_ne : d ≠ 0 := fun h0 => hne_w (by rw [h0, zpow_zero, FreeGroup.toWord_one])
            have ⟨_, hmem_d⟩ := zpow_gen_toWord_spec i hd_ne
            cases hhd : ((gen i) ^ d).toWord.head? with
            | none => exact absurd (List.head?_eq_none_iff.mp hhd) hne_w
            | some p =>
              have h1 := hh_w p hhd
              have h2 := hmem_d p (List.mem_of_head? hhd)
              rw [hz_eq.2] at h1
              exact hi1 (h2.symm.trans h1)
          · -- `z = z'`: `r = r'`, so `i = col r' = col r`!
            have hrr' : r = r' := by rw [← hz_eq.2, heq_z, hz'_eq.2]
            exact hi1 (hi_eq.trans (congrArg col hrr'.symm))
          · -- `z' < z`: `(axC z')⁻¹ * axC z = (gen i)^(-d)` ends with color `col (axIdx (z - 1)) = col rPrev`, so `i = col rPrev`!
            set s := (z - z').toNat
            have hs1 : 1 ≤ s := by omega
            have hzs : z' + (s : ℤ) = z := by omega
            rcases hax_prod z' s hs1 with ⟨hne_w, _, hl_w⟩
            have hdiff : (axC z')⁻¹ * axC (z' + (s : ℤ)) = (gen i) ^ (-d) := by
              rw [hzs, hz_eq.1, hz'_eq.1, hd, zpow_neg]; group
            rw [hdiff] at hne_w hl_w
            have hd_ne : -d ≠ 0 := fun h0 => hne_w (by rw [h0, zpow_zero, FreeGroup.toWord_one])
            have ⟨_, hmem_d⟩ := zpow_gen_toWord_spec i hd_ne
            cases hlt_p : ((gen i) ^ (-d)).toWord.getLast? with
            | none => exact absurd (List.getLast?_eq_none_iff.mp hlt_p) hne_w
            | some p =>
              have h1 := hl_w p hlt_p
              have h2 := hmem_d p (List.mem_of_getLast? hlt_p)
              have hz_prev : axIdx (z' + ((s - 1 : ℕ) : ℤ)) = rPrev := by
                have hze : z' + ((s - 1 : ℕ) : ℤ) = z - 1 := by omega
                rw [hze]
                apply Fin.ext
                dsimp [axIdx, rPrev, z]
                have hmod_eq : (t * (m : ℤ) + (r.1 : ℤ) - 1) % (m : ℤ) = ((r.1 + m - 1 : ℕ) : ℤ) % (m : ℤ) := by
                  have : t * (m : ℤ) + (r.1 : ℤ) - 1 = (m : ℤ) * (t - 1) + ((r.1 + m - 1 : ℕ) : ℤ) := by
                    have := r.isLt; push_cast [Nat.cast_sub (by omega : 1 ≤ r.1 + m)]; ring
                  rw [this, Int.mul_add_emod_self_left]
                rw [hmod_eq, ← Int.natCast_emod, Int.toNat_natCast]
              rw [hz_prev] at h1
              exact hi2 (h2.symm.trans h1)
      · cases hcon
    -- 4. Apply Lemma 5 to `(H, S_w)`, convert to `IsBernoulliTransform (shiftAct w)`, and conjugate back to `g`!
    have hSw_center : ∃ g₀ : FreeGen k, Sum.inl g₀ ∈ S_w := ⟨axCenter 0 ⟨0, by omega⟩, Or.inl ⟨0, ⟨0, by omega⟩, rfl⟩⟩
    have hBw_sub : IsBernoulliAction (H := H) (fun h x => shiftAct h.1 x) (mu hk2) :=
      lemma5_subtree_bernoulli hk2 H S_w hSw_inv hSw_conn hSw_center hSw_child
    have hBw : IsBernoulliTransform (shiftAct w) (mu hk2) :=
      isBernoulliTransform_of_subgroup_closure hk2 hw_ne1 hBw_sub
    have hBg := isBernoulliTransform_conj hBw
      (measurePreserving_shiftAct hk2 u) (measurePreserving_shiftAct hk2 u⁻¹)
      (fun x => by rw [← shiftAct_mul, mul_inv_cancel, shiftAct_one])
      (fun x => by rw [← shiftAct_mul, inv_mul_cancel, shiftAct_one])
    have hact_conj : (fun x => shiftAct u (shiftAct w (shiftAct u⁻¹ x))) = shiftAct g := by
      funext x; rw [← shiftAct_mul, ← shiftAct_mul, hconj]
    rwa [hact_conj] at hBg

end FreeGroupErgodic



