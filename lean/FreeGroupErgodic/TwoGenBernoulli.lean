-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FreeGroupErgodic.TreeBernoulli
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.MeasureTheory.Function.Floor
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Analysis.PSeries

/-!
# Proposition 7 — Cyclic Bernoulli Restrictions for Two Generators (`k = 2`)

Proves `prop7_two_gen_bernoulli`: for `k = 2`, every nonidentity element `g ∈ F_2` acts as a
Bernoulli transformation on `(SignSpace 2, mu hk2)`.

Structure:
- **Part A**: Binary expansion mod-0 isomorphism `(ℕ → Sign) ≃ᵐ (ℝ, unitMeasure)`, interval-split
  recoding `splitRecode` / `splitUnrecode`, single-block trigger recoding `blockRecode` /
  `blockUnrecode`, and the independent product representation `rawBlockLaw` → `jointBlockLaw`.
- **Part B**: `k = 2` initial-line + all-integer-parities continuous group isomorphism
  `(ℤ → Sign) × (FreeGen 2 → ℤ → Sign) ≃ SignSpace 2`, pushing `(fairProd ℤ) ⊗ allParityLaw`
  to `mu hk2` via Fourier uniqueness (`measure_eq_of_signChar_eq`).
- **Part C**: Axis propagation, off-path orbit partition, within-period trigger recoding,
  positive good-period probability via `∑ (j+1)^{-2} < ∞`, involution replacement preserving
  `recLaw` for every fixed incoming line, finite-interval forward induction yielding i.i.d.
  period symbols, almost-sure past-recovery inversion, and `prop7_two_gen_bernoulli`.
-/

@[expose] public section

open MeasureTheory Filter Topology
open scoped ENNReal BigOperators Classical

namespace FreeGroupErgodic

/-! ### Part A: Binary Expansion, Interval Split Recoding, and Block Trigger Recoding -/

/-- Generic mod-0 inversion helper: if `f` pushes `μ` to `ν`, `g ∘ f =ᵐ[μ] id`, and
`{b | f (g b) = b}` is measurable, then `g` pushes `ν` to `μ` and `f ∘ g =ᵐ[ν] id`. -/
lemma ae_right_inv_of_map_eq {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]
    {μ : Measure A} {ν : Measure B} {f : A → B} {g : B → A}
    (hf : Measurable f) (hg : Measurable g) (hmap : Measure.map f μ = ν)
    (hl : ∀ᵐ a ∂μ, g (f a) = a) (hmeas_eq : MeasurableSet {b : B | f (g b) = b}) :
    Measure.map g ν = μ ∧ ∀ᵐ b ∂ν, f (g b) = b := by
  constructor
  · rw [← hmap, Measure.map_map hg hf]
    have hcongr : Measure.map (g ∘ f) μ = Measure.map id μ :=
      Measure.map_congr hl
    rw [hcongr, Measure.map_id]
  · rw [← hmap, ae_map_iff hf.aemeasurable hmeas_eq]
    filter_upwards [hl] with a ha
    rw [ha]

/-- Uniform probability measure on `[0, 1) ⊆ ℝ`. -/
noncomputable def unitMeasure : Measure ℝ :=
  volume.restrict (Set.Ico (0 : ℝ) 1)

instance instIsProbabilityUnitMeasure : IsProbabilityMeasure unitMeasure := by
  constructor
  simp [unitMeasure, Real.volume_Ico]

lemma ae_mem_Ico_unitMeasure : ∀ᵐ u ∂unitMeasure, u ∈ Set.Ico (0 : ℝ) 1 :=
  ae_restrict_mem measurableSet_Ico

/-- Binary expansion `bitsToReal b = ∑' n, (if b n = 1 then 2⁻¹ ^ (n + 1) else 0)`. -/
noncomputable def bitsToReal (b : ℕ → Sign) : ℝ :=
  ∑' n : ℕ, if b n = 1 then (2 : ℝ)⁻¹ ^ (n + 1) else 0

/-- Binary digits of `u ∈ [0, 1)`: `realToBits u n = 1` iff `⌊u * 2^(n+1)⌋ % 2 = 1`. -/
noncomputable def realToBits (u : ℝ) (n : ℕ) : Sign :=
  if ⌊u * (2 : ℝ) ^ (n + 1)⌋ % 2 = 1 then 1 else 0

lemma summable_inv_two_pow_succ : Summable (fun n : ℕ => (2 : ℝ)⁻¹ ^ (n + 1)) := by
  have h : (fun n : ℕ => (2 : ℝ)⁻¹ ^ (n + 1)) = fun n => (2 : ℝ)⁻¹ * (2 : ℝ)⁻¹ ^ n := by
    funext n; rw [pow_succ']
  rw [h]
  exact (summable_geometric_of_lt_one (by positivity) (by norm_num)).mul_left _

lemma tsum_inv_two_pow_succ : (∑' n : ℕ, (2 : ℝ)⁻¹ ^ (n + 1)) = 1 := by
  have h : (fun n : ℕ => (2 : ℝ)⁻¹ ^ (n + 1)) = fun n => (2 : ℝ)⁻¹ * (2 : ℝ)⁻¹ ^ n := by
    funext n; rw [pow_succ']
  rw [h, tsum_mul_left, tsum_geometric_of_lt_one (by positivity) (by norm_num)]
  norm_num

lemma summable_bitsTerm (b : ℕ → Sign) :
    Summable (fun n : ℕ => if b n = 1 then (2 : ℝ)⁻¹ ^ (n + 1) else 0) := by
  refine Summable.of_nonneg_of_le (fun n => by split_ifs <;> positivity)
    (fun n => by split_ifs <;> [exact le_rfl; positivity]) summable_inv_two_pow_succ

lemma measurable_bitsToReal : Measurable bitsToReal := by
  have hlim : ∀ b : ℕ → Sign, Tendsto
      (fun N => ∑ n ∈ Finset.range N, if b n = 1 then (2 : ℝ)⁻¹ ^ (n + 1) else 0)
      atTop (𝓝 (bitsToReal b)) :=
    fun b => (summable_bitsTerm b).hasSum.tendsto_sum_nat
  refine measurable_of_tendsto_metrizable (fun N => ?_) (tendsto_pi_nhds.mpr hlim)
  refine Finset.measurable_sum (Finset.range N) fun n _ => ?_
  have h1 : Measurable (fun s : Sign => if s = 1 then (2 : ℝ)⁻¹ ^ (n + 1) else (0 : ℝ)) :=
    measurable_of_countable _
  exact h1.comp (measurable_pi_apply n)

lemma measurable_realToBits : Measurable realToBits := by
  have hfl0 : Measurable (Int.floor : ℝ → ℤ) := by
    intro s _
    have hpre : (Int.floor : ℝ → ℤ) ⁻¹' s = ⋃ k ∈ s, Set.Ico (k : ℝ) ((k : ℝ) + 1) := by
      ext x
      simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_Ico]
      exact ⟨fun hx => ⟨⌊x⌋, hx, Int.floor_le x, Int.lt_floor_add_one x⟩,
        fun ⟨k, hk, h1, h2⟩ => by rwa [Int.floor_eq_iff.mpr ⟨h1, h2⟩]⟩
    rw [hpre]
    exact MeasurableSet.biUnion s.to_countable fun _ _ => measurableSet_Ico
  refine Measurable.of_eval fun n => ?_
  have hmul : Measurable (fun u : ℝ => u * (2 : ℝ) ^ (n + 1)) :=
    measurable_id.mul_const _
  have hfl : Measurable (fun u : ℝ => ⌊u * (2 : ℝ) ^ (n + 1)⌋) :=
    hfl0.comp hmul
  have hpost : Measurable (fun z : ℤ => if z % 2 = 1 then (1 : Sign) else 0) :=
    measurable_of_countable _
  exact hpost.comp hfl

/-- Integer value of the first `m` binary digits `b 0, ..., b (m - 1)`. -/
def bitsPrefixVal (m : ℕ) (b : ℕ → Sign) : ℕ :=
  ∑ j ∈ Finset.range m, if b j = 1 then 2 ^ (m - 1 - j) else 0

lemma bitsPrefixVal_zero (b : ℕ → Sign) : bitsPrefixVal 0 b = 0 := rfl

lemma bitsPrefixVal_succ (m : ℕ) (b : ℕ → Sign) :
    bitsPrefixVal (m + 1) b = 2 * bitsPrefixVal m b + if b m = 1 then 1 else 0 := by
  unfold bitsPrefixVal
  rw [Finset.sum_range_succ, Finset.mul_sum]
  congr 1
  · refine Finset.sum_congr rfl fun j hj => ?_
    have hjm : j < m := Finset.mem_range.mp hj
    split_ifs
    · have hexp : m - j = (m - 1 - j) + 1 := by omega
      simp only [Nat.add_sub_cancel]
      rw [hexp, pow_succ']
    · simp
  · simp

lemma bitsPrefixVal_lt_pow (m : ℕ) (b : ℕ → Sign) : bitsPrefixVal m b < 2 ^ m := by
  induction m with
  | zero => simp [bitsPrefixVal]
  | succ m ih =>
    rw [bitsPrefixVal_succ, pow_succ']
    split_ifs <;> omega

lemma bitsToReal_mul_pow (m : ℕ) (b : ℕ → Sign) :
    bitsToReal b * (2 : ℝ) ^ m =
      (bitsPrefixVal m b : ℝ) + ∑' r : ℕ, if b (m + r) = 1 then (2 : ℝ)⁻¹ ^ (r + 1) else 0 := by
  unfold bitsToReal
  rw [← (summable_bitsTerm b).sum_add_tsum_nat_add m, add_mul]
  congr 1
  · rw [Finset.sum_mul, bitsPrefixVal, Nat.cast_sum]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hjm : j < m := Finset.mem_range.mp hj
    split_ifs
    · have hpow : (2 : ℝ) ^ m = (2 : ℝ) ^ (j + 1) * (2 : ℝ) ^ (m - 1 - j) := by
        rw [← pow_add]; congr 1; omega
      rw [hpow, inv_pow, ← mul_assoc, inv_mul_cancel₀ (by positivity), one_mul]
      push_cast; rfl
    · simp
  · rw [← tsum_mul_right]
    refine tsum_congr fun r => ?_
    rw [show r + m = m + r by omega]
    split_ifs
    · have hpow : (2 : ℝ)⁻¹ ^ (m + r + 1) = (2 : ℝ)⁻¹ ^ m * (2 : ℝ)⁻¹ ^ (r + 1) := by
        rw [← pow_add, add_assoc]
      rw [hpow, mul_right_comm, inv_pow, inv_mul_cancel₀ (by positivity), one_mul]
    · simp

lemma bitsTail_nonneg (m : ℕ) (b : ℕ → Sign) :
    0 ≤ ∑' r : ℕ, if b (m + r) = 1 then (2 : ℝ)⁻¹ ^ (r + 1) else 0 :=
  tsum_nonneg fun _ => by split_ifs <;> positivity

lemma bitsTail_lt_one (m : ℕ) (b : ℕ → Sign) (h0 : ∃ r : ℕ, b (m + r) = 0) :
    (∑' r : ℕ, if b (m + r) = 1 then (2 : ℝ)⁻¹ ^ (r + 1) else 0) < 1 := by
  rcases h0 with ⟨r0, hr0⟩
  have hs1 : Summable (fun r : ℕ => if b (m + r) = 1 then (2 : ℝ)⁻¹ ^ (r + 1) else 0) :=
    Summable.of_nonneg_of_le (fun _ => by split_ifs <;> positivity)
      (fun _ => by split_ifs <;> [exact le_rfl; positivity]) summable_inv_two_pow_succ
  rw [← tsum_inv_two_pow_succ]
  refine hs1.tsum_lt_tsum (i := r0) (fun r => by split_ifs <;> [exact le_rfl; positivity]) ?_
    summable_inv_two_pow_succ
  have hne : b (m + r0) ≠ 1 := by rw [hr0]; exact sign_one_ne_zero.symm
  simp only [hne, ↓reduceIte]
  positivity

lemma floor_bitsToReal_mul_pow {m : ℕ} {b : ℕ → Sign} (h0 : ∃ r : ℕ, b (m + r) = 0) :
    ⌊bitsToReal b * (2 : ℝ) ^ m⌋ = (bitsPrefixVal m b : ℤ) := by
  rw [bitsToReal_mul_pow]
  have h1 := bitsTail_nonneg m b
  have h2 := bitsTail_lt_one m b h0
  rw [Int.floor_eq_iff]
  push_cast
  constructor <;> linarith

lemma realToBits_bitsToReal_of_notEvOne {b : ℕ → Sign} (hb : ∀ N : ℕ, ∃ n ≥ N, b n = 0) :
    realToBits (bitsToReal b) = b := by
  funext n
  unfold realToBits
  have h0 : ∃ r : ℕ, b ((n + 1) + r) = 0 := by
    rcases hb (n + 1) with ⟨k, hk, hbk⟩
    exact ⟨k - (n + 1), by rwa [Nat.add_sub_cancel' hk]⟩
  rw [floor_bitsToReal_mul_pow h0, bitsPrefixVal_succ]
  rcases sign_cases (b n) with hbn | hbn
  · have hne : b n ≠ 1 := by rw [hbn]; exact sign_one_ne_zero.symm
    simp only [hne, ↓reduceIte, add_zero, Nat.cast_mul, Nat.cast_ofNat]
    have hmod : (2 * (bitsPrefixVal n b : ℤ)) % 2 = 0 := by omega
    rw [hmod]; simp [hbn]
  · simp only [hbn, ↓reduceIte, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
    have hmod : (2 * (bitsPrefixVal n b : ℤ) + 1) % 2 = 1 := by omega
    rw [hmod]; simp

lemma fairCoin_singleton (s : Sign) : fairCoin {s} = (2⁻¹ : ℝ≥0∞) := by
  rcases sign_cases s with rfl | rfl
  · simp [fairCoin, Measure.dirac_apply' _ (MeasurableSet.singleton _)]
  · simp [fairCoin, Measure.dirac_apply' _ (MeasurableSet.singleton _)]

lemma ae_notEvOne_fairProd : ∀ᵐ b ∂(fairProd ℕ), ∀ N : ℕ, ∃ n ≥ N, b n = 0 := by
  rw [ae_all_iff]
  intro N
  have hnull : fairProd ℕ {b : ℕ → Sign | ∀ n ≥ N, b n ≠ 0} = 0 := by
    apply le_antisymm _ bot_le
    have hle : ∀ m : ℕ, fairProd ℕ {b : ℕ → Sign | ∀ n ≥ N, b n ≠ 0} ≤ (2⁻¹ : ℝ≥0∞) ^ m := by
      intro m
      let S : Finset ℕ := Finset.Ico N (N + m)
      have hsub : {b : ℕ → Sign | ∀ n ≥ N, b n ≠ 0} ⊆ Set.pi (S : Set ℕ) (fun _ => ({1} : Set Sign)) := by
        intro b hb n hn
        have hnN : n ≥ N := (Finset.mem_Ico.mp hn).1
        rcases sign_cases (b n) with h0 | h1
        · exact absurd h0 (hb n hnN)
        · exact h1
      calc fairProd ℕ {b : ℕ → Sign | ∀ n ≥ N, b n ≠ 0}
          ≤ fairProd ℕ (Set.pi (S : Set ℕ) (fun _ => ({1} : Set Sign))) := measure_mono hsub
        _ = ∏ _ ∈ S, fairCoin {1} :=
            Measure.infinitePi_pi (μ := fun _ : ℕ => fairCoin) (fun _ _ => MeasurableSet.singleton _)
        _ = (2⁻¹ : ℝ≥0∞) ^ m := by
            simp [fairCoin_singleton, S, Nat.card_Ico]
    have htend : Tendsto (fun m : ℕ => (2⁻¹ : ℝ≥0∞) ^ m) atTop (𝓝 0) :=
      ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num)
    exact ge_of_tendsto' htend hle
  rw [ae_iff]
  convert hnull using 2
  ext b; simp

lemma fairProd_bitsPrefixVal_lt (m k : ℕ) (hk : k ≤ 2 ^ m) :
    fairProd ℕ {b : ℕ → Sign | bitsPrefixVal m b < k} = (k : ℝ≥0∞) * (2⁻¹ : ℝ≥0∞) ^ m := by
  induction m generalizing k with
  | zero =>
    have hk01 : k = 0 ∨ k = 1 := by simp at hk; omega
    rcases hk01 with rfl | rfl
    · simp [bitsPrefixVal]
    · simp [bitsPrefixVal]
  | succ m ih =>
    -- Split `k = 2 * q + r` with `r = k % 2 ∈ {0, 1}`!
    set q := k / 2
    have hq_le : q ≤ 2 ^ m := by rw [pow_succ'] at hk; omega
    by_cases heven : k % 2 = 0
    · have hk2q : k = 2 * q := by omega
      have hset : {b : ℕ → Sign | bitsPrefixVal (m + 1) b < k} =
          {b : ℕ → Sign | bitsPrefixVal m b < q} := by
        ext b
        simp only [Set.mem_ofPred_eq, bitsPrefixVal_succ, hk2q]
        split_ifs <;> omega
      rw [hset, ih q hq_le, hk2q, pow_succ']
      push_cast
      rw [mul_comm (2 : ℝ≥0∞) (q : ℝ≥0∞), mul_assoc (q : ℝ≥0∞), ← mul_assoc (2 : ℝ≥0∞),
        ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_mul]
    · have hk2q1 : k = 2 * q + 1 := by omega
      have hq1_le : q + 1 ≤ 2 ^ m := by rw [pow_succ'] at hk; omega
      have hset : {b : ℕ → Sign | bitsPrefixVal (m + 1) b < k} =
          {b : ℕ → Sign | bitsPrefixVal m b < q} ∪
          ({b : ℕ → Sign | bitsPrefixVal m b = q} ∩ {b : ℕ → Sign | b m = 0}) := by
        ext b
        simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_inter_iff, bitsPrefixVal_succ, hk2q1]
        rcases sign_cases (b m) with h0 | h1
        · rw [h0]
          simp only [show ((0 : Sign) = 1) = False from by decide, ↓reduceIte, add_zero, and_true]
          omega
        · rw [h1]
          simp only [↓reduceIte, show ((1 : Sign) = 0) = False from by decide, and_false, or_false]
          omega
      have hdisj : Disjoint {b : ℕ → Sign | bitsPrefixVal m b < q}
          ({b : ℕ → Sign | bitsPrefixVal m b = q} ∩ {b : ℕ → Sign | b m = 0}) := by
        rw [Set.disjoint_left]
        rintro b hb1 ⟨hb2, _⟩; exact absurd hb2 (ne_of_lt hb1)
      -- Both `bitsPrefixVal m b` and `b m` are independent cylinders!
      have hmeas_eq_q : MeasurableSet ({b : ℕ → Sign | bitsPrefixVal m b = q} ∩ {b : ℕ → Sign | b m = 0}) := by
        have h1 : Measurable (bitsPrefixVal m) := by
          unfold bitsPrefixVal
          refine Finset.measurable_sum (Finset.range m) fun j _ => ?_
          exact (measurable_of_countable (fun s : Sign => if s = 1 then 2 ^ (m - 1 - j) else 0)).comp
            (measurable_pi_apply j)
        exact (h1 (MeasurableSet.singleton q)).inter ((measurable_pi_apply m) (MeasurableSet.singleton 0))
      -- Compute the measure of `{b | bitsPrefixVal m b = q ∧ b m = 0}` via finite cylinder decomposition!
      -- Wait: `bitsPrefixVal m b = q` is a SINGLE `(Finset.range m)` cylinder!
      -- Even simpler: compute `fairProd ℕ (A ∩ {b | b m = 0}) = fairProd ℕ A * 2⁻¹` for ANY `Finset.range m`-determined set `A`!
      have hcyl : ∀ (A : Set (ℕ → Sign)), MeasurableSet A →
          (∀ b₁ b₂, (∀ j < m, b₁ j = b₂ j) → (b₁ ∈ A ↔ b₂ ∈ A)) →
          fairProd ℕ (A ∩ {b : ℕ → Sign | b m = 0}) = fairProd ℕ A * (2⁻¹ : ℝ≥0∞) := by
        intro A hA hdet
        -- Compare with `A ∩ {b | b m = 1}` using coordinate flip at `m`!
        let flip : (ℕ → Sign) → (ℕ → Sign) := fun b n => if n = m then b n + 1 else b n
        have hflip_meas : Measurable flip := by
          refine Measurable.of_eval fun n => ?_
          by_cases hnm : n = m
          · subst hnm
            change Measurable (fun b : ℕ → Sign => if n = n then b n + 1 else b n)
            simp only [↓reduceIte]
            exact (measurable_of_countable (fun s : Sign => s + 1)).comp (measurable_pi_apply n)
          · change Measurable (fun b : ℕ → Sign => if n = m then b n + 1 else b n)
            simp only [hnm, ↓reduceIte]
            exact measurable_pi_apply n
        have hflip_mp : MeasurePreserving flip (fairProd ℕ) (fairProd ℕ) := by
          refine ⟨hflip_meas, ?_⟩
          have : IsProbabilityMeasure (Measure.map flip (fairProd ℕ)) := by
            constructor
            rw [Measure.map_apply hflip_meas MeasurableSet.univ, Set.preimage_univ, measure_univ]
          refine Measure.eq_infinitePi (μ := fun _ : ℕ => fairCoin) fun s t ht => ?_
          rw [Measure.map_apply hflip_meas (MeasurableSet.pi s.countable_toSet ht)]
          have hpre : flip ⁻¹' Set.pi (s : Set ℕ) t =
              Set.pi (s : Set ℕ) (fun n => if n = m then (fun z => z + 1) ⁻¹' t n else t n) := by
            ext b; simp only [Set.mem_preimage, Set.mem_pi, Finset.mem_coe, flip]
            refine forall₂_congr fun n _ => ?_; split_ifs <;> rfl
          rw [hpre, fairProd, Measure.infinitePi_pi (μ := fun _ : ℕ => fairCoin) (fun n hn => by
            split_ifs
            · exact (measurable_of_countable _ (ht n hn))
            · exact ht n hn)]
          refine Finset.prod_congr rfl fun n _ => ?_
          split_ifs with hnm
          · have hadd1 : Measure.map (fun z : Sign => z + 1) fairCoin = fairCoin := by
              ext U hU
              rw [Measure.map_apply (measurable_of_countable _) hU]
              simp only [fairCoin, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply,
                Measure.dirac_apply' _ ((measurable_of_countable _) hU),
                Measure.dirac_apply' _ hU, Set.indicator_apply, Set.mem_preimage, zero_add,
                sign_one_add_one, Pi.one_apply]
              rw [add_comm]
            rw [← Measure.map_apply (measurable_of_countable _) (ht n ‹_›), hadd1]
          · rfl
        have hpre_eq : flip ⁻¹' (A ∩ {b : ℕ → Sign | b m = 0}) = A ∩ {b : ℕ → Sign | b m = 1} := by
          ext b
          simp only [Set.mem_preimage, Set.mem_inter_iff, Set.mem_ofPred_eq, flip, ↓reduceIte]
          have hA_iff : flip b ∈ A ↔ b ∈ A := hdet (flip b) b fun j hj => by
            simp [flip, Nat.ne_of_lt hj]
          rw [hA_iff]
          refine and_congr_right fun _ => ?_
          rcases sign_cases (b m) with h | h <;> simp [h, sign_one_add_one]
        have hmeas_A0 : MeasurableSet (A ∩ {b : ℕ → Sign | b m = 0}) :=
          hA.inter ((measurable_pi_apply m) (MeasurableSet.singleton 0))
        have heq_m : fairProd ℕ (A ∩ {b : ℕ → Sign | b m = 0}) =
            fairProd ℕ (A ∩ {b : ℕ → Sign | b m = 1}) := by
          rw [← hpre_eq, hflip_mp.measure_preimage hmeas_A0.nullMeasurableSet]
        have hunion : A = (A ∩ {b : ℕ → Sign | b m = 0}) ∪ (A ∩ {b : ℕ → Sign | b m = 1}) := by
          ext b; simp only [Set.mem_union, Set.mem_inter_iff, Set.mem_ofPred_eq]
          constructor
          · intro hb; rcases sign_cases (b m) with h | h <;> [exact Or.inl ⟨hb, h⟩; exact Or.inr ⟨hb, h⟩]
          · rintro (⟨hb, _⟩ | ⟨hb, _⟩) <;> exact hb
        have hdisj01 : Disjoint (A ∩ {b : ℕ → Sign | b m = 0}) (A ∩ {b : ℕ → Sign | b m = 1}) := by
          rw [Set.disjoint_left]; rintro b ⟨_, h0⟩ ⟨_, h1⟩; exact sign_one_ne_zero (h1.symm.trans h0)
        have hsum : fairProd ℕ A = 2 * fairProd ℕ (A ∩ {b : ℕ → Sign | b m = 0}) := by
          conv_lhs => rw [hunion]
          rw [measure_union hdisj01 (hA.inter ((measurable_pi_apply m) (MeasurableSet.singleton 1))),
            ← heq_m, two_mul]
        rw [hsum, mul_comm (2 : ℝ≥0∞), mul_assoc,
          ENNReal.mul_inv_cancel (by norm_num) (by norm_num), mul_one]
      have hmeas_lt_q : MeasurableSet {b : ℕ → Sign | bitsPrefixVal m b < q} := by
        have h1 : Measurable (bitsPrefixVal m) := by
          unfold bitsPrefixVal
          refine Finset.measurable_sum (Finset.range m) fun j _ => ?_
          exact (measurable_of_countable (fun s : Sign => if s = 1 then 2 ^ (m - 1 - j) else 0)).comp
            (measurable_pi_apply j)
        exact h1 (measurableSet_Iio)
      have hmeas_eq_q0 : MeasurableSet {b : ℕ → Sign | bitsPrefixVal m b = q} := by
        have h1 : Measurable (bitsPrefixVal m) := by
          unfold bitsPrefixVal
          refine Finset.measurable_sum (Finset.range m) fun j _ => ?_
          exact (measurable_of_countable (fun s : Sign => if s = 1 then 2 ^ (m - 1 - j) else 0)).comp
            (measurable_pi_apply j)
        exact h1 (MeasurableSet.singleton q)
      have hval_eq_q : fairProd ℕ {b : ℕ → Sign | bitsPrefixVal m b = q} = (2⁻¹ : ℝ≥0∞) ^ m := by
        have hun : {b : ℕ → Sign | bitsPrefixVal m b < q + 1} =
            {b : ℕ → Sign | bitsPrefixVal m b < q} ∪ {b : ℕ → Sign | bitsPrefixVal m b = q} := by
          ext b; simp only [Set.mem_ofPred_eq, Set.mem_union]; omega
        have hd : Disjoint {b : ℕ → Sign | bitsPrefixVal m b < q} {b : ℕ → Sign | bitsPrefixVal m b = q} := by
          rw [Set.disjoint_left]; intro b h1 h2; exact absurd h2 (ne_of_lt h1)
        have h1 := ih (q + 1) hq1_le
        rw [hun, measure_union hd hmeas_eq_q0, ih q hq_le] at h1
        have hfin : ((q : ℝ≥0∞) * (2⁻¹ : ℝ≥0∞) ^ m) ≠ ⊤ := by
          refine ENNReal.mul_ne_top (ENNReal.natCast_ne_top q) (ENNReal.pow_ne_top (by norm_num))
        rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul] at h1
        exact (ENNReal.add_right_inj hfin).mp h1
      rw [hset, measure_union hdisj hmeas_eq_q, ih q hq_le,
        hcyl {b : ℕ → Sign | bitsPrefixVal m b = q} hmeas_eq_q0 (fun b₁ b₂ h => by
          have : bitsPrefixVal m b₁ = bitsPrefixVal m b₂ := by
            unfold bitsPrefixVal
            refine Finset.sum_congr rfl fun j hj => by rw [h j (Finset.mem_range.mp hj)]
          simp [this]),
        hval_eq_q, hk2q1, pow_succ']
      push_cast
      rw [add_mul, one_mul, mul_comm (2 : ℝ≥0∞) (q : ℝ≥0∞), mul_assoc (q : ℝ≥0∞),
        ← mul_assoc (2 : ℝ≥0∞), ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_mul,
        mul_comm ((2⁻¹ : ℝ≥0∞) ^ m)]

lemma map_bitsToReal_fairProd : Measure.map bitsToReal (fairProd ℕ) = unitMeasure := by
  have hprob : IsProbabilityMeasure (Measure.map bitsToReal (fairProd ℕ)) := by
    constructor
    rw [Measure.map_apply measurable_bitsToReal MeasurableSet.univ, Set.preimage_univ, measure_univ]
  have hdyadic : ∀ (m k : ℕ), k ≤ 2 ^ m →
      Measure.map bitsToReal (fairProd ℕ) (Set.Iio ((k : ℝ) / (2 : ℝ) ^ m)) =
        unitMeasure (Set.Iio ((k : ℝ) / (2 : ℝ) ^ m)) := by
    intro m k hk
    rw [Measure.map_apply measurable_bitsToReal measurableSet_Iio]
    have hae_eq : {b : ℕ → Sign | bitsToReal b < (k : ℝ) / (2 : ℝ) ^ m} =ᵐ[fairProd ℕ]
        {b : ℕ → Sign | bitsPrefixVal m b < k} := by
      filter_upwards [ae_notEvOne_fairProd] with b hb
      have hpos : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
      rw [lt_div_iff₀ hpos, bitsToReal_mul_pow]
      have h0 : ∃ r : ℕ, b (m + r) = 0 := by
        rcases hb m with ⟨n, hn, hbn⟩
        exact ⟨n - m, by rwa [Nat.add_sub_cancel' hn]⟩
      have ht1 := bitsTail_nonneg m b
      have ht2 := bitsTail_lt_one m b h0
      constructor
      · intro hlt
        have hlt' : (bitsPrefixVal m b : ℝ) < (k : ℝ) := by linarith
        exact_mod_cast hlt'
      · intro hlt
        have hle : (bitsPrefixVal m b : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast hlt
        linarith
    have hpre_eq : bitsToReal ⁻¹' Set.Iio ((k : ℝ) / (2 : ℝ) ^ m) =
        {b : ℕ → Sign | bitsToReal b < (k : ℝ) / (2 : ℝ) ^ m} := rfl
    rw [hpre_eq, measure_congr hae_eq, fairProd_bitsPrefixVal_lt m k hk]
    have hle1 : (k : ℝ) / (2 : ℝ) ^ m ≤ 1 := by
      rw [div_le_one (by positivity)]; exact_mod_cast hk
    have hnn : 0 ≤ (k : ℝ) / (2 : ℝ) ^ m := by positivity
    simp only [unitMeasure, Measure.restrict_apply measurableSet_Iio]
    have hinter : Set.Iio ((k : ℝ) / (2 : ℝ) ^ m) ∩ Set.Ico (0 : ℝ) 1 =
        Set.Ico (0 : ℝ) ((k : ℝ) / (2 : ℝ) ^ m) := by
      ext y; simp only [Set.mem_inter_iff, Set.mem_Iio, Set.mem_Ico]
      constructor
      · rintro ⟨h1, h2, _⟩; exact ⟨h2, h1⟩
      · rintro ⟨h1, h2⟩; exact ⟨h2, h1, lt_of_lt_of_le h2 hle1⟩
    rw [hinter, Real.volume_Ico, sub_zero, div_eq_mul_inv, ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_natCast, ENNReal.ofReal_inv_of_pos (by positivity),
      ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_ofNat, ENNReal.inv_pow]
  have hIio : ∀ x : ℝ, Measure.map bitsToReal (fairProd ℕ) (Set.Iio x) = unitMeasure (Set.Iio x) := by
    intro x
    by_cases hx0 : x ≤ 0
    · rw [Measure.map_apply measurable_bitsToReal measurableSet_Iio]
      have hempty : bitsToReal ⁻¹' Set.Iio x = ∅ := by
        ext b; simp only [Set.mem_preimage, Set.mem_Iio, Set.mem_empty_iff_false, iff_false, not_lt]
        have hnn : 0 ≤ bitsToReal b := tsum_nonneg fun _ => by split_ifs <;> positivity
        linarith
      rw [hempty, measure_empty]
      simp only [unitMeasure, Measure.restrict_apply measurableSet_Iio]
      have hinter : Set.Iio x ∩ Set.Ico (0 : ℝ) 1 = ∅ := by
        ext y; simp only [Set.mem_inter_iff, Set.mem_Iio, Set.mem_Ico, Set.mem_empty_iff_false,
          iff_false, not_and]; intro h1 h2 _; linarith
      rw [hinter, measure_empty]
    · push Not at hx0
      by_cases hx1 : 1 ≤ x
      · rw [Measure.map_apply measurable_bitsToReal measurableSet_Iio]
        have hfull : bitsToReal ⁻¹' Set.Iio x =ᵐ[fairProd ℕ] Set.univ := by
          filter_upwards [ae_notEvOne_fairProd] with b hb
          change (bitsToReal b < x) ↔ True
          rw [iff_true]
          have hlt1 : bitsToReal b < 1 := by
            have h0 := bitsToReal_mul_pow 0 b
            simp only [pow_zero, mul_one, bitsPrefixVal_zero, Nat.cast_zero, zero_add] at h0
            rw [h0]
            rcases hb 0 with ⟨n, _, hbn⟩
            simpa using bitsTail_lt_one 0 b ⟨n, by simpa using hbn⟩
          linarith
        rw [measure_congr hfull, measure_univ]
        simp only [unitMeasure, Measure.restrict_apply measurableSet_Iio]
        have hinter : Set.Iio x ∩ Set.Ico (0 : ℝ) 1 = Set.Ico (0 : ℝ) 1 :=
          Set.inter_eq_right.mpr fun y hy => lt_of_lt_of_le hy.2 hx1
        rw [hinter, Real.volume_Ico]; simp
      · push Not at hx1
        let k (m : ℕ) : ℕ := Nat.ceil (x * (2 : ℝ) ^ m) - 1
        let d (m : ℕ) : ℝ := (k m : ℝ) / (2 : ℝ) ^ m
        have hceil_pos : ∀ m : ℕ, 1 ≤ Nat.ceil (x * (2 : ℝ) ^ m) := fun m =>
          Nat.one_le_iff_ne_zero.mpr (mt Nat.ceil_eq_zero.mp (not_le_of_gt (by positivity)))
        have hk_le : ∀ m : ℕ, k m ≤ 2 ^ m := fun m => by
          have h1 : Nat.ceil (x * (2 : ℝ) ^ m) ≤ 2 ^ m :=
            Nat.ceil_le.mpr (by
              have : x * (2 : ℝ) ^ m ≤ 1 * (2 : ℝ) ^ m := by nlinarith [show (0 : ℝ) < (2 : ℝ) ^ m by positivity]
              simpa using this)
          dsimp [k]; omega
        have hd_lt : ∀ m : ℕ, d m < x := fun m => by
          dsimp [d, k]
          rw [div_lt_iff₀ (by positivity)]
          have h1 := hceil_pos m
          have hlt : ((Nat.ceil (x * (2 : ℝ) ^ m) - 1 : ℕ) : ℝ) < x * (2 : ℝ) ^ m := by
            have : Nat.ceil (x * (2 : ℝ) ^ m) - 1 < Nat.ceil (x * (2 : ℝ) ^ m) := by omega
            exact Nat.lt_ceil.mp this
          exact hlt
        have hd_mono : Monotone d := monotone_nat_of_le_succ fun m => by
          dsimp [d]
          rw [pow_succ', div_le_div_iff₀ (by positivity) (by positivity)]
          have h2 : 2 * k m ≤ k (m + 1) := by
            have hlt : (k m : ℝ) < x * (2 : ℝ) ^ m := by
              have := hd_lt m; dsimp [d] at this; exact (div_lt_iff₀ (by positivity)).mp this
            have hlt2 : ((2 * k m : ℕ) : ℝ) < x * (2 : ℝ) ^ (m + 1) := by
              push_cast; rw [pow_succ']; linarith
            have hceil2 : 2 * k m < Nat.ceil (x * (2 : ℝ) ^ (m + 1)) := Nat.lt_ceil.mpr hlt2
            dsimp [k] at hceil2 ⊢; omega
          have h2R : (2 : ℝ) * (k m : ℝ) ≤ (k (m + 1) : ℝ) := by exact_mod_cast h2
          nlinarith [show (0 : ℝ) < (2 : ℝ) ^ m by positivity]
        have hd_union : Set.Iio x = ⋃ m : ℕ, Set.Iio (d m) := by
          ext y
          simp only [Set.mem_Iio, Set.mem_iUnion]
          constructor
          · intro hy
            have hpos : 0 < x - y := sub_pos.mpr hy
            rcases exists_pow_lt_of_lt_one hpos (show (2 : ℝ)⁻¹ < 1 by norm_num) with ⟨m, hm⟩
            refine ⟨m, ?_⟩
            have hge : x * (2 : ℝ) ^ m ≤ (k m : ℝ) + 1 := by
              have h1 := hceil_pos m
              have hcast : (k m : ℝ) + 1 = (Nat.ceil (x * (2 : ℝ) ^ m) : ℝ) := by
                dsimp [k]; exact_mod_cast Nat.sub_add_cancel h1
              rw [hcast]; exact Nat.le_ceil _
            have hdm : x - (2 : ℝ)⁻¹ ^ m ≤ d m := by
              dsimp [d]
              rw [le_div_iff₀ (by positivity), sub_mul, inv_pow, inv_mul_cancel₀ (by positivity)]
              linarith
            linarith
          · rintro ⟨m, hm⟩; exact lt_trans hm (hd_lt m)
        have hmono_set : Monotone (fun m => Set.Iio (d m)) := fun _ _ h => Set.Iio_subset_Iio (hd_mono h)
        rw [hd_union, Monotone.measure_iUnion hmono_set, Monotone.measure_iUnion hmono_set]
        congr 1; funext m
        exact hdyadic m (k m) (hk_le m)
  refine Measure.ext_of_generateFrom_of_iUnion (Set.range (Set.Iio : ℝ → Set ℝ))
      (fun n : ℕ => Set.Iio (n : ℝ)) ?_ ?_ ?_ (fun n => ⟨(n : ℝ), rfl⟩)
      (fun n => measure_ne_top _ _) ?_
  · rw [BorelSpace.measurable_eq (α := ℝ), borel_eq_generateFrom_Iio ℝ]
  · rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩ _
    exact ⟨min a b, by ext x; simp⟩
  · ext y; simp only [Set.mem_iUnion, Set.mem_Iio, Set.mem_univ, iff_true]
    exact exists_nat_gt y
  · rintro _ ⟨x, rfl⟩
    exact hIio x

lemma bitsToReal_realToBits_iso :
    MeasurePreserving bitsToReal (fairProd ℕ) unitMeasure ∧
    MeasurePreserving realToBits unitMeasure (fairProd ℕ) ∧
    (∀ᵐ b ∂(fairProd ℕ), realToBits (bitsToReal b) = b) ∧
    (∀ᵐ u ∂unitMeasure, bitsToReal (realToBits u) = u) := by
  have h1 : Measure.map bitsToReal (fairProd ℕ) = unitMeasure := map_bitsToReal_fairProd
  have hl : ∀ᵐ b ∂(fairProd ℕ), realToBits (bitsToReal b) = b := by
    filter_upwards [ae_notEvOne_fairProd] with b hb
    exact realToBits_bitsToReal_of_notEvOne hb
  have hmeas_eq : MeasurableSet {u : ℝ | bitsToReal (realToBits u) = u} :=
    measurableSet_eq_fun (measurable_bitsToReal.comp measurable_realToBits) measurable_id
  have ⟨h2, hr⟩ := ae_right_inv_of_map_eq measurable_bitsToReal measurable_realToBits h1 hl hmeas_eq
  exact ⟨⟨measurable_bitsToReal, h1⟩, ⟨measurable_realToBits, h2⟩, hl, hr⟩

/-- Bernoulli measure on `Bool` with `P(true) = q`, `P(false) = 1 - q` (for `q ∈ [0, 1]`). -/
noncomputable def bernMeas (q : ℝ) : Measure Bool :=
  ENNReal.ofReal q • Measure.dirac true + ENNReal.ofReal (1 - q) • Measure.dirac false

lemma isProbabilityMeasure_bernMeas {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    IsProbabilityMeasure (bernMeas q) := by
  constructor
  simp only [bernMeas, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply,
    Measure.dirac_apply_of_mem (Set.mem_univ _), smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_add hq0 (sub_nonneg.mpr hq1), add_sub_cancel, ENNReal.ofReal_one]

/-- Split a uniform `[0, 1)` variable at threshold `q ∈ [0, 1]` into `(flag, residual uniform)`. -/
noncomputable def splitRecode (q u : ℝ) : Bool × ℝ :=
  if u < q then (true, u / q) else (false, (u - q) / (1 - q))

/-- Inverse of `splitRecode q`: combine `(flag, residual uniform)` into `[0, 1)`. -/
noncomputable def splitUnrecode (q : ℝ) (fv : Bool × ℝ) : ℝ :=
  if fv.1 then q * fv.2 else q + (1 - q) * fv.2

lemma measurable_splitRecode (q : ℝ) : Measurable (splitRecode q) := by
  unfold splitRecode
  refine Measurable.ite (measurableSet_Iio) ?_ ?_
  · exact measurable_const.prodMk (measurable_id.div_const q)
  · exact measurable_const.prodMk ((measurable_id.sub_const q).div_const (1 - q))

lemma measurable_splitUnrecode (q : ℝ) : Measurable (splitUnrecode q) := by
  unfold splitUnrecode
  refine Measurable.ite ((measurable_fst (MeasurableSet.singleton true))) ?_ ?_
  · exact measurable_const.mul measurable_snd
  · exact measurable_const.add (measurable_const.mul measurable_snd)

lemma splitRecode_splitUnrecode_iso {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    MeasurePreserving (splitRecode q) unitMeasure ((bernMeas q).prod unitMeasure) ∧
    MeasurePreserving (splitUnrecode q) ((bernMeas q).prod unitMeasure) unitMeasure ∧
    (∀ᵐ u ∂unitMeasure, splitUnrecode q (splitRecode q u) = u) ∧
    (∀ᵐ fv ∂((bernMeas q).prod unitMeasure), splitRecode q (splitUnrecode q fv) = fv) := by
  have : IsProbabilityMeasure (bernMeas q) := isProbabilityMeasure_bernMeas hq0 hq1
  have hmap_un : Measure.map (splitUnrecode q) ((bernMeas q).prod unitMeasure) = unitMeasure := by
    ext S hS
    rw [Measure.map_apply (measurable_splitUnrecode q) hS,
      Measure.prod_apply ((measurable_splitUnrecode q) hS)]
    have hdirac_int : ∀ (f : Bool → ℝ≥0∞),
        ∫⁻ b, f b ∂(bernMeas q) = ENNReal.ofReal q * f true + ENNReal.ofReal (1 - q) * f false := by
      intro f
      simp [bernMeas, lintegral_add_measure, lintegral_smul_measure, lintegral_dirac]
    rw [hdirac_int]
    have hpiece1 : ENNReal.ofReal q *
        unitMeasure (Prod.mk true ⁻¹' (splitUnrecode q ⁻¹' S)) =
        volume (S ∩ Set.Ico (0 : ℝ) q) := by
      by_cases hq : q = 0
      · subst hq; simp
      · have hqp : 0 < q := lt_of_le_of_ne hq0 (Ne.symm hq)
        have hmeas_pre : MeasurableSet (Prod.mk true ⁻¹' (splitUnrecode q ⁻¹' S)) :=
          (measurable_splitUnrecode q hS).preimage (measurable_const.prodMk measurable_id)
        have hset : Prod.mk true ⁻¹' (splitUnrecode q ⁻¹' S) ∩ Set.Ico (0 : ℝ) 1 =
            (fun v : ℝ => q * v) ⁻¹' (S ∩ Set.Ico (0 : ℝ) q) := by
          ext v; simp only [Set.mem_inter_iff, Set.mem_preimage, splitUnrecode, ↓reduceIte,
            Set.mem_Ico]
          constructor
          · rintro ⟨h1, h2, h3⟩
            exact ⟨h1, mul_nonneg hq0 h2, by nlinarith⟩
          · rintro ⟨h1, h2, h3⟩
            exact ⟨h1, nonneg_of_mul_nonneg_right h2 hqp, by nlinarith⟩
        rw [unitMeasure, Measure.restrict_apply hmeas_pre,
          hset, Real.volume_preimage_mul_left hqp.ne', abs_of_pos (inv_pos.mpr hqp),
          ← mul_assoc, ← ENNReal.ofReal_mul hq0, mul_inv_cancel₀ hqp.ne', ENNReal.ofReal_one, one_mul]
    have hpiece2 : ENNReal.ofReal (1 - q) *
        unitMeasure (Prod.mk false ⁻¹' (splitUnrecode q ⁻¹' S)) =
        volume (S ∩ Set.Ico q 1) := by
      by_cases hq : q = 1
      · subst hq; simp
      · have h1qp : 0 < 1 - q := by linarith [lt_of_le_of_ne hq1 hq]
        have hmeas_pre : MeasurableSet (Prod.mk false ⁻¹' (splitUnrecode q ⁻¹' S)) :=
          (measurable_splitUnrecode q hS).preimage (measurable_const.prodMk measurable_id)
        have hset : Prod.mk false ⁻¹' (splitUnrecode q ⁻¹' S) ∩ Set.Ico (0 : ℝ) 1 =
            (fun v : ℝ => (1 - q) * v) ⁻¹' ((fun y : ℝ => q + y) ⁻¹' (S ∩ Set.Ico q 1)) := by
          ext v; simp only [Set.mem_inter_iff, Set.mem_preimage, splitUnrecode, Bool.false_eq_true,
            ↓reduceIte, Set.mem_Ico]
          constructor
          · rintro ⟨h1, h2, h3⟩
            exact ⟨h1, by nlinarith, by nlinarith⟩
          · rintro ⟨h1, h2, h3⟩
            exact ⟨h1, nonneg_of_mul_nonneg_right (by linarith) h1qp, by nlinarith⟩
        rw [unitMeasure, Measure.restrict_apply hmeas_pre,
          hset, Real.volume_preimage_mul_left h1qp.ne', abs_of_pos (inv_pos.mpr h1qp),
          ← mul_assoc, ← ENNReal.ofReal_mul (le_of_lt h1qp), mul_inv_cancel₀ h1qp.ne',
          ENNReal.ofReal_one, one_mul, measure_preimage_add]
    rw [hpiece1, hpiece2, unitMeasure, Measure.restrict_apply hS]
    have hdisj : Disjoint (S ∩ Set.Ico (0 : ℝ) q) (S ∩ Set.Ico q 1) := by
      rw [Set.disjoint_left]; rintro y ⟨_, _, h1⟩ ⟨_, h2, _⟩; linarith
    have hunion : (S ∩ Set.Ico (0 : ℝ) q) ∪ (S ∩ Set.Ico q 1) = S ∩ Set.Ico (0 : ℝ) 1 := by
      rw [← Set.inter_union_distrib_left, Set.Ico_union_Ico_eq_Ico hq0 hq1]
    rw [← measure_union hdisj (hS.inter measurableSet_Ico), hunion]
  have hl_un : ∀ᵐ fv ∂((bernMeas q).prod unitMeasure), splitRecode q (splitUnrecode q fv) = fv := by
    have h1 : ∀ᵐ b ∂(bernMeas q), (b = true → 0 < q) ∧ (b = false → q < 1) := by
      rw [ae_iff]
      have hsub : {b : Bool | ¬((b = true → 0 < q) ∧ (b = false → q < 1))} ⊆
          (if q = 0 then {true} else ∅) ∪ (if q = 1 then {false} else ∅) := by
        intro b hb
        simp only [Set.mem_ofPred_eq, not_and, not_imp, not_lt] at hb
        cases b
        · simp only [Bool.false_eq_true, IsEmpty.forall_iff, true_implies] at hb
          have hqeq : q = 1 := le_antisymm hq1 hb.2
          simp [hqeq]
        · simp only [true_implies] at hb
          by_cases h0 : 0 < q
          · exact absurd (hb h0) (by simp)
          · have hqeq : q = 0 := le_antisymm (not_lt.mp h0) hq0
            simp [hqeq]
      refine measure_mono_null hsub ?_
      refine measure_union_null ?_ ?_
      · split_ifs with h0
        · subst h0; simp [bernMeas, Measure.dirac_apply' _ (MeasurableSet.singleton _)]
        · simp
      · split_ifs with h1
        · subst h1; simp [bernMeas, Measure.dirac_apply' _ (MeasurableSet.singleton _)]
        · simp
    have hprod_ae : ∀ᵐ fv ∂((bernMeas q).prod unitMeasure),
        ((fv.1 = true → 0 < q) ∧ (fv.1 = false → q < 1)) ∧ fv.2 ∈ Set.Ico (0 : ℝ) 1 :=
      (Measure.quasiMeasurePreserving_fst.ae h1).and
        (Measure.quasiMeasurePreserving_snd.ae ae_mem_Ico_unitMeasure)
    filter_upwards [hprod_ae] with ⟨b, v⟩ ⟨⟨hb1, hb2⟩, hv0, hv1⟩
    cases b
    · have hlt1 : q < 1 := hb2 rfl
      have hge : ¬(q + (1 - q) * v < q) := not_lt.mpr (by nlinarith)
      simp only [splitUnrecode, Bool.false_eq_true, ↓reduceIte, splitRecode, hge, Prod.mk.injEq,
        true_and]
      have hne : 1 - q ≠ 0 := by linarith
      field_simp [hne]; ring
    · have hgt0 : 0 < q := hb1 rfl
      have hlt : q * v < q := by nlinarith
      simp only [splitUnrecode, ↓reduceIte, splitRecode, hlt, Prod.mk.injEq, true_and]
      exact mul_div_cancel_left₀ v hgt0.ne'
  have hmeas_eq : MeasurableSet {u : ℝ | splitUnrecode q (splitRecode q u) = u} :=
    measurableSet_eq_fun ((measurable_splitUnrecode q).comp (measurable_splitRecode q)) measurable_id
  have ⟨hmap_rec, hr_rec⟩ := ae_right_inv_of_map_eq (measurable_splitUnrecode q)
    (measurable_splitRecode q) hmap_un hl_un hmeas_eq
  exact ⟨⟨measurable_splitRecode q, hmap_rec⟩, ⟨measurable_splitUnrecode q, hmap_un⟩, hr_rec, hl_un⟩

/-- Trigger probability `p_j = 1 / (j + 1)` for block `j : ℕ+`. -/
noncomputable def blockTrigProb (j : ℕ+) : ℝ := ((j : ℝ) + 1)⁻¹

lemma blockTrigProb_pos (j : ℕ+) : 0 < blockTrigProb j := by
  unfold blockTrigProb; positivity

lemma blockTrigProb_lt_one (j : ℕ+) : blockTrigProb j < 1 := by
  unfold blockTrigProb
  rw [inv_lt_one_iff₀]; right
  have : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast j.pos
  linarith

/-- Conditional trigger probability `q_j(w)` given block word `w : BlockIdx j → Sign`. -/
noncomputable def blockCondTrigProb (j : ℕ+) (w : BlockIdx j → Sign) : ℝ :=
  if w = (fun _ => 0) ∨ w = (fun _ => 1) then
    (blockTrigProb j * (2 : ℝ)⁻¹) /
      (blockTrigProb j * (2 : ℝ)⁻¹ + (1 - blockTrigProb j) * (2 : ℝ)⁻¹ ^ Fintype.card (BlockIdx j))
  else
    0

lemma blockCondTrigProb_mem_Icc (j : ℕ+) (w : BlockIdx j → Sign) :
    0 ≤ blockCondTrigProb j w ∧ blockCondTrigProb j w ≤ 1 := by
  unfold blockCondTrigProb
  split_ifs
  · have hp0 : 0 < blockTrigProb j := blockTrigProb_pos j
    have hp1 : 0 < 1 - blockTrigProb j := sub_pos.mpr (blockTrigProb_lt_one j)
    have hnum : 0 ≤ blockTrigProb j * (2 : ℝ)⁻¹ := by positivity
    have hden : 0 < blockTrigProb j * (2 : ℝ)⁻¹ + (1 - blockTrigProb j) * (2 : ℝ)⁻¹ ^ Fintype.card (BlockIdx j) := by
      positivity
    exact ⟨div_nonneg hnum hden.le, (div_le_one hden).mpr (by linarith [show (0 : ℝ) ≤ (1 - blockTrigProb j) * (2 : ℝ)⁻¹ ^ Fintype.card (BlockIdx j) by positivity])⟩
  · exact ⟨le_rfl, zero_le_one⟩

/-- Joint law of `(flag, word)` on block `j`: with prob `p_j` draw `(true, constSignLaw)`,
with prob `1 - p_j` draw `(false, fairProd)`. -/
noncomputable def jointBlockLaw (j : ℕ+) : Measure (Bool × (BlockIdx j → Sign)) :=
  ENNReal.ofReal (blockTrigProb j) • ((Measure.dirac true).prod (constSignLaw (BlockIdx j))) +
  ENNReal.ofReal (1 - blockTrigProb j) • ((Measure.dirac false).prod (fairProd (BlockIdx j)))

instance instIsProbabilityJointBlockLaw (j : ℕ+) : IsProbabilityMeasure (jointBlockLaw j) := by
  constructor
  simp only [jointBlockLaw, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply,
    measure_univ, smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_add (blockTrigProb_pos j).le (sub_nonneg.mpr (blockTrigProb_lt_one j).le),
    add_sub_cancel, ENNReal.ofReal_one]

/-- Independent raw block law: `(flag ~ bernMeas p_j, w_trig ~ constSignLaw, w_untrig ~ fairProd)`. -/
noncomputable def rawBlockLaw (j : ℕ+) :
    Measure (Bool × ((BlockIdx j → Sign) × (BlockIdx j → Sign))) :=
  (bernMeas (blockTrigProb j)).prod ((constSignLaw (BlockIdx j)).prod (fairProd (BlockIdx j)))

instance instIsProbabilityRawBlockLaw (j : ℕ+) : IsProbabilityMeasure (rawBlockLaw j) := by
  unfold rawBlockLaw
  have : IsProbabilityMeasure (bernMeas (blockTrigProb j)) :=
    isProbabilityMeasure_bernMeas (blockTrigProb_pos j).le (blockTrigProb_lt_one j).le
  infer_instance

/-- Selector `(flag, w_trig, w_untrig) ↦ (flag, if flag then w_trig else w_untrig)`. -/
def selectBlock {j : ℕ+} (x : Bool × ((BlockIdx j → Sign) × (BlockIdx j → Sign))) :
    Bool × (BlockIdx j → Sign) :=
  (x.1, if x.1 then x.2.1 else x.2.2)

lemma map_selectBlock_rawBlockLaw (j : ℕ+) :
    Measure.map (selectBlock (j := j)) (rawBlockLaw j) = jointBlockLaw j := by
  have : IsProbabilityMeasure (bernMeas (blockTrigProb j)) :=
    isProbabilityMeasure_bernMeas (blockTrigProb_pos j).le (blockTrigProb_lt_one j).le
  have hmeas : Measurable (selectBlock (j := j)) := measurable_of_countable _
  ext S hS
  rw [Measure.map_apply hmeas hS, rawBlockLaw, Measure.prod_apply (hmeas hS)]
  have hdirac_int : ∀ (f : Bool → ℝ≥0∞),
      ∫⁻ b, f b ∂(bernMeas (blockTrigProb j)) =
        ENNReal.ofReal (blockTrigProb j) * f true +
        ENNReal.ofReal (1 - blockTrigProb j) * f false := fun f => by
    simp [bernMeas, lintegral_add_measure, lintegral_smul_measure, lintegral_dirac]
  rw [hdirac_int]
  simp only [jointBlockLaw, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply,
    smul_eq_mul]
  congr 1
  · congr 1
    have hpre : Prod.mk true ⁻¹' (selectBlock (j := j) ⁻¹' S) =
        (Prod.mk true ⁻¹' S) ×ˢ Set.univ := by
      ext ⟨w1, w2⟩; simp [selectBlock]
    rw [hpre, Measure.prod_prod, measure_univ, mul_one,
      Measure.prod_apply hS, lintegral_dirac]
  · congr 1
    have hpre : Prod.mk false ⁻¹' (selectBlock (j := j) ⁻¹' S) =
        Set.univ ×ˢ (Prod.mk false ⁻¹' S) := by
      ext ⟨w1, w2⟩; simp [selectBlock]
    rw [hpre, Measure.prod_prod, measure_univ, one_mul,
      Measure.prod_apply hS, lintegral_dirac]

/-- Single-block trigger recoding `(word, u) ↦ ((flag, word), v)`. -/
noncomputable def blockRecode (j : ℕ+) (wu : (BlockIdx j → Sign) × ℝ) :
    (Bool × (BlockIdx j → Sign)) × ℝ :=
  let fv := splitRecode (blockCondTrigProb j wu.1) wu.2
  ((fv.1, wu.1), fv.2)

/-- Inverse of `blockRecode j`: `((flag, word), v) ↦ (word, u)`. -/
noncomputable def blockUnrecode (j : ℕ+) (fwv : (Bool × (BlockIdx j → Sign)) × ℝ) :
    (BlockIdx j → Sign) × ℝ :=
  (fwv.1.2, splitUnrecode (blockCondTrigProb j fwv.1.2) (fwv.1.1, fwv.2))

lemma measurable_blockRecode (j : ℕ+) : Measurable (blockRecode j) := by
  refine measurable_from_prod_countable_right fun w => ?_
  change Measurable (fun u : ℝ => (((splitRecode (blockCondTrigProb j w) u).1, w),
    (splitRecode (blockCondTrigProb j w) u).2))
  exact ((measurable_fst.comp (measurable_splitRecode _)).prodMk measurable_const).prodMk
    (measurable_snd.comp (measurable_splitRecode _))

lemma measurable_blockUnrecode (j : ℕ+) : Measurable (blockUnrecode j) := by
  refine measurable_from_prod_countable_right fun fw => ?_
  change Measurable (fun v : ℝ => (fw.2, splitUnrecode (blockCondTrigProb j fw.2) (fw.1, v)))
  exact measurable_const.prodMk
    ((measurable_splitUnrecode (blockCondTrigProb j fw.2)).comp
      (measurable_const.prodMk measurable_id))

lemma fairProd_singleton_fintype {I : Type*} [Fintype I] (w : I → Sign) :
    fairProd I {w} = (2⁻¹ : ℝ≥0∞) ^ Fintype.card I := by
  have hpi : ({w} : Set (I → Sign)) =
      Set.pi ((Finset.univ : Finset I) : Set I) (fun i => ({w i} : Set Sign)) := by
    ext f; simp [funext_iff]
  rw [hpi, fairProd, Measure.infinitePi_pi (μ := fun _ : I => fairCoin)
    (fun _ _ => MeasurableSet.singleton _)]
  simp [fairCoin_singleton]

lemma constSignLaw_singleton {I : Type*} [Fintype I] [Nonempty I] (w : I → Sign) :
    constSignLaw I {w} = if w = (fun _ => 0) ∨ w = (fun _ => 1) then (2⁻¹ : ℝ≥0∞) else 0 := by
  have hne01 : (fun _ : I => (0 : Sign)) ≠ (fun _ : I => (1 : Sign)) := by
    intro h
    obtain ⟨i⟩ := ‹Nonempty I›
    exact sign_one_ne_zero (congrFun h i).symm
  have hms : MeasurableSet ({w} : Set (I → Sign)) := MeasurableSet.singleton w
  simp only [constSignLaw, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply,
    Measure.dirac_apply' _ hms, Set.indicator_apply, Set.mem_singleton_iff, smul_eq_mul]
  by_cases h0 : w = fun _ => 0
  · subst h0; simp [hne01.symm]
  · by_cases h1 : w = fun _ => 1
    · subst h1; simp [hne01]
    · simp [h0, h1, Ne.symm h0, Ne.symm h1]

lemma nonempty_blockIdx (j : ℕ+) : Nonempty (BlockIdx j) := by
  have hlt : blockEnd ((j : ℕ) - 1) < blockEnd (j : ℕ) :=
    blockEnd_strictMono (Nat.sub_lt j.pos (by norm_num))
  have hpos : 0 < blockEnd (j : ℕ) := blockEnd_pos j.pos
  exact ⟨⟨⟨blockEnd (j : ℕ), hpos⟩, hlt, le_rfl⟩⟩

lemma blockLaw_singleton (j : ℕ+) (w : BlockIdx j → Sign) :
    blockLaw j {w} = ENNReal.ofReal
      ((if w = (fun _ => 0) ∨ w = (fun _ => 1) then blockTrigProb j * (2 : ℝ)⁻¹ else 0) +
        (1 - blockTrigProb j) * (2 : ℝ)⁻¹ ^ Fintype.card (BlockIdx j)) := by
  have : Nonempty (BlockIdx j) := nonempty_blockIdx j
  have hp_eq : (((j : ℕ) + 1 : ℝ≥0∞)⁻¹) = ENNReal.ofReal (blockTrigProb j) := by
    unfold blockTrigProb
    rw [ENNReal.ofReal_inv_of_pos (by positivity)]
    congr 1; norm_cast
  have hq_eq : (((j : ℕ) : ℝ≥0∞) / ((j : ℕ) + 1 : ℝ≥0∞)) = ENNReal.ofReal (1 - blockTrigProb j) := by
    have h1 : (1 : ℝ) - blockTrigProb j = (j : ℝ) / ((j : ℝ) + 1) := by
      unfold blockTrigProb; field_simp; ring
    rw [h1, ENNReal.ofReal_div_of_pos (by positivity)]
    congr 1 <;> norm_cast
  simp only [blockLaw, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply,
    smul_eq_mul, hp_eq, hq_eq, constSignLaw_singleton, fairProd_singleton_fintype]
  have hhalf : (2⁻¹ : ℝ≥0∞) = ENNReal.ofReal (2 : ℝ)⁻¹ := by
    rw [ENNReal.ofReal_inv_of_pos (by positivity), ENNReal.ofReal_ofNat]
  have hp0 := (blockTrigProb_pos j).le
  have h1p0 := sub_nonneg.mpr (blockTrigProb_lt_one j).le
  rw [hhalf, ← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_mul h1p0]
  split_ifs with hc
  · rw [← ENNReal.ofReal_mul hp0, ← ENNReal.ofReal_add (by positivity) (by positivity)]
  · simp

lemma blockRecode_blockUnrecode_iso (j : ℕ+) :
    MeasurePreserving (blockRecode j) ((blockLaw j).prod unitMeasure) ((jointBlockLaw j).prod unitMeasure) ∧
    MeasurePreserving (blockUnrecode j) ((jointBlockLaw j).prod unitMeasure) ((blockLaw j).prod unitMeasure) ∧
    (∀ᵐ wu ∂((blockLaw j).prod unitMeasure), blockUnrecode j (blockRecode j wu) = wu) ∧
    (∀ᵐ fwv ∂((jointBlockLaw j).prod unitMeasure), blockRecode j (blockUnrecode j fwv) = fwv) := by
  have : Nonempty (BlockIdx j) := nonempty_blockIdx j
  have hfiber : ∀ (w : BlockIdx j → Sign) (b : Bool),
      jointBlockLaw j {(b, w)} = blockLaw j {w} * bernMeas (blockCondTrigProb j w) {b} := by
    intro w b
    have hhalf : (2⁻¹ : ℝ≥0∞) = ENNReal.ofReal (2 : ℝ)⁻¹ := by
      rw [ENNReal.ofReal_inv_of_pos (by positivity), ENNReal.ofReal_ofNat]
    have hjl : jointBlockLaw j {(b, w)} =
        if b then ENNReal.ofReal (if w = (fun _ => 0) ∨ w = (fun _ => 1) then blockTrigProb j * (2 : ℝ)⁻¹ else 0)
        else ENNReal.ofReal ((1 - blockTrigProb j) * (2 : ℝ)⁻¹ ^ Fintype.card (BlockIdx j)) := by
      have hsing : ({(b, w)} : Set (Bool × (BlockIdx j → Sign))) = {b} ×ˢ {w} := by
        ext ⟨b', w'⟩; simp
      rw [hsing]
      have hp0 := (blockTrigProb_pos j).le
      have h1p0 := sub_nonneg.mpr (blockTrigProb_lt_one j).le
      have hd_tt : Measure.dirac true ({true} : Set Bool) = 1 := by simp
      have hd_ff : Measure.dirac false ({false} : Set Bool) = 1 := by simp
      have hd_tf : Measure.dirac true ({false} : Set Bool) = 0 := by simp
      have hd_ft : Measure.dirac false ({true} : Set Bool) = 0 := by simp
      cases b
      · simp only [jointBlockLaw, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply,
          Measure.prod_prod, smul_eq_mul, hd_tf, hd_ff, zero_mul, mul_zero, zero_add, one_mul,
          fairProd_singleton_fintype, hhalf, Bool.false_eq_true, ↓reduceIte]
        rw [← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_mul h1p0]
      · simp only [jointBlockLaw, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply,
          Measure.prod_prod, smul_eq_mul, hd_tt, hd_ft, one_mul, zero_mul, mul_zero, add_zero,
          constSignLaw_singleton, hhalf, ↓reduceIte]
        split_ifs
        · rw [← ENNReal.ofReal_mul hp0]
        · simp
    rw [hjl, blockLaw_singleton]
    have hbm : bernMeas (blockCondTrigProb j w) {b} =
        if b then ENNReal.ofReal (blockCondTrigProb j w) else ENNReal.ofReal (1 - blockCondTrigProb j w) := by
      cases b <;> simp [bernMeas, Measure.dirac_apply' _ (MeasurableSet.singleton _)]
    rw [hbm]
    have hp0 := blockTrigProb_pos j
    have hp1 := sub_pos.mpr (blockTrigProb_lt_one j)
    have hden_pos : 0 < (if w = (fun _ => 0) ∨ w = (fun _ => 1) then blockTrigProb j * (2 : ℝ)⁻¹ else 0) +
        (1 - blockTrigProb j) * (2 : ℝ)⁻¹ ^ Fintype.card (BlockIdx j) := by
      split_ifs <;> positivity
    cases b <;> simp only [↓reduceIte, Bool.false_eq_true]
    · rw [← ENNReal.ofReal_mul hden_pos.le]
      congr 1
      unfold blockCondTrigProb
      split_ifs with hc
      · field_simp [hden_pos.ne']; ring
      · simp
    · rw [← ENNReal.ofReal_mul hden_pos.le]
      congr 1
      unfold blockCondTrigProb
      split_ifs with hc
      · field_simp [hden_pos.ne']
      · simp
  have hmap_un : Measure.map (blockUnrecode j) ((jointBlockLaw j).prod unitMeasure) =
      (blockLaw j).prod unitMeasure := by
    ext S hS
    rw [Measure.map_apply (measurable_blockUnrecode j) hS,
      Measure.prod_apply ((measurable_blockUnrecode j) hS),
      Measure.prod_apply hS]
    rw [lintegral_fintype, lintegral_fintype, Fintype.sum_prod_type_right]
    refine Finset.sum_congr rfl fun w _ => ?_
    have hbm_sum : ∑ b : Bool,
        unitMeasure (Prod.mk (b, w) ⁻¹' (blockUnrecode j ⁻¹' S)) * jointBlockLaw j {(b, w)} =
        blockLaw j {w} *
          ((bernMeas (blockCondTrigProb j w)).prod unitMeasure)
            (splitUnrecode (blockCondTrigProb j w) ⁻¹' (Prod.mk w ⁻¹' S)) := by
      have := isProbabilityMeasure_bernMeas (blockCondTrigProb_mem_Icc j w).1
        (blockCondTrigProb_mem_Icc j w).2
      have hSw : MeasurableSet (Prod.mk w ⁻¹' S) := hS.preimage (measurable_const.prodMk measurable_id)
      rw [Measure.prod_apply ((measurable_splitUnrecode _) hSw), lintegral_fintype, Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [hfiber w b]
      have hset : Prod.mk (b, w) ⁻¹' (blockUnrecode j ⁻¹' S) =
          Prod.mk b ⁻¹' (splitUnrecode (blockCondTrigProb j w) ⁻¹' (Prod.mk w ⁻¹' S)) := rfl
      rw [hset]; ring
    rw [hbm_sum]
    have hiso := splitRecode_splitUnrecode_iso (blockCondTrigProb_mem_Icc j w).1
      (blockCondTrigProb_mem_Icc j w).2
    have hSw : MeasurableSet (Prod.mk w ⁻¹' S) := hS.preimage (measurable_const.prodMk measurable_id)
    rw [← Measure.map_apply (measurable_splitUnrecode _) hSw, hiso.2.1.map_eq, mul_comm]
  have hl_un : ∀ᵐ fwv ∂((jointBlockLaw j).prod unitMeasure),
      blockRecode j (blockUnrecode j fwv) = fwv := by
    rw [ae_iff]
    have hmeas_bad : MeasurableSet {fwv : (Bool × (BlockIdx j → Sign)) × ℝ |
        ¬(blockRecode j (blockUnrecode j fwv) = fwv)} := by
      change MeasurableSet ({fwv : (Bool × (BlockIdx j → Sign)) × ℝ |
        blockRecode j (blockUnrecode j fwv) = fwv}ᶜ)
      refine MeasurableSet.compl ?_
      have h1 : MeasurableSet {p : (Bool × (BlockIdx j → Sign)) × ℝ |
          (blockRecode j (blockUnrecode j p)).1 = p.1} :=
        measurableSet_eq_fun (measurable_fst.comp ((measurable_blockRecode j).comp (measurable_blockUnrecode j)))
          measurable_fst
      have h2 : MeasurableSet {p : (Bool × (BlockIdx j → Sign)) × ℝ |
          (blockRecode j (blockUnrecode j p)).2 = p.2} :=
        measurableSet_eq_fun (measurable_snd.comp ((measurable_blockRecode j).comp (measurable_blockUnrecode j)))
          measurable_snd
      convert h1.inter h2 using 1
      ext p; simp [Prod.ext_iff]
    rw [Measure.prod_apply hmeas_bad, lintegral_fintype, Fintype.sum_prod_type_right]
    refine Finset.sum_eq_zero fun w _ => ?_
    have := isProbabilityMeasure_bernMeas (blockCondTrigProb_mem_Icc j w).1
      (blockCondTrigProb_mem_Icc j w).2
    have hiso := splitRecode_splitUnrecode_iso (blockCondTrigProb_mem_Icc j w).1
      (blockCondTrigProb_mem_Icc j w).2
    have hzero : ((bernMeas (blockCondTrigProb j w)).prod unitMeasure)
        {fv : Bool × ℝ | ¬(splitRecode (blockCondTrigProb j w) (splitUnrecode (blockCondTrigProb j w) fv) = fv)} = 0 :=
      ae_iff.mp hiso.2.2.2
    have hmeas_inner : MeasurableSet {fv : Bool × ℝ |
        ¬(splitRecode (blockCondTrigProb j w) (splitUnrecode (blockCondTrigProb j w) fv) = fv)} := by
      change MeasurableSet ({fv : Bool × ℝ |
        splitRecode (blockCondTrigProb j w) (splitUnrecode (blockCondTrigProb j w) fv) = fv}ᶜ)
      refine MeasurableSet.compl ?_
      have h1 : MeasurableSet {fv : Bool × ℝ |
          (splitRecode (blockCondTrigProb j w) (splitUnrecode (blockCondTrigProb j w) fv)).1 = fv.1} :=
        measurableSet_eq_fun (measurable_fst.comp ((measurable_splitRecode _).comp (measurable_splitUnrecode _)))
          measurable_fst
      have h2 : MeasurableSet {fv : Bool × ℝ |
          (splitRecode (blockCondTrigProb j w) (splitUnrecode (blockCondTrigProb j w) fv)).2 = fv.2} :=
        measurableSet_eq_fun (measurable_snd.comp ((measurable_splitRecode _).comp (measurable_splitUnrecode _)))
          measurable_snd
      convert h1.inter h2 using 1; ext fv; simp [Prod.ext_iff]
    rw [Measure.prod_apply hmeas_inner, lintegral_fintype] at hzero
    refine Finset.sum_eq_zero fun b _ => ?_
    rw [hfiber w b]
    have hterm : unitMeasure (Prod.mk b ⁻¹' {fv : Bool × ℝ |
          ¬(splitRecode (blockCondTrigProb j w) (splitUnrecode (blockCondTrigProb j w) fv) = fv)}) *
        bernMeas (blockCondTrigProb j w) {b} = 0 :=
      (Finset.sum_eq_zero_iff.mp hzero) b (Finset.mem_univ b)
    have hset_eq : Prod.mk (b, w) ⁻¹' {fwv : (Bool × (BlockIdx j → Sign)) × ℝ |
        ¬(blockRecode j (blockUnrecode j fwv) = fwv)} =
        Prod.mk b ⁻¹' {fv : Bool × ℝ |
          ¬(splitRecode (blockCondTrigProb j w) (splitUnrecode (blockCondTrigProb j w) fv) = fv)} := by
      ext v
      simp [blockRecode, blockUnrecode, Prod.ext_iff]
    rw [hset_eq, mul_left_comm, hterm, mul_zero]
  have hmeas_eq : MeasurableSet {wu : (BlockIdx j → Sign) × ℝ |
      blockUnrecode j (blockRecode j wu) = wu} := by
    have h1 : MeasurableSet {wu : (BlockIdx j → Sign) × ℝ |
        (blockUnrecode j (blockRecode j wu)).1 = wu.1} :=
      measurableSet_eq_fun (measurable_fst.comp ((measurable_blockUnrecode j).comp (measurable_blockRecode j)))
        measurable_fst
    have h2 : MeasurableSet {wu : (BlockIdx j → Sign) × ℝ |
        (blockUnrecode j (blockRecode j wu)).2 = wu.2} :=
      measurableSet_eq_fun (measurable_snd.comp ((measurable_blockUnrecode j).comp (measurable_blockRecode j)))
        measurable_snd
    convert h1.inter h2 using 1; ext wu; simp [Prod.ext_iff]
  have ⟨hmap_rec, hr_rec⟩ := ae_right_inv_of_map_eq (measurable_blockUnrecode j)
    (measurable_blockRecode j) hmap_un hl_un hmeas_eq
  exact ⟨⟨measurable_blockRecode j, hmap_rec⟩, ⟨measurable_blockUnrecode j, hmap_un⟩, hr_rec, hl_un⟩

/-! ### Part B: `k = 2` Initial-Line + All-Integer-Parities Isomorphism -/

/-- The other color in `Fin 2`. -/
def otherColor (i : Fin 2) : Fin 2 :=
  if i = ⟨0, by omega⟩ then ⟨1, by omega⟩ else ⟨0, by omega⟩

lemma otherColor_ne (i : Fin 2) : otherColor i ≠ i := by
  fin_cases i <;> decide

lemma otherColor_invol (i : Fin 2) : otherColor (otherColor i) = i := by
  fin_cases i <;> decide

lemma fin2_sum_eq (i : Fin 2) (f : Fin 2 → Sign) :
    (∑ j : Fin 2, f j) = f i + f (otherColor i) := by
  fin_cases i <;> simp [Fin.sum_univ_two, otherColor, add_comm]

/-- Signed exponent of the trailing monochromatic run of color `i` in `u.toWord`. -/
def trailExp (i : Fin 2) (u : FreeGen 2) : ℤ :=
  let trail := u.toWord.reverse.takeWhile (fun p => p.1 == i)
  match trail.head? with
  | none => 0
  | some p => if p.2 then (trail.length : ℤ) else -(trail.length : ℤ)

/-- Base group element obtained by dropping the trailing color-`i` run from `u.toWord`. -/
def trailBase (i : Fin 2) (u : FreeGen 2) : FreeGen 2 :=
  FreeGroup.mk (dropTrailingColor i u.toWord)

lemma trailBase_toWord (i : Fin 2) (u : FreeGen 2) :
    (trailBase i u).toWord = dropTrailingColor i u.toWord := by
  unfold trailBase
  rw [FreeGroup.toWord_mk]
  exact FreeGroup.IsReduced.reduce_eq (isReduced_dropTrailingColor i FreeGroup.isReduced_toWord)

lemma trailBase_getLast_ne (i : Fin 2) (u : FreeGen 2) :
    ∀ p, (trailBase i u).toWord.getLast? = some p → p.1 ≠ i := by
  rw [trailBase_toWord]
  intro p hp
  unfold dropTrailingColor at hp
  rw [List.getLast?_reverse] at hp
  have hf := List.head?_dropWhile_not (p := fun q : Fin 2 × Bool => q.1 == i) (l := u.toWord.reverse)
  rw [hp] at hf; simpa using hf

lemma trailBase_mul_gen_zpow (i : Fin 2) (u : FreeGen 2) :
    trailBase i u * (gen i) ^ (trailExp i u) = u := by
  set rev := u.toWord.reverse
  set trail := rev.takeWhile (fun p => p.1 == i)
  set baseL := dropTrailingColor i u.toWord
  have hsplit : baseL ++ trail.reverse = u.toWord := by
    dsimp [baseL, trail, dropTrailingColor, rev]
    rw [← List.reverse_append, List.takeWhile_append_dropWhile, List.reverse_reverse]
  have htrail_red : FreeGroup.IsReduced trail.reverse := by
    have hred_u := FreeGroup.isReduced_toWord (x := u)
    rw [← hsplit] at hred_u
    exact List.IsChain.right_of_append hred_u
  have htrail_col : ∀ p ∈ trail, p.1 = i := fun p hp =>
    beq_iff_eq.mp (mem_takeWhile_prop (p := fun q : Fin 2 × Bool => q.1 == i) hp)
  have htrail_pow : FreeGroup.mk trail.reverse = (gen i) ^ (trailExp i u) := by
    unfold trailExp
    change FreeGroup.mk trail.reverse =
      (gen i) ^ (match trail.head? with
        | none => (0 : ℤ)
        | some p => if p.2 then (trail.length : ℤ) else -(trail.length : ℤ))
    cases htr : trail with
    | nil => simp [FreeGroup.one_eq_mk]
    | cons a₀ as =>
      have hsame_b : ∀ p ∈ trail, p.2 = a₀.2 := by
        have hred_rev : List.IsChain (fun a b : Fin 2 × Bool => a.1 = b.1 → a.2 = b.2) trail := by
          have := htrail_red
          rw [FreeGroup.IsReduced, List.isChain_reverse] at this
          exact this.imp fun _ _ h h1 => (h h1.symm).symm
        rw [htr] at hred_rev htrail_col
        have haux : ∀ (M : List (Fin 2 × Bool)) (x : Fin 2 × Bool),
            List.IsChain (fun a b : Fin 2 × Bool => a.1 = b.1 → a.2 = b.2) (x :: M) →
            (∀ q ∈ x :: M, q.1 = i) → ∀ q ∈ x :: M, q.2 = x.2 := by
          intro M; induction M with
          | nil => intro x _ _ q hq; rw [List.mem_singleton.mp hq]
          | cons y ys ihM =>
            intro x hch hcol q hq
            have hx : x.1 = i := hcol x (by simp)
            have hy : y.1 = i := hcol y (by simp)
            have hxy2 : x.2 = y.2 := (List.IsChain.rel hch) (hx.trans hy.symm)
            rcases List.mem_cons.mp hq with rfl | hq'
            · rfl
            · exact (ihM y (List.IsChain.tail hch) (fun r hr => hcol r (List.mem_cons_of_mem _ hr)) q hq').trans hxy2.symm
        intro p hp; rw [htr] at hp; exact haux as a₀ hred_rev htrail_col p hp
      have hrep : (a₀ :: as).reverse = List.replicate (a₀ :: as).length (i, a₀.2) := by
        rw [List.eq_replicate_iff]
        refine ⟨by rw [List.length_reverse], fun p hp => ?_⟩
        have hp' : p ∈ trail := by
          rw [htr]; exact List.mem_reverse.mp hp
        exact Prod.ext (htrail_col p hp') (hsame_b p hp')
      rw [hrep]
      cases hb : a₀.2 with
      | true =>
        simp only [List.head?_cons, hb, ↓reduceIte, mk_replicate_true]
      | false =>
        simp only [List.head?_cons, hb, Bool.false_eq_true, ↓reduceIte, List.length_cons]
        have hneg : -((as.length + 1 : ℕ) : ℤ) = Int.negSucc as.length := by omega
        rw [hneg, mk_replicate_false]
  rw [← htrail_pow]
  calc trailBase i u * FreeGroup.mk trail.reverse
      = FreeGroup.mk (baseL ++ trail.reverse) := rfl
    _ = FreeGroup.mk u.toWord := by rw [hsplit]
    _ = u := FreeGroup.mk_toWord

lemma trailBase_and_exp_of_ne_last {i : Fin 2} {g : FreeGen 2} (n : ℤ)
    (hne : ∀ p, g.toWord.getLast? = some p → p.1 ≠ i) :
    trailBase i (g * (gen i) ^ n) = g ∧ trailExp i (g * (gen i) ^ n) = n := by
  have hpow_word : ∃ R : List (Fin 2 × Bool),
      FreeGroup.mk R = (gen i) ^ n ∧ FreeGroup.IsReduced R ∧ (∀ p ∈ R, p.1 = i) := by
    cases n with
    | ofNat d =>
      exact ⟨List.replicate d (i, true), mk_replicate_true i d,
        List.isChain_replicate_of_rel _ (by simp), fun p hp => by rw [List.mem_replicate] at hp; simp [hp.2]⟩
    | negSucc d =>
      exact ⟨List.replicate (d + 1) (i, false), mk_replicate_false i d,
        List.isChain_replicate_of_rel _ (by simp), fun p hp => by rw [List.mem_replicate] at hp; simp [hp.2]⟩
  rcases hpow_word with ⟨R, hRmk, hRred, hRcol⟩
  have hcat_red : FreeGroup.IsReduced (g.toWord ++ R) := by
    rw [FreeGroup.IsReduced, List.isChain_append]
    refine ⟨FreeGroup.isReduced_toWord, hRred, fun a ha b hb => ?_⟩
    intro heq
    exact absurd (heq.trans (hRcol b (List.mem_of_head? hb))) (hne a ha)
  have htoW : (g * (gen i) ^ n).toWord = g.toWord ++ R := by
    have : g * (gen i) ^ n = FreeGroup.mk (g.toWord ++ R) := by
      calc g * (gen i) ^ n = FreeGroup.mk g.toWord * FreeGroup.mk R := by rw [FreeGroup.mk_toWord, hRmk]
        _ = FreeGroup.mk (g.toWord ++ R) := rfl
    rw [this, FreeGroup.toWord_mk, FreeGroup.IsReduced.reduce_eq hcat_red]
  have hbase : trailBase i (g * (gen i) ^ n) = g := by
    unfold trailBase
    rw [htoW, dropTrailingColor_idempotent_append i g.toWord R hRcol,
      dropTrailingColor_eq_self i g.toWord hne, FreeGroup.mk_toWord]
  refine ⟨hbase, ?_⟩
  have hmul := trailBase_mul_gen_zpow i (g * (gen i) ^ n)
  rw [hbase] at hmul
  have hpow_eq : (gen i) ^ (trailExp i (g * (gen i) ^ n)) = (gen i) ^ n := mul_left_cancel hmul
  have hgen_ne1 : (gen i : FreeGen 2) ≠ 1 := fun h => by
    have := congrArg FreeGroup.toWord h; simp [gen, FreeGroup.toWord_of, FreeGroup.toWord_one] at this
  exact freeGen_zpow_injective hgen_ne1 hpow_eq

/-- Termination rank for `lineRecover`: `2 * coordDepth c + (if c.1 = i_base then 0 else 1)`. -/
def lineRank (i_base : Fin 2) (c : Coord 2) : ℕ :=
  2 * coordDepth c + if c.1 = i_base then 0 else 1

lemma lineRank_lt_step (i_base : Fin 2) {c : Coord 2}
    (hne1 : trailBase c.1 c.2 ≠ 1) :
    lineRank i_base (otherColor c.1, trailBase c.1 c.2 * (gen (otherColor c.1)) ^ (trailExp c.1 c.2)) <
      lineRank i_base c := by
  have hne_nil : (trailBase c.1 c.2).toWord ≠ [] := fun h =>
    hne1 (by rw [← FreeGroup.mk_toWord (x := trailBase c.1 c.2), h]; rfl)
  cases hlast : (trailBase c.1 c.2).toWord.getLast? with
  | none => exact absurd (List.getLast?_eq_none_iff.mp hlast) hne_nil
  | some p =>
    have hp_ne : p.1 ≠ c.1 := trailBase_getLast_ne c.1 c.2 p hlast
    have hp_eq : p.1 = otherColor c.1 := by
      rcases p with ⟨p1, p2⟩; rcases c with ⟨c1, c2⟩
      dsimp only at hp_ne ⊢
      fin_cases p1 <;> fin_cases c1 <;> simp_all [otherColor]
    have hlt1 : coordDepth (otherColor c.1, trailBase c.1 c.2 * (gen (otherColor c.1)) ^ (trailExp c.1 c.2)) ≤
        runCount (dropTrailingColor (otherColor c.1) (trailBase c.1 c.2).toWord) :=
      runCount_toWord_mul_gen_zpow_le (trailBase c.1 c.2) (otherColor c.1) (trailExp c.1 c.2)
    have hlt2 : runCount (dropTrailingColor (otherColor c.1) (trailBase c.1 c.2).toWord) <
        runCount (trailBase c.1 c.2).toWord :=
      runCount_dropTrailingColor_lt (otherColor c.1) (trailBase c.1 c.2).toWord hlast hp_eq
    have hdep_eq : runCount (trailBase c.1 c.2).toWord = coordDepth c := by
      rw [trailBase_toWord]; rfl
    unfold lineRank
    split_ifs <;> omega

/-- Recover `x : SignSpace 2` from the initial line `Y` of color `i_base` at `1` and all
integer parities `P : FreeGen 2 → ℤ → Sign`. -/
def lineRecover (i_base : Fin 2) (Y : ℤ → Sign) (P : FreeGen 2 → ℤ → Sign) (c : Coord 2) : Sign :=
  let g := trailBase c.1 c.2
  let n := trailExp c.1 c.2
  if hg : g = 1 then
    if c.1 = i_base then Y n else P 1 n + Y n
  else
    have _ : lineRank i_base (otherColor c.1, g * (gen (otherColor c.1)) ^ n) < lineRank i_base c :=
      lineRank_lt_step i_base hg
    P g n + lineRecover i_base Y P (otherColor c.1, g * (gen (otherColor c.1)) ^ n)
termination_by lineRank i_base c

/-- Split `x : SignSpace 2` into the initial line `(i_base, 1)` and all integer parities. -/
def lineSplit (i_base : Fin 2) (x : SignSpace 2) : (ℤ → Sign) × (FreeGen 2 → ℤ → Sign) :=
  (fun n => x (i_base, (gen i_base) ^ n), fun g n => parity g n x)

lemma lineRecover_initial_line (i_base : Fin 2) (Y : ℤ → Sign) (P : FreeGen 2 → ℤ → Sign) (n : ℤ) :
    lineRecover i_base Y P (i_base, (gen i_base) ^ n) = Y n := by
  have hbe := trailBase_and_exp_of_ne_last (i := i_base) (g := 1) n (by simp [FreeGroup.toWord_one])
  rw [one_mul] at hbe
  conv_lhs => unfold lineRecover
  simp [hbe.1, hbe.2]

lemma parity_lineRecover (i_base : Fin 2) (Y : ℤ → Sign) (P : FreeGen 2 → ℤ → Sign)
    (g : FreeGen 2) (n : ℤ) :
    parity g n (lineRecover i_base Y P) = P g n := by
  by_cases hg1 : g = 1
  · subst hg1
    unfold parity
    rw [fin2_sum_eq i_base]
    have h1 : lineRecover i_base Y P (i_base, 1 * (gen i_base) ^ n) = Y n := by
      rw [one_mul]; exact lineRecover_initial_line i_base Y P n
    have hbe2 := trailBase_and_exp_of_ne_last (i := otherColor i_base) (g := 1) n
      (by simp [FreeGroup.toWord_one])
    rw [one_mul] at hbe2
    have h2 : lineRecover i_base Y P (otherColor i_base, 1 * (gen (otherColor i_base)) ^ n) =
        P 1 n + Y n := by
      rw [one_mul]
      conv_lhs => unfold lineRecover
      simp [hbe2.1, hbe2.2, otherColor_ne i_base]
    rw [h1, h2, add_comm (Y n), add_assoc, sign_add_self, add_zero]
  · have hne_nil : g.toWord ≠ [] := fun h =>
      hg1 (by rw [← FreeGroup.mk_toWord (x := g), h]; rfl)
    cases hlast : g.toWord.getLast? with
    | none => exact absurd (List.getLast?_eq_none_iff.mp hlast) hne_nil
    | some p =>
      let i : Fin 2 := otherColor p.1
      have hne_i : ∀ q, g.toWord.getLast? = some q → q.1 ≠ i := fun q hq => by
        rw [hlast] at hq; cases Option.some.inj hq; exact (otherColor_ne p.1).symm
      have hbe := trailBase_and_exp_of_ne_last (i := i) (g := g) n hne_i
      unfold parity
      rw [fin2_sum_eq i]
      have hstep : lineRecover i_base Y P (i, g * (gen i) ^ n) =
          P g n + lineRecover i_base Y P (otherColor i, g * (gen (otherColor i)) ^ n) := by
        conv_lhs => unfold lineRecover
        simp only [hbe.1, hbe.2, hg1, ↓reduceDIte]
      rw [hstep, add_assoc, sign_add_self, add_zero]

lemma lineSplit_lineRecover (i_base : Fin 2) (Y : ℤ → Sign) (P : FreeGen 2 → ℤ → Sign) :
    lineSplit i_base (lineRecover i_base Y P) = (Y, P) := by
  apply Prod.ext
  · funext n; exact lineRecover_initial_line i_base Y P n
  · funext g n; exact parity_lineRecover i_base Y P g n

lemma lineRecover_lineSplit (i_base : Fin 2) (x : SignSpace 2) :
    lineRecover i_base (lineSplit i_base x).1 (lineSplit i_base x).2 = x := by
  funext c
  induction hr : lineRank i_base c using Nat.strong_induction_on generalizing c with
  | _ m ih =>
    conv_lhs => unfold lineRecover
    dsimp only
    split_ifs with hg hc
    · have hc2 : c.2 = (gen c.1) ^ (trailExp c.1 c.2) := by
        have := trailBase_mul_gen_zpow c.1 c.2; rw [hg, one_mul] at this; exact this.symm
      rcases c with ⟨ci, cg⟩; dsimp only at hc hc2 ⊢; subst hc
      change x (ci, (gen ci) ^ (trailExp ci cg)) = x (ci, cg)
      rw [← hc2]
    · have hc2 : c.2 = (gen c.1) ^ (trailExp c.1 c.2) := by
        have := trailBase_mul_gen_zpow c.1 c.2; rw [hg, one_mul] at this; exact this.symm
      have hother : otherColor c.1 = i_base := by
        clear ih hr
        rcases c with ⟨c1, c2⟩; dsimp only at hc ⊢
        fin_cases c1 <;> fin_cases i_base <;> simp_all [otherColor]
      change parity 1 (trailExp c.1 c.2) x + x (i_base, (gen i_base) ^ (trailExp c.1 c.2)) = x c
      unfold parity
      rw [fin2_sum_eq c.1, one_mul, one_mul, hother, add_assoc, sign_add_self, add_zero, ← hc2]
    · have hlt : lineRank i_base (otherColor c.1, trailBase c.1 c.2 * (gen (otherColor c.1)) ^ (trailExp c.1 c.2)) < m := by
        rw [← hr]; exact lineRank_lt_step i_base hg
      rw [ih _ hlt _ rfl]
      change parity (trailBase c.1 c.2) (trailExp c.1 c.2) x +
        x (otherColor c.1, trailBase c.1 c.2 * (gen (otherColor c.1)) ^ (trailExp c.1 c.2)) = x c
      unfold parity
      rw [fin2_sum_eq c.1, add_assoc, sign_add_self, add_zero, trailBase_mul_gen_zpow]

lemma measurable_lineRecover_coord (i_base : Fin 2) (c : Coord 2) :
    Measurable (fun yP : (ℤ → Sign) × (FreeGen 2 → ℤ → Sign) => lineRecover i_base yP.1 yP.2 c) := by
  induction hr : lineRank i_base c using Nat.strong_induction_on generalizing c with
  | _ m ih =>
    unfold lineRecover
    dsimp only
    split_ifs with hg hc
    · exact (measurable_pi_apply _).comp measurable_fst
    · exact measurable_sign_add
        ((measurable_pi_apply _).comp ((measurable_pi_apply (1 : FreeGen 2)).comp measurable_snd))
        ((measurable_pi_apply _).comp measurable_fst)
    · have hlt : lineRank i_base (otherColor c.1, trailBase c.1 c.2 * (gen (otherColor c.1)) ^ (trailExp c.1 c.2)) < m := by
        rw [← hr]; exact lineRank_lt_step i_base hg
      exact measurable_sign_add
        ((measurable_pi_apply _).comp ((measurable_pi_apply _).comp measurable_snd))
        (ih _ hlt _ rfl)

lemma measurable_lineRecover (i_base : Fin 2) :
    Measurable (fun yP : (ℤ → Sign) × (FreeGen 2 → ℤ → Sign) => lineRecover i_base yP.1 yP.2) :=
  Measurable.of_eval fun c => measurable_lineRecover_coord i_base c

lemma measurable_lineSplit (i_base : Fin 2) : Measurable (lineSplit i_base) :=
  (Measurable.of_eval fun n => measurable_pi_apply (i_base, (gen i_base) ^ n)).prodMk
    (Measurable.of_eval fun g => Measurable.of_eval fun n => measurable_parity g n)

/-- Combine positive-index parities `FreeGen 2 → ℕ+ → Sign` and nonpositive-index parities
`FreeGen 2 → {n : ℤ // n ≤ 0} → Sign` into `FreeGen 2 → ℤ → Sign`. -/
def combineAllParities (p : (FreeGen 2 → ℕ+ → Sign) × (FreeGen 2 × {n : ℤ // n ≤ 0} → Sign))
    (g : FreeGen 2) (n : ℤ) : Sign :=
  if h : 0 < n then p.1 g ⟨n.toNat, by omega⟩ else p.2 (g, ⟨n, not_lt.mp h⟩)

lemma measurable_combineAllParities : Measurable combineAllParities := by
  refine Measurable.of_eval fun g => Measurable.of_eval fun n => ?_
  unfold combineAllParities
  split_ifs with h
  · exact (measurable_pi_apply _).comp ((measurable_pi_apply g).comp measurable_fst)
  · exact (measurable_pi_apply _).comp measurable_snd

/-- Full integer parity law on `FreeGen 2 → ℤ → Sign`: independent copies across `g ∈ F_2` of
`singleCenterLaw` on `n > 0` and i.i.d. fair signs on `n ≤ 0`. -/
noncomputable def allParityLaw : Measure (FreeGen 2 → ℤ → Sign) :=
  Measure.map combineAllParities ((parityLaw 2).prod (fairProd (FreeGen 2 × {n : ℤ // n ≤ 0})))

instance instIsProbabilityAllParityLaw : IsProbabilityMeasure allParityLaw := by
  constructor
  rw [allParityLaw, Measure.map_apply measurable_combineAllParities MeasurableSet.univ,
    Set.preimage_univ, measure_univ]

lemma lineRecover_linear (i_base : Fin 2) (c : Coord 2) :
    ∃ (SY : Finset ℤ) (Spos : Finset (FreeGen 2 × ℕ+)) (Sneg : Finset (FreeGen 2 × {n : ℤ // n ≤ 0})),
      ∀ (Y : ℤ → Sign) (ppos : FreeGen 2 → ℕ+ → Sign) (pneg : FreeGen 2 × {n : ℤ // n ≤ 0} → Sign),
        lineRecover i_base Y (combineAllParities (ppos, pneg)) c =
          (∑ n ∈ SY, Y n) + (∑ q ∈ Spos, ppos q.1 q.2) + (∑ q ∈ Sneg, pneg q) := by
  induction hr : lineRank i_base c using Nat.strong_induction_on generalizing c with
  | _ m ih =>
    unfold lineRecover
    dsimp only
    split_ifs with hg hc
    · refine ⟨{trailExp c.1 c.2}, ∅, ∅, fun Y ppos pneg => ?_⟩
      simp
    · by_cases hpos : 0 < trailExp c.1 c.2
      · refine ⟨{trailExp c.1 c.2}, {(1, ⟨(trailExp c.1 c.2).toNat, by omega⟩)}, ∅,
          fun Y ppos pneg => ?_⟩
        simp [combineAllParities, hpos, add_comm]
      · refine ⟨{trailExp c.1 c.2}, ∅, {(1, ⟨trailExp c.1 c.2, not_lt.mp hpos⟩)},
          fun Y ppos pneg => ?_⟩
        simp [combineAllParities, hpos, add_comm]
    · have hlt : lineRank i_base (otherColor c.1, trailBase c.1 c.2 * (gen (otherColor c.1)) ^ (trailExp c.1 c.2)) < m := by
        rw [← hr]; exact lineRank_lt_step i_base hg
      rcases ih _ hlt _ rfl with ⟨SY, Spos, Sneg, hlin⟩
      by_cases hpos : 0 < trailExp c.1 c.2
      · let q0 : FreeGen 2 × ℕ+ := (trailBase c.1 c.2, ⟨(trailExp c.1 c.2).toNat, by omega⟩)
        refine ⟨SY, symmDiff {q0} Spos, Sneg, fun Y ppos pneg => ?_⟩
        rw [hlin Y ppos pneg]
        simp only [combineAllParities, hpos, ↓reduceDIte]
        have hsd : (∑ q ∈ symmDiff {q0} Spos, ppos q.1 q.2) = ppos q0.1 q0.2 + ∑ q ∈ Spos, ppos q.1 q.2 := by
          by_cases hq : q0 ∈ Spos
          · have : symmDiff {q0} Spos = Spos.erase q0 := by
              ext x; simp only [Finset.mem_symmDiff, Finset.mem_singleton, Finset.mem_erase]
              constructor
              · rintro (⟨rfl, hne⟩ | ⟨hx, hne⟩)
                · exact absurd hq hne
                · exact ⟨hne, hx⟩
              · rintro ⟨hne, hx⟩; exact Or.inr ⟨hx, hne⟩
            rw [this, ← Finset.add_sum_erase _ _ hq, ← add_assoc, sign_add_self, zero_add]
          · have : symmDiff {q0} Spos = insert q0 Spos := by
              ext x; simp only [Finset.mem_symmDiff, Finset.mem_singleton, Finset.mem_insert]
              constructor
              · rintro (⟨rfl, _⟩ | ⟨hx, _⟩) <;> [exact Or.inl rfl; exact Or.inr hx]
              · rintro (rfl | hx)
                · exact Or.inl ⟨rfl, hq⟩
                · exact Or.inr ⟨hx, fun h => hq (h ▸ hx)⟩
            rw [this, Finset.sum_insert hq]
        rw [hsd]; ring
      · let q0 : FreeGen 2 × {n : ℤ // n ≤ 0} := (trailBase c.1 c.2, ⟨trailExp c.1 c.2, not_lt.mp hpos⟩)
        refine ⟨SY, Spos, symmDiff {q0} Sneg, fun Y ppos pneg => ?_⟩
        rw [hlin Y ppos pneg]
        simp only [combineAllParities, hpos, ↓reduceDIte]
        have hsd : (∑ q ∈ symmDiff {q0} Sneg, pneg q) = pneg q0 + ∑ q ∈ Sneg, pneg q := by
          by_cases hq : q0 ∈ Sneg
          · have : symmDiff {q0} Sneg = Sneg.erase q0 := by
              ext x; simp only [Finset.mem_symmDiff, Finset.mem_singleton, Finset.mem_erase]
              constructor
              · rintro (⟨rfl, hne⟩ | ⟨hx, hne⟩)
                · exact absurd hq hne
                · exact ⟨hne, hx⟩
              · rintro ⟨hne, hx⟩; exact Or.inr ⟨hx, hne⟩
            rw [this, ← Finset.add_sum_erase _ _ hq, ← add_assoc, sign_add_self, zero_add]
          · have : symmDiff {q0} Sneg = insert q0 Sneg := by
              ext x; simp only [Finset.mem_symmDiff, Finset.mem_singleton, Finset.mem_insert]
              constructor
              · rintro (⟨rfl, _⟩ | ⟨hx, _⟩) <;> [exact Or.inl rfl; exact Or.inr hx]
              · rintro (rfl | hx)
                · exact Or.inl ⟨rfl, hq⟩
                · exact Or.inr ⟨hx, fun h => hq (h ▸ hx)⟩
            rw [this, Finset.sum_insert hq]
        rw [hsd]; ring

lemma signChar_lineRecover_linear (i_base : Fin 2) (A : Finset (Coord 2)) :
    ∃ (SY : Finset ℤ) (Spos : Finset (FreeGen 2 × ℕ+)) (Sneg : Finset (FreeGen 2 × {n : ℤ // n ≤ 0})),
      ∀ (Y : ℤ → Sign) (ppos : FreeGen 2 → ℕ+ → Sign) (pneg : FreeGen 2 × {n : ℤ // n ≤ 0} → Sign),
        signChar A (lineRecover i_base Y (combineAllParities (ppos, pneg))) =
          (∏ n ∈ SY, signVal (Y n)) * (∏ q ∈ Spos, signVal (ppos q.1 q.2)) *
            (∏ q ∈ Sneg, signVal (pneg q)) := by
  have hsd_prod : ∀ {ι : Type} [DecidableEq ι] (S T : Finset ι) (f : ι → Sign),
      (∏ x ∈ S, signVal (f x)) * (∏ x ∈ T, signVal (f x)) = ∏ x ∈ symmDiff S T, signVal (f x) := by
    intro ι _ S T f
    rw [← signVal_sum, ← signVal_sum, ← signVal_add, ← signVal_sum]
    congr 1
    have hdisj : Disjoint (S \ T) (T \ S) := disjoint_sdiff_sdiff
    have hS : S = (S \ T) ∪ (S ∩ T) := (Finset.sdiff_union_inter S T).symm
    have hT : T = (T \ S) ∪ (S ∩ T) := by
      rw [Finset.inter_comm]; exact (Finset.sdiff_union_inter T S).symm
    have hsd : symmDiff S T = (S \ T) ∪ (T \ S) := rfl
    rw [hsd, Finset.sum_union hdisj]
    have h1 : ∑ x ∈ S, f x = (∑ x ∈ S \ T, f x) + ∑ x ∈ S ∩ T, f x := by
      conv_lhs => rw [hS]
      exact Finset.sum_union (Finset.disjoint_sdiff_inter S T)
    have h2 : ∑ x ∈ T, f x = (∑ x ∈ T \ S, f x) + ∑ x ∈ S ∩ T, f x := by
      conv_lhs => rw [hT]
      exact Finset.sum_union (by rw [Finset.inter_comm]; exact Finset.disjoint_sdiff_inter T S)
    rw [h1, h2]
    have hcancel : (∑ x ∈ S ∩ T, f x) + (∑ x ∈ S ∩ T, f x) = 0 := sign_add_self _
    calc ((∑ x ∈ S \ T, f x) + ∑ x ∈ S ∩ T, f x) + ((∑ x ∈ T \ S, f x) + ∑ x ∈ S ∩ T, f x)
        = ((∑ x ∈ S \ T, f x) + ∑ x ∈ T \ S, f x) + ((∑ x ∈ S ∩ T, f x) + ∑ x ∈ S ∩ T, f x) := by ring
      _ = (∑ x ∈ S \ T, f x) + ∑ x ∈ T \ S, f x := by rw [hcancel, add_zero]
  induction A using Finset.induction_on with
  | empty => exact ⟨∅, ∅, ∅, fun _ _ _ => by simp [signChar]⟩
  | insert c A hc ih =>
    rcases ih with ⟨SY, Spos, Sneg, hA⟩
    rcases lineRecover_linear i_base c with ⟨TY, Tpos, Tneg, hc_lin⟩
    refine ⟨symmDiff TY SY, symmDiff Tpos Spos, symmDiff Tneg Sneg, fun Y ppos pneg => ?_⟩
    rw [signChar, Finset.prod_insert hc]
    change signVal (lineRecover i_base Y (combineAllParities (ppos, pneg)) c) *
      signChar A (lineRecover i_base Y (combineAllParities (ppos, pneg))) = _
    rw [hc_lin, hA, signVal_add, signVal_add, signVal_sum, signVal_sum, signVal_sum]
    have h1 := hsd_prod TY SY Y
    have h2 := hsd_prod Tpos Spos (fun q => ppos q.1 q.2)
    have h3 := hsd_prod Tneg Sneg pneg
    rw [← h1, ← h2, ← h3]
    ring

/-- **Key Part B Theorem**: for `k = 2` and any initial color `i_base : Fin 2`, `lineRecover i_base`
pushes `(fairProd ℤ).prod allParityLaw` to `mu (k := 2)`. -/
theorem measurePreserving_lineRecover (i_base : Fin 2) :
    MeasurePreserving (fun yP : (ℤ → Sign) × (FreeGen 2 → ℤ → Sign) => lineRecover i_base yP.1 yP.2)
      ((fairProd ℤ).prod allParityLaw) (mu (k := 2) (by omega)) := by
  have hk2 : 2 ≤ 2 := le_rfl
  refine ⟨measurable_lineRecover i_base, ?_⟩
  have : IsProbabilityMeasure (Measure.map (fun yP => lineRecover i_base yP.1 yP.2)
      ((fairProd ℤ).prod allParityLaw)) := by
    constructor
    rw [Measure.map_apply (measurable_lineRecover i_base) MeasurableSet.univ,
      Set.preimage_univ, measure_univ]
  apply measure_eq_of_signChar_eq
  intro A
  change ∫ x, signChar A x ∂Measure.map (fun yP => lineRecover i_base yP.1 yP.2)
      ((fairProd ℤ).prod allParityLaw) = ∫ x, signChar A x ∂mu hk2
  have hmeas_char : Measurable (signChar A) :=
    Finset.measurable_prod A fun c _ => (measurable_of_countable signVal).comp (measurable_pi_apply c)
  rw [integral_map (measurable_lineRecover i_base).aemeasurable hmeas_char.aestronglyMeasurable]
  -- Unfold `allParityLaw` via `combineAllParities`!
  have hprod_map : (fairProd ℤ).prod allParityLaw =
      Measure.map (Prod.map id combineAllParities)
        ((fairProd ℤ).prod ((parityLaw 2).prod (fairProd (FreeGen 2 × {n : ℤ // n ≤ 0})))) := by
    unfold allParityLaw
    have h1 := Measure.map_prod_map (μa := fairProd ℤ)
      (μc := (parityLaw 2).prod (fairProd (FreeGen 2 × {n : ℤ // n ≤ 0})))
      measurable_id measurable_combineAllParities
    rw [Measure.map_id] at h1
    exact h1
  have hmeas_comb : Measurable (Prod.map (id : (ℤ → Sign) → (ℤ → Sign)) combineAllParities) :=
    measurable_id.prodMap measurable_combineAllParities
  rw [hprod_map]
  change ∫ y, (signChar A ∘ fun yP => lineRecover i_base yP.1 yP.2) y
      ∂Measure.map (Prod.map id combineAllParities)
        ((fairProd ℤ).prod ((parityLaw 2).prod (fairProd (FreeGen 2 × {n : ℤ // n ≤ 0})))) =
      ∫ x, signChar A x ∂mu hk2
  rw [integral_map hmeas_comb.aemeasurable
    (hmeas_char.comp (measurable_lineRecover i_base)).aestronglyMeasurable]
  rcases signChar_lineRecover_linear i_base A with ⟨SY, Spos, Sneg, hlin⟩
  have heq_fn : ∀ t : (ℤ → Sign) × ((FreeGen 2 → ℕ+ → Sign) × (FreeGen 2 × {n : ℤ // n ≤ 0} → Sign)),
      (signChar A ∘ fun yP => lineRecover i_base yP.1 yP.2) (Prod.map id combineAllParities t) =
        (∏ n ∈ SY, signVal (t.1 n)) * (∏ q ∈ Spos, signVal (t.2.1 q.1 q.2)) *
          (∏ q ∈ Sneg, signVal (t.2.2 q)) :=
    fun ⟨Y, ppos, pneg⟩ => hlin Y ppos pneg
  simp_rw [heq_fn]
  -- Factor the product integral over `(Y, (ppos, pneg))`!
  have hfact : ∫ t, ((∏ n ∈ SY, signVal (t.1 n)) * (∏ q ∈ Spos, signVal (t.2.1 q.1 q.2)) *
        (∏ q ∈ Sneg, signVal (t.2.2 q)))
      ∂((fairProd ℤ).prod ((parityLaw 2).prod (fairProd (FreeGen 2 × {n : ℤ // n ≤ 0})))) =
      (∫ Y, (∏ n ∈ SY, signVal (Y n)) ∂(fairProd ℤ)) *
      ((∫ ppos, (∏ q ∈ Spos, signVal (ppos q.1 q.2)) ∂(parityLaw 2)) *
       (∫ pneg, (∏ q ∈ Sneg, signVal (pneg q)) ∂(fairProd (FreeGen 2 × {n : ℤ // n ≤ 0})))) := by
    have hrearr : ∀ t : (ℤ → Sign) × ((FreeGen 2 → ℕ+ → Sign) × (FreeGen 2 × {n : ℤ // n ≤ 0} → Sign)),
        (∏ n ∈ SY, signVal (t.1 n)) * (∏ q ∈ Spos, signVal (t.2.1 q.1 q.2)) *
          (∏ q ∈ Sneg, signVal (t.2.2 q)) =
        (∏ n ∈ SY, signVal (t.1 n)) * ((∏ q ∈ Spos, signVal (t.2.1 q.1 q.2)) *
          (∏ q ∈ Sneg, signVal (t.2.2 q))) := fun _ => mul_assoc _ _ _
    simp_rw [hrearr]
    rw [integral_prod_mul (f := fun Y : ℤ → Sign => ∏ n ∈ SY, signVal (Y n))
      (g := fun p : (FreeGen 2 → ℕ+ → Sign) × (FreeGen 2 × {n : ℤ // n ≤ 0} → Sign) =>
        (∏ q ∈ Spos, signVal (p.1 q.1 q.2)) * ∏ q ∈ Sneg, signVal (p.2 q))]
    congr 1
    exact integral_prod_mul (f := fun ppos : FreeGen 2 → ℕ+ → Sign => ∏ q ∈ Spos, signVal (ppos q.1 q.2))
      (g := fun pneg : FreeGen 2 × {n : ℤ // n ≤ 0} → Sign => ∏ q ∈ Sneg, signVal (pneg q))
  rw [hfact, integral_fairProd_prod_signVal SY, integral_fairProd_prod_signVal Sneg]
  by_cases hzero : SY = ∅ ∧ Sneg = ∅
  · rcases hzero with ⟨rfl, rfl⟩
    simp only [↓reduceIte, one_mul, mul_one]
    -- Show `A = parityBoundary (Spos.image (fun q => (q.1, (q.2 : ℤ))))`!
    have hA_eq : A = parityBoundary (Spos.image (fun q => (q.1, (q.2 : ℤ)))) := by
      -- Two finite sets with identical `signChar` on all `x : SignSpace 2` are equal!
      have hchar_eq : ∀ x : SignSpace 2,
          signChar A x = signChar (parityBoundary (Spos.image (fun q => (q.1, (q.2 : ℤ))))) x := by
        intro x
        rw [← prod_signVal_parity_eq_signChar, Finset.prod_image]
        · have hx := hlin (lineSplit i_base x).1 (fun g n => parity g (n : ℤ) x)
            (fun q => parity q.1 q.2.1 x)
          have hcomb : combineAllParities (fun g n => parity g (n : ℤ) x, fun q => parity q.1 q.2.1 x) =
              (lineSplit i_base x).2 := by
            funext g n; unfold combineAllParities lineSplit
            split_ifs with h
            · simp only [PNat.mk_coe, Int.toNat_of_nonneg (le_of_lt h)]
            · rfl
          rw [hcomb, lineRecover_lineSplit] at hx
          simpa using hx
        · rintro ⟨g₁, n₁⟩ _ ⟨g₂, n₂⟩ _ heq
          simp only [Prod.mk.injEq] at heq
          exact Prod.ext heq.1 (PNat.eq (Int.ofNat.inj heq.2))
      ext c
      by_contra hiff
      let x0 : SignSpace 2 := fun c' => if c' = c then 1 else 0
      have h1 := hchar_eq x0
      have heval : ∀ B : Finset (Coord 2), signChar B x0 = if c ∈ B then -1 else 1 := by
        intro B
        unfold signChar
        by_cases hcB : c ∈ B
        · simp only [hcB, ↓reduceIte]
          rw [Finset.prod_eq_single c]
          · simp [x0, signVal_one]
          · intro b _ hb; simp [x0, hb, signVal_zero]
          · intro h; exact absurd hcB h
        · simp only [hcB, ↓reduceIte]
          refine Finset.prod_eq_one fun b hb => ?_
          have hne : b ≠ c := fun h => hcB (h ▸ hb)
          simp [x0, hne, signVal_zero]
      rw [heval, heval] at h1
      by_cases hA : c ∈ A <;> by_cases hB : c ∈ parityBoundary (Spos.image (fun q => (q.1, (q.2 : ℤ))))
      · exact hiff ⟨fun _ => hB, fun _ => hA⟩
      · simp [hA, hB] at h1; norm_num at h1
      · simp [hA, hB] at h1; norm_num at h1
      · exact hiff ⟨fun h => absurd h hA, fun h => absurd h hB⟩
    rw [hA_eq, eq1_integral_signChar_boundary hk2 Spos]
  · -- At least one of `SY`, `Sneg` is nonempty, so LHS = 0, and `A` cannot be a positive boundary!
    trans (0 : ℝ)
    · by_cases h1 : SY = ∅
      · have h2 : Sneg ≠ ∅ := fun h => hzero ⟨h1, h⟩
        simp [h1, h2]
      · simp [h1]
    symm
    apply eq1_integral_signChar_other hk2 A
    rintro ⟨D, hAD⟩
    -- Evaluate at `ppos = 0` and an indicator on `SY` or `Sneg` to get `1 = -1`!
    by_cases hSY : SY ≠ ∅
    · rcases Finset.ne_empty_iff_nonempty.mp hSY with ⟨n0, hn0⟩
      let Y0 : ℤ → Sign := fun n => if n = n0 then 1 else 0
      let x0 := lineRecover i_base Y0 (combineAllParities (fun _ _ => 0, fun _ => 0))
      have hL : signChar A x0 = 1 := by
        rw [hAD, ← prod_signVal_parity_eq_signChar, Finset.prod_image]
        · refine Finset.prod_eq_one fun q _ => ?_
          rw [parity_lineRecover]; simp [combineAllParities, q.2.pos, signVal_zero]
        · rintro ⟨g₁, n₁⟩ _ ⟨g₂, n₂⟩ _ heq
          simp only [Prod.mk.injEq] at heq
          exact Prod.ext heq.1 (PNat.eq (Int.ofNat.inj heq.2))
      have hR := hlin Y0 (fun _ _ => 0) (fun _ => 0)
      change signChar A x0 = _ at hR
      rw [hL] at hR
      have hp1 : (∏ n ∈ SY, signVal (Y0 n)) = -1 := by
        rw [Finset.prod_eq_single n0]
        · simp [Y0, signVal_one]
        · intro n _ hn; simp [Y0, hn, signVal_zero]
        · intro h; exact absurd hn0 h
      simp [hp1, signVal_zero] at hR
      norm_num at hR
    · push Not at hSY
      have hSneg : Sneg ≠ ∅ := fun h => hzero ⟨hSY, h⟩
      rcases Finset.ne_empty_iff_nonempty.mp hSneg with ⟨q0, hq0⟩
      let pneg0 : FreeGen 2 × {n : ℤ // n ≤ 0} → Sign := fun q => if q = q0 then 1 else 0
      let x0 := lineRecover i_base (fun _ => 0) (combineAllParities (fun _ _ => 0, pneg0))
      have hL : signChar A x0 = 1 := by
        rw [hAD, ← prod_signVal_parity_eq_signChar, Finset.prod_image]
        · refine Finset.prod_eq_one fun q _ => ?_
          rw [parity_lineRecover]; simp [combineAllParities, q.2.pos, signVal_zero]
        · rintro ⟨g₁, n₁⟩ _ ⟨g₂, n₂⟩ _ heq
          simp only [Prod.mk.injEq] at heq
          exact Prod.ext heq.1 (PNat.eq (Int.ofNat.inj heq.2))
      have hR := hlin (fun _ => 0) (fun _ _ => 0) pneg0
      change signChar A x0 = _ at hR
      rw [hL] at hR
      have hp1 : (∏ q ∈ Sneg, signVal (pneg0 q)) = -1 := by
        rw [Finset.prod_eq_single q0]
        · simp [pneg0, signVal_one]
        · intro q _ hq; simp [pneg0, hq, signVal_zero]
        · intro h; exact absurd hq0 h
      simp [hp1, signVal_zero] at hR
      norm_num at hR

/-- Splitting at any base center `g_base` and color `i_base` preserves `mu (k := 2) → (fairProd ℤ) ⊗ allParityLaw`. -/
def lineSplitAt (i_base : Fin 2) (g_base : FreeGen 2) (x : SignSpace 2) :
    (ℤ → Sign) × (FreeGen 2 → ℤ → Sign) :=
  (fun n => x (i_base, g_base * (gen i_base) ^ n), fun g n => parity g n x)

lemma measurePreserving_allParityLaw_shift (a : FreeGen 2) :
    MeasurePreserving (fun (P : FreeGen 2 → ℤ → Sign) (g : FreeGen 2) => P (a⁻¹ * g))
      allParityLaw allParityLaw := by
  have hmeas : Measurable (fun (P : FreeGen 2 → ℤ → Sign) (g : FreeGen 2) => P (a⁻¹ * g)) :=
    Measurable.of_eval fun g => measurable_pi_apply (a⁻¹ * g)
  refine ⟨hmeas, ?_⟩
  unfold allParityLaw
  rw [Measure.map_map hmeas measurable_combineAllParities]
  let fpos : (FreeGen 2 → ℕ+ → Sign) → (FreeGen 2 → ℕ+ → Sign) := fun p g => p (a⁻¹ * g)
  let fneg : (FreeGen 2 × {n : ℤ // n ≤ 0} → Sign) → (FreeGen 2 × {n : ℤ // n ≤ 0} → Sign) :=
    fun p q => p (a⁻¹ * q.1, q.2)
  have hmp_pos : MeasurePreserving fpos (parityLaw 2) (parityLaw 2) :=
    measurePreserving_parityLaw_shift a
  have hmp_neg : MeasurePreserving fneg (fairProd (FreeGen 2 × {n : ℤ // n ≤ 0}))
      (fairProd (FreeGen 2 × {n : ℤ // n ≤ 0})) := by
    let e : (FreeGen 2 × {n : ℤ // n ≤ 0}) ≃ (FreeGen 2 × {n : ℤ // n ≤ 0}) :=
      (Equiv.mulLeft a).prodCongr (Equiv.refl _)
    have hmap := Measure.infinitePi_map_piCongrLeft (μ := fun _ : FreeGen 2 × {n : ℤ // n ≤ 0} => fairCoin) e
    have hfun : fneg = MeasurableEquiv.piCongrLeft (fun _ => Sign) e := by
      funext p ⟨g, n⟩; simp [fneg, MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft, e]
    exact ⟨Measurable.of_eval fun q => measurable_pi_apply (a⁻¹ * q.1, q.2), by rw [hfun]; exact hmap⟩
  have hcomp : (fun P g => P (a⁻¹ * g)) ∘ combineAllParities =
      combineAllParities ∘ Prod.map fpos fneg := by
    funext ⟨ppos, pneg⟩ g n
    simp only [Function.comp_apply, Prod.map_apply, combineAllParities, fpos, fneg]
  rw [hcomp, ← Measure.map_map measurable_combineAllParities (hmp_pos.measurable.prodMap hmp_neg.measurable),
    (hmp_pos.prod hmp_neg).map_eq]

theorem measurePreserving_lineSplitAt (i_base : Fin 2) (g_base : FreeGen 2) :
    MeasurePreserving (lineSplitAt i_base g_base) (mu (k := 2) (by omega))
      ((fairProd ℤ).prod allParityLaw) := by
  have hk2 : 2 ≤ 2 := le_rfl
  have hrec := measurePreserving_lineRecover i_base
  have hsplit1 : MeasurePreserving (lineSplit i_base) (mu hk2) ((fairProd ℤ).prod allParityLaw) := by
    refine ⟨measurable_lineSplit i_base, ?_⟩
    rw [← hrec.map_eq, Measure.map_map (measurable_lineSplit i_base) (measurable_lineRecover i_base)]
    have hid : (lineSplit i_base) ∘ (fun yP => lineRecover i_base yP.1 yP.2) = id := by
      funext ⟨Y, P⟩; exact lineSplit_lineRecover i_base Y P
    rw [hid, Measure.map_id]
  have hcomp : lineSplitAt i_base g_base =
      (Prod.map id (fun P g => P (g_base⁻¹ * g))) ∘ (lineSplit i_base) ∘ (shiftAct g_base⁻¹) := by
    funext x
    apply Prod.ext
    · funext n; simp [lineSplitAt, lineSplit, shiftAct]
    · funext g n
      simp only [Function.comp_apply, Prod.map_apply, id_eq, lineSplitAt, lineSplit, parity, shiftAct,
        inv_inv, mul_assoc, mul_inv_cancel_left]
  rw [hcomp]
  exact ((MeasurePreserving.id (fairProd ℤ)).prod (measurePreserving_allParityLaw_shift g_base)).comp
    (hsplit1.comp (measurePreserving_shiftAct hk2 g_base⁻¹))

/-! ### Part C (Helpers): Fiberwise Measure Preservation, Infinite Products, and Good Periods -/

lemma mp_prod_swap {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]
    (μ : Measure A) (ν : Measure B) [SFinite μ] [SFinite ν] :
    MeasurePreserving Prod.swap (μ.prod ν) (ν.prod μ) :=
  ⟨measurable_swap, Measure.prod_swap⟩

lemma mp_prod_assoc {A B C : Type*} [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace C]
    (μ : Measure A) (ν : Measure B) (ρ : Measure C) [SigmaFinite μ] [SigmaFinite ν] [SigmaFinite ρ] :
    MeasurePreserving (fun p : (A × B) × C => (p.1.1, (p.1.2, p.2)))
      ((μ.prod ν).prod ρ) (μ.prod (ν.prod ρ)) := by
  have hm : Measurable (fun p : (A × B) × C => (p.1.1, (p.1.2, p.2))) :=
    (measurable_fst.comp measurable_fst).prodMk ((measurable_snd.comp measurable_fst).prodMk measurable_snd)
  refine ⟨hm, ?_⟩
  symm
  refine Measure.prod_eq fun s t hs ht => ?_
  rw [Measure.map_apply hm (hs.prod ht), Measure.prod_apply (hm (hs.prod ht)),
    lintegral_prod _ (measurable_measure_prodMk_left (hm (hs.prod ht))).aemeasurable]
  have hinner : ∀ a : A,
      (∫⁻ b, ρ (Prod.mk (a, b) ⁻¹' ((fun p : (A × B) × C => (p.1.1, (p.1.2, p.2))) ⁻¹' (s ×ˢ t))) ∂ν) =
      s.indicator (fun _ => (ν.prod ρ) t) a := by
    intro a
    by_cases ha : a ∈ s
    · simp only [Set.indicator_of_mem ha]
      rw [Measure.prod_apply ht]
      refine lintegral_congr fun b => ?_
      congr 1; ext c; simp [ha]
    · simp only [Set.indicator_of_notMem ha]
      have h0 : ∀ b : B, ρ (Prod.mk (a, b) ⁻¹' ((fun p : (A × B) × C => (p.1.1, (p.1.2, p.2))) ⁻¹' (s ×ˢ t))) = 0 := by
        intro b
        have hemp : Prod.mk (a, b) ⁻¹' ((fun p : (A × B) × C => (p.1.1, (p.1.2, p.2))) ⁻¹' (s ×ˢ t)) = ∅ := by
          ext c; simp [ha]
        rw [hemp, measure_empty]
      simp [h0]
  simp_rw [hinner, lintegral_indicator hs, setLIntegral_const, mul_comm]

lemma measurePreserving_infinitePi_eval {I : Type*} {A : I → Type*} [∀ i, MeasurableSpace (A i)]
    (μ : ∀ i, Measure (A i)) [∀ i, IsProbabilityMeasure (μ i)] (i₀ : I) :
    MeasurePreserving (fun x : ∀ i, A i => x i₀) (Measure.infinitePi μ) (μ i₀) := by
  refine ⟨measurable_pi_apply i₀, ?_⟩
  ext s hs
  rw [Measure.map_apply (measurable_pi_apply i₀) hs]
  have hpre : (fun x : ∀ i, A i => x i₀) ⁻¹' s =
      Set.pi (({i₀} : Finset I) : Set I) (fun i => if h : i = i₀ then h ▸ s else Set.univ) := by
    ext x; simp
  rw [hpre, Measure.infinitePi_pi (μ := μ) (fun i hi => by
    have hii : i = i₀ := Finset.mem_singleton.mp hi
    subst hii; simpa using hs)]
  simp

lemma mp_prod_assoc_symm {A B C : Type*} [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace C]
    (μ : Measure A) (ν : Measure B) (ρ : Measure C) [SigmaFinite μ] [SigmaFinite ν] [SigmaFinite ρ] :
    MeasurePreserving (fun p : A × (B × C) => ((p.1, p.2.1), p.2.2))
      (μ.prod (ν.prod ρ)) ((μ.prod ν).prod ρ) := by
  have h1 := mp_prod_assoc μ ν ρ
  have hm : Measurable (fun p : A × (B × C) => ((p.1, p.2.1), p.2.2)) :=
    (measurable_fst.prodMk (measurable_fst.comp measurable_snd)).prodMk (measurable_snd.comp measurable_snd)
  refine ⟨hm, ?_⟩
  rw [← h1.map_eq, Measure.map_map hm h1.measurable]
  have hid : (fun p : A × (B × C) => ((p.1, p.2.1), p.2.2)) ∘ (fun p : (A × B) × C => (p.1.1, (p.1.2, p.2))) = id := by
    funext ⟨⟨a, b⟩, c⟩; rfl
  rw [hid, Measure.map_id]

/-- General zipping of two dependent `Measure.infinitePi`s into one `Measure.infinitePi` of products. -/
lemma infinitePi_prod_map_zip_dep {I : Type*} {A B : I → Type*}
    [∀ i, MeasurableSpace (A i)] [∀ i, MeasurableSpace (B i)]
    (α : ∀ i, Measure (A i)) (β : ∀ i, Measure (B i))
    [∀ i, IsProbabilityMeasure (α i)] [∀ i, IsProbabilityMeasure (β i)] :
    MeasurePreserving (fun (fg : (∀ i, A i) × (∀ i, B i)) (i : I) => (fg.1 i, fg.2 i))
      ((Measure.infinitePi α).prod (Measure.infinitePi β))
      (Measure.infinitePi (fun i => (α i).prod (β i))) := by
  have hmeas : Measurable (fun (fg : (∀ i, A i) × (∀ i, B i)) (i : I) => (fg.1 i, fg.2 i)) :=
    Measurable.of_eval fun i => ((measurable_pi_apply i).comp measurable_fst).prodMk
      ((measurable_pi_apply i).comp measurable_snd)
  refine ⟨hmeas, ?_⟩
  have : IsProbabilityMeasure (Measure.map (fun (fg : (∀ i, A i) × (∀ i, B i)) (i : I) => (fg.1 i, fg.2 i))
      ((Measure.infinitePi α).prod (Measure.infinitePi β))) := by
    constructor
    rw [Measure.map_apply hmeas MeasurableSet.univ, Set.preimage_univ, measure_univ]
  refine Measure.eq_infinitePi_generateFrom (μ := fun i => (α i).prod (β i))
    (C := fun i => Set.image2 (fun U V => U ×ˢ V)
      {s : Set (A i) | MeasurableSet s} {t : Set (B i) | MeasurableSet t})
    (fun _ => generateFrom_prod) (fun _ => isPiSystem_prod) ?_
  intro s t ht
  have hex : ∀ i : s, ∃ (U : Set (A i.1)) (V : Set (B i.1)), MeasurableSet U ∧ MeasurableSet V ∧ U ×ˢ V = t i.1 := by
    intro i; rcases ht i.1 i.2 with ⟨U, hU, V, hV, hUV⟩; exact ⟨U, V, hU, hV, hUV⟩
  choose U V hU hV hUV using hex
  have hmeas_pi : MeasurableSet (Set.pi (s : Set I) t) :=
    MeasurableSet.pi s.countable_toSet fun i hi => by rw [← hUV ⟨i, hi⟩]; exact (hU ⟨i, hi⟩).prod (hV ⟨i, hi⟩)
  rw [Measure.map_apply hmeas hmeas_pi]
  let SA : Set (∀ i, A i) := Set.pi (s : Set I) (fun i => if hi : i ∈ s then U ⟨i, hi⟩ else Set.univ)
  let SB : Set (∀ i, B i) := Set.pi (s : Set I) (fun i => if hi : i ∈ s then V ⟨i, hi⟩ else Set.univ)
  have hpre : (fun (fg : (∀ i, A i) × (∀ i, B i)) (i : I) => (fg.1 i, fg.2 i)) ⁻¹' Set.pi (s : Set I) t =
      SA ×ˢ SB := by
    ext ⟨f, g⟩
    simp only [Set.mem_preimage, Set.mem_pi, Finset.mem_coe, Set.mem_prod, SA, SB]
    constructor
    · intro h
      exact ⟨fun i hi => by have := h i hi; rw [← hUV ⟨i, hi⟩] at this; simpa [hi] using this.1,
             fun i hi => by have := h i hi; rw [← hUV ⟨i, hi⟩] at this; simpa [hi] using this.2⟩
    · rintro ⟨hf, hg⟩ i hi
      rw [← hUV ⟨i, hi⟩]
      exact ⟨by simpa [hi] using hf i hi, by simpa [hi] using hg i hi⟩
  rw [hpre, Measure.prod_prod,
    Measure.infinitePi_pi (μ := α) (fun i hi => by simp only [hi, ↓reduceDIte]; exact hU ⟨i, hi⟩),
    Measure.infinitePi_pi (μ := β) (fun i hi => by simp only [hi, ↓reduceDIte]; exact hV ⟨i, hi⟩),
    ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i hi => ?_
  simp only [hi, ↓reduceDIte]
  rw [← hUV ⟨i, hi⟩, Measure.prod_prod]

/-- General uncurrying `(H → ∀ j, A j) → (∀ p : H × J, A p.2)` preserves `Measure.infinitePi`. -/
lemma infinitePi_map_uncurry_dep {H J : Type*} {A : J → Type*} [∀ j, MeasurableSpace (A j)]
    (μ : ∀ j, Measure (A j)) [∀ j, IsProbabilityMeasure (μ j)] :
    MeasurePreserving (fun (f : H → ∀ j, A j) (p : H × J) => f p.1 p.2)
      (Measure.infinitePi (fun _ : H => Measure.infinitePi μ))
      (Measure.infinitePi (fun p : H × J => μ p.2)) := by
  have hmeas : Measurable (fun (f : H → ∀ j, A j) (p : H × J) => f p.1 p.2) :=
    Measurable.of_eval fun p => (measurable_pi_apply p.2).comp (measurable_pi_apply p.1)
  refine ⟨hmeas, ?_⟩
  have : IsProbabilityMeasure (Measure.map (fun (f : H → ∀ j, A j) (p : H × J) => f p.1 p.2)
      (Measure.infinitePi (fun _ : H => Measure.infinitePi μ))) := by
    constructor
    rw [Measure.map_apply hmeas MeasurableSet.univ, Set.preimage_univ, measure_univ]
  refine Measure.eq_infinitePi (μ := fun p : H × J => μ p.2) fun s t ht => ?_
  rw [Measure.map_apply hmeas (MeasurableSet.pi s.countable_toSet ht)]
  let H_s : Finset H := s.image Prod.fst
  let J_of (h : H) : Finset J := (s.filter (fun p => p.1 = h)).image Prod.snd
  let u (h : H) : Set (∀ j, A j) :=
    Set.pi (J_of h : Set J) (fun j => if hp : (h, j) ∈ s then t (h, j) else Set.univ)
  have hpre : (fun (f : H → ∀ j, A j) (p : H × J) => f p.1 p.2) ⁻¹' Set.pi (s : Set (H × J)) t =
      Set.pi (H_s : Set H) u := by
    ext f
    simp only [Set.mem_preimage, Set.mem_pi, Finset.mem_coe, H_s, Finset.mem_image, u, J_of,
      Finset.mem_filter]
    constructor
    · rintro hf h ⟨p, hp, rfl⟩ j ⟨⟨qh, qj⟩, ⟨hqs, hq1⟩, hq2⟩
      dsimp only at hq1 hq2; cases hq1; cases hq2
      simp only [hqs, ↓reduceDIte]; exact hf _ hqs
    · rintro hf ⟨h, j⟩ hp
      have h1 := hf h ⟨(h, j), hp, rfl⟩ j ⟨(h, j), ⟨hp, rfl⟩, rfl⟩
      simpa [hp] using h1
  rw [hpre, Measure.infinitePi_pi (μ := fun _ : H => Measure.infinitePi μ) fun h _ =>
    MeasurableSet.pi (J_of h).countable_toSet fun j _ => by
      split_ifs with hp
      · exact ht (h, j) hp
      · exact MeasurableSet.univ]
  have hinner : ∀ h ∈ H_s, (Measure.infinitePi μ) (u h) =
      ∏ p ∈ s.filter (fun p => p.1 = h), (μ p.2) (t p) := by
    intro h _
    dsimp [u]
    rw [Measure.infinitePi_pi (μ := μ) fun j _ => by
      split_ifs with hp
      · exact ht (h, j) hp
      · exact MeasurableSet.univ]
    refine Finset.prod_bij (fun j hj => (h, j))
      (fun j hj => by
        rcases Finset.mem_image.mp hj with ⟨⟨h', j'⟩, hmem, rfl⟩
        rcases Finset.mem_filter.mp hmem with ⟨hs, rfl⟩
        exact Finset.mem_filter.mpr ⟨hs, rfl⟩)
      (fun _ _ _ _ heq => congrArg Prod.snd heq)
      (fun ⟨h', j'⟩ hmem => by
        rcases Finset.mem_filter.mp hmem with ⟨hs, rfl⟩
        exact ⟨j', Finset.mem_image.mpr ⟨(h', j'), Finset.mem_filter.mpr ⟨hs, rfl⟩, rfl⟩, rfl⟩)
      (fun j hj => by
        rcases Finset.mem_image.mp hj with ⟨⟨h', j'⟩, hmem, rfl⟩
        rcases Finset.mem_filter.mp hmem with ⟨hs, rfl⟩
        simp [hs])
  rw [Finset.prod_congr rfl hinner, ← Finset.prod_fiberwise_of_maps_to (g := Prod.fst)
    (fun p hp => Finset.mem_image.mpr ⟨p, hp, rfl⟩)]

/-- Fiberwise measure preservation on the left factor of a product measure (via Tonelli). -/
lemma measurePreserving_prod_fiber_left {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]
    {μ : Measure A} {ν : Measure B} [SFinite μ] [SFinite ν]
    {F : A → B → A} (hF_meas : Measurable (fun p : A × B => F p.1 p.2))
    (hF_mp : ∀ b : B, MeasurePreserving (fun a => F a b) μ μ) :
    MeasurePreserving (fun p : A × B => (F p.1 p.2, p.2)) (μ.prod ν) (μ.prod ν) := by
  have hmeas : Measurable (fun p : A × B => (F p.1 p.2, p.2)) := hF_meas.prodMk measurable_snd
  refine ⟨hmeas, ?_⟩
  ext S hS
  rw [Measure.map_apply hmeas hS, Measure.prod_apply_symm (hmeas hS), Measure.prod_apply_symm hS]
  refine lintegral_congr fun b => ?_
  have hSb : MeasurableSet {a | (a, b) ∈ S} :=
    hS.preimage (measurable_id.prodMk measurable_const)
  have hpre : {a | (a, b) ∈ (fun p : A × B => (F p.1 p.2, p.2)) ⁻¹' S} =
      (fun a => F a b) ⁻¹' {a | (a, b) ∈ S} := rfl
  change μ {a | (a, b) ∈ (fun p : A × B => (F p.1 p.2, p.2)) ⁻¹' S} = μ {a | (a, b) ∈ S}
  rw [hpre, (hF_mp b).measure_preimage hSb.nullMeasurableSet]

/-- Fiberwise measure preservation on the right factor of a product measure (via Tonelli). -/
lemma measurePreserving_prod_fiber_right {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]
    {μ : Measure A} {ν : Measure B} [SFinite μ] [SFinite ν]
    {G : A → B → B} (hG_meas : Measurable (fun p : A × B => G p.1 p.2))
    (hG_mp : ∀ a : A, MeasurePreserving (fun b => G a b) ν ν) :
    MeasurePreserving (fun p : A × B => (p.1, G p.1 p.2)) (μ.prod ν) (μ.prod ν) := by
  have hmeas : Measurable (fun p : A × B => (p.1, G p.1 p.2)) := measurable_fst.prodMk hG_meas
  refine ⟨hmeas, ?_⟩
  ext S hS
  rw [Measure.map_apply hmeas hS, Measure.prod_apply (hmeas hS), Measure.prod_apply hS]
  refine lintegral_congr fun a => ?_
  have hSa : MeasurableSet (Prod.mk a ⁻¹' S) := hS.preimage (measurable_const.prodMk measurable_id)
  have hpre : Prod.mk a ⁻¹' ((fun p : A × B => (p.1, G p.1 p.2)) ⁻¹' S) =
      (fun b => G a b) ⁻¹' (Prod.mk a ⁻¹' S) := rfl
  rw [hpre, (hG_mp a).measure_preimage hSa.nullMeasurableSet]

/-- Splitting a product space `I → A` along a predicate `P : I → Prop` preserves `Measure.infinitePi`. -/
lemma infinitePi_split_subtype {I : Type*} {A : I → Type*} [∀ i, MeasurableSpace (A i)]
    (μ : ∀ i, Measure (A i)) [∀ i, IsProbabilityMeasure (μ i)] (P : I → Prop) :
    MeasurePreserving
      (fun (u : ∀ i, A i) => (fun i : {x // P x} => u i.1, fun i : {x // ¬ P x} => u i.1))
      (Measure.infinitePi μ)
      ((Measure.infinitePi fun i : {x // P x} => μ i.1).prod
        (Measure.infinitePi fun i : {x // ¬ P x} => μ i.1)) ∧
    MeasurePreserving
      (fun (p : (∀ i : {x // P x}, A i.1) × (∀ i : {x // ¬ P x}, A i.1)) (i : I) =>
        if h : P i then p.1 ⟨i, h⟩ else p.2 ⟨i, h⟩)
      ((Measure.infinitePi fun i : {x // P x} => μ i.1).prod
        (Measure.infinitePi fun i : {x // ¬ P x} => μ i.1))
      (Measure.infinitePi μ) := by
  let split : (∀ i, A i) → (∀ i : {x // P x}, A i.1) × (∀ i : {x // ¬ P x}, A i.1) :=
    fun u => (fun i => u i.1, fun i => u i.1)
  let recomb : (∀ i : {x // P x}, A i.1) × (∀ i : {x // ¬ P x}, A i.1) → (∀ i, A i) :=
    fun p i => if h : P i then p.1 ⟨i, h⟩ else p.2 ⟨i, h⟩
  have hsplit_meas : Measurable split :=
    (Measurable.of_eval fun i => measurable_pi_apply i.1).prodMk
      (Measurable.of_eval fun i => measurable_pi_apply i.1)
  have hrecomb_meas : Measurable recomb := by
    refine Measurable.of_eval fun i => ?_
    by_cases h : P i
    · have heq : (fun p : (∀ j : {x // P x}, A j.1) × (∀ j : {x // ¬ P x}, A j.1) => recomb p i) =
          fun p => p.1 (⟨i, h⟩ : {x // P x}) := by funext p; simp [recomb, h]
      rw [heq]
      exact (measurable_pi_apply (⟨i, h⟩ : {x // P x})).comp measurable_fst
    · have heq : (fun p : (∀ j : {x // P x}, A j.1) × (∀ j : {x // ¬ P x}, A j.1) => recomb p i) =
          fun p => p.2 (⟨i, h⟩ : {x // ¬ P x}) := by funext p; simp [recomb, h]
      rw [heq]
      exact (measurable_pi_apply (⟨i, h⟩ : {x // ¬ P x})).comp measurable_snd
  have hrecomb_map : Measure.map recomb
      ((Measure.infinitePi fun i : {x // P x} => μ i.1).prod
        (Measure.infinitePi fun i : {x // ¬ P x} => μ i.1)) = Measure.infinitePi μ := by
    have : IsProbabilityMeasure (Measure.map recomb
        ((Measure.infinitePi fun i : {x // P x} => μ i.1).prod
          (Measure.infinitePi fun i : {x // ¬ P x} => μ i.1))) := by
      constructor
      rw [Measure.map_apply hrecomb_meas MeasurableSet.univ, Set.preimage_univ, measure_univ]
    refine Measure.eq_infinitePi (μ := μ) fun s t ht => ?_
    rw [Measure.map_apply hrecomb_meas (MeasurableSet.pi s.countable_toSet ht)]
    let s1 : Finset {x // P x} := s.subtype P
    let s2 : Finset {x // ¬ P x} := s.subtype (fun x => ¬ P x)
    have hpre : recomb ⁻¹' Set.pi (s : Set I) t =
        (Set.pi (s1 : Set {x // P x}) (fun i => t i.1)) ×ˢ
        (Set.pi (s2 : Set {x // ¬ P x}) (fun i => t i.1)) := by
      ext ⟨u1, u2⟩
      simp only [Set.mem_preimage, Set.mem_pi, Finset.mem_coe, Set.mem_prod, s1, s2,
        Finset.mem_subtype, recomb]
      constructor
      · intro h
        exact ⟨fun i hi => by have := h i.1 hi; simpa [i.2] using this,
               fun i hi => by have := h i.1 hi; simpa [i.2] using this⟩
      · rintro ⟨h1, h2⟩ i hi
        by_cases hp : P i
        · simp only [hp, ↓reduceDIte]; exact h1 ⟨i, hp⟩ hi
        · simp only [hp, ↓reduceDIte]; exact h2 ⟨i, hp⟩ hi
    rw [hpre, Measure.prod_prod,
      Measure.infinitePi_pi (μ := fun i : {x // P x} => μ i.1) (fun i hi => ht i.1 (Finset.mem_subtype.mp hi)),
      Measure.infinitePi_pi (μ := fun i : {x // ¬ P x} => μ i.1) (fun i hi => ht i.1 (Finset.mem_subtype.mp hi))]
    have hsub1 : (∏ i ∈ s1, (μ i.1) (t i.1)) = ∏ i ∈ s.filter P, (μ i) (t i) :=
      Finset.prod_bij (fun i _ => i.1)
        (fun i hi => Finset.mem_filter.mpr ⟨Finset.mem_subtype.mp hi, i.2⟩)
        (fun _ _ _ _ h => Subtype.ext h)
        (fun i hi => ⟨⟨i, (Finset.mem_filter.mp hi).2⟩, Finset.mem_subtype.mpr (Finset.mem_filter.mp hi).1, rfl⟩)
        (fun _ _ => rfl)
    have hsub2 : (∏ i ∈ s2, (μ i.1) (t i.1)) = ∏ i ∈ s.filter (fun x => ¬ P x), (μ i) (t i) :=
      Finset.prod_bij (fun i _ => i.1)
        (fun i hi => Finset.mem_filter.mpr ⟨Finset.mem_subtype.mp hi, i.2⟩)
        (fun _ _ _ _ h => Subtype.ext h)
        (fun i hi => ⟨⟨i, (Finset.mem_filter.mp hi).2⟩, Finset.mem_subtype.mpr (Finset.mem_filter.mp hi).1, rfl⟩)
        (fun _ _ => rfl)
    rw [hsub1, hsub2, Finset.prod_filter_mul_prod_filter_not]
  have hsplit_map : Measure.map split (Measure.infinitePi μ) =
      (Measure.infinitePi fun i : {x // P x} => μ i.1).prod
        (Measure.infinitePi fun i : {x // ¬ P x} => μ i.1) := by
    rw [← hrecomb_map, Measure.map_map hsplit_meas hrecomb_meas]
    have hid : split ∘ recomb = id := by
      funext ⟨u1, u2⟩
      apply Prod.ext <;> funext i <;> simp [split, recomb, i.2]
    rw [hid, Measure.map_id]
  exact ⟨⟨hsplit_meas, hsplit_map⟩, ⟨hrecomb_meas, hrecomb_map⟩⟩

lemma fairCoin_map_add (c : Sign) : Measure.map (fun s : Sign => s + c) fairCoin = fairCoin := by
  rcases sign_cases c with rfl | rfl
  · simp
  · ext U hU
    rw [Measure.map_apply (measurable_of_countable _) hU]
    simp only [fairCoin, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply,
      Measure.dirac_apply' _ ((measurable_of_countable _) hU),
      Measure.dirac_apply' _ hU, Set.indicator_apply, Set.mem_preimage, zero_add,
      sign_one_add_one, Pi.one_apply]
    rw [add_comm]

lemma fairProd_map_add {I : Type*} (c : I → Sign) :
    MeasurePreserving (fun u : I → Sign => fun i => u i + c i) (fairProd I) (fairProd I) := by
  have hmeas : Measurable (fun u : I → Sign => fun i => u i + c i) :=
    Measurable.of_eval fun i => (measurable_of_countable (fun s : Sign => s + c i)).comp (measurable_pi_apply i)
  refine ⟨hmeas, ?_⟩
  have : IsProbabilityMeasure (Measure.map (fun u : I → Sign => fun i => u i + c i) (fairProd I)) := by
    constructor
    rw [Measure.map_apply hmeas MeasurableSet.univ, Set.preimage_univ, measure_univ]
  refine Measure.eq_infinitePi (μ := fun _ : I => fairCoin) fun s t ht => ?_
  rw [Measure.map_apply hmeas (MeasurableSet.pi s.countable_toSet ht)]
  have hpre : (fun u : I → Sign => fun i => u i + c i) ⁻¹' Set.pi (s : Set I) t =
      Set.pi (s : Set I) (fun i => (fun z : Sign => z + c i) ⁻¹' t i) := by
    ext u; simp [Set.mem_pi]
  rw [hpre, fairProd, Measure.infinitePi_pi (μ := fun _ : I => fairCoin)
    (fun i hi => measurable_of_countable _ (ht i hi))]
  refine Finset.prod_congr rfl fun i hi => ?_
  rw [← Measure.map_apply (measurable_of_countable _) (ht i hi), fairCoin_map_add]

/-- Shifting coordinates in `P` by any measurable function of coordinates in `¬ P` preserves `fairProd I`. -/
lemma fairProd_fiber_shift_mp {I : Type*} (P : I → Prop)
    (offset : ({x : I // ¬ P x} → Sign) → {x : I // P x} → Sign)
    (hoff : Measurable offset) :
    MeasurePreserving
      (fun u : I → Sign => fun i => if h : P i then u i + offset (fun j => u j.1) ⟨i, h⟩ else u i)
      (fairProd I) (fairProd I) := by
  have ⟨hsplit, hrecomb⟩ := infinitePi_split_subtype (fun _ : I => fairCoin) P
  let F : ({x // P x} → Sign) → ({x // ¬ P x} → Sign) → ({x // P x} → Sign) :=
    fun u_in u_out a => u_in a + offset u_out a
  have hF_meas : Measurable (fun p : ({x // P x} → Sign) × ({x // ¬ P x} → Sign) => F p.1 p.2) :=
    Measurable.of_eval fun a =>
      measurable_sign_add ((measurable_pi_apply a).comp measurable_fst)
        ((measurable_pi_apply a).comp (hoff.comp measurable_snd))
  have hF_mp : ∀ u_out : {x // ¬ P x} → Sign,
      MeasurePreserving (fun u_in => F u_in u_out) (fairProd {x // P x}) (fairProd {x // P x}) :=
    fun u_out => fairProd_map_add (offset u_out)
  have hmid := measurePreserving_prod_fiber_left (μ := fairProd {x // P x})
    (ν := fairProd {x // ¬ P x}) hF_meas hF_mp
  have hcomp : (fun u : I → Sign => fun i => if h : P i then u i + offset (fun j => u j.1) ⟨i, h⟩ else u i) =
      (fun (p : ({x // P x} → Sign) × ({x // ¬ P x} → Sign)) i => if h : P i then p.1 ⟨i, h⟩ else p.2 ⟨i, h⟩) ∘
        (fun p => (F p.1 p.2, p.2)) ∘
        (fun u => (fun i : {x // P x} => u i.1, fun i : {x // ¬ P x} => u i.1)) := by
    funext u i; simp [F]
  rw [hcomp]
  exact hrecomb.comp (hmid.comp hsplit)

/-- Coordinatewise pushforward of `Measure.infinitePi`. -/
lemma infinitePi_map_pi_fun {I : Type*} {A B : I → Type*}
    [∀ i, MeasurableSpace (A i)] [∀ i, MeasurableSpace (B i)]
    (μ : ∀ i, Measure (A i)) (ν : ∀ i, Measure (B i))
    [∀ i, IsProbabilityMeasure (μ i)] [∀ i, IsProbabilityMeasure (ν i)]
    (f : ∀ i, A i → B i) (hf : ∀ i, MeasurePreserving (f i) (μ i) (ν i)) :
    MeasurePreserving (fun (x : ∀ i, A i) (i : I) => f i (x i))
      (Measure.infinitePi μ) (Measure.infinitePi ν) := by
  have hmeas : Measurable (fun (x : ∀ i, A i) (i : I) => f i (x i)) :=
    Measurable.of_eval fun i => (hf i).measurable.comp (measurable_pi_apply i)
  refine ⟨hmeas, ?_⟩
  have : IsProbabilityMeasure (Measure.map (fun (x : ∀ i, A i) (i : I) => f i (x i)) (Measure.infinitePi μ)) := by
    constructor
    rw [Measure.map_apply hmeas MeasurableSet.univ, Set.preimage_univ, measure_univ]
  refine Measure.eq_infinitePi (μ := ν) fun s t ht => ?_
  rw [Measure.map_apply hmeas (MeasurableSet.pi s.countable_toSet ht)]
  have hpre : (fun (x : ∀ i, A i) (i : I) => f i (x i)) ⁻¹' Set.pi (s : Set I) t =
      Set.pi (s : Set I) (fun i => f i ⁻¹' t i) := by
    ext x; simp [Set.mem_pi]
  rw [hpre, Measure.infinitePi_pi (μ := μ) (fun i hi => (hf i).measurable (ht i hi))]
  refine Finset.prod_congr rfl fun i hi => ?_
  rw [← Measure.map_apply (hf i).measurable (ht i hi), (hf i).map_eq]

/-- Combine positive and nonpositive parities at a single center into `ℤ → Sign`. -/
def combZ (p : (ℕ+ → Sign) × ({n : ℤ // n ≤ 0} → Sign)) (n : ℤ) : Sign :=
  if h : 0 < n then p.1 ⟨n.toNat, by omega⟩ else p.2 ⟨n, not_lt.mp h⟩

lemma measurable_combZ : Measurable combZ := by
  refine Measurable.of_eval fun n => ?_
  unfold combZ
  split_ifs with h
  · exact (measurable_pi_apply _).comp measurable_fst
  · exact (measurable_pi_apply _).comp measurable_snd

/-- Law of all integer parities at a single center `g ∈ F_2`. -/
noncomputable def rawSingleLaw : Measure (ℤ → Sign) :=
  Measure.map combZ (singleCenterLaw.prod (fairProd {n : ℤ // n ≤ 0}))

instance instIsProbabilityRawSingleLaw : IsProbabilityMeasure rawSingleLaw := by
  constructor
  rw [rawSingleLaw, Measure.map_apply measurable_combZ MeasurableSet.univ,
    Set.preimage_univ, measure_univ]

lemma allParityLaw_eq_infinitePi :
    allParityLaw = Measure.infinitePi (fun _ : FreeGen 2 => rawSingleLaw) := by
  have hcurry : Measure.map (fun (f : FreeGen 2 × {n : ℤ // n ≤ 0} → Sign) g n => f (g, n))
      (fairProd (FreeGen 2 × {n : ℤ // n ≤ 0})) =
      Measure.infinitePi (fun _ : FreeGen 2 => fairProd {n : ℤ // n ≤ 0}) :=
    infinitePi_map_curry fairCoin
  have hmeas_curry : Measurable (fun (f : FreeGen 2 × {n : ℤ // n ≤ 0} → Sign) g n => f (g, n)) :=
    Measurable.of_eval fun g => Measurable.of_eval fun n => measurable_pi_apply (g, n)
  have hzip := infinitePi_prod_map_zip (H := FreeGen 2) singleCenterLaw (fairProd {n : ℤ // n ≤ 0})
  have hmeas_zip : Measurable (fun fg : (FreeGen 2 → ℕ+ → Sign) × (FreeGen 2 → {n : ℤ // n ≤ 0} → Sign) =>
      fun g => (fg.1 g, fg.2 g)) :=
    Measurable.of_eval fun g => ((measurable_pi_apply g).comp measurable_fst).prodMk
      ((measurable_pi_apply g).comp measurable_snd)
  have hpi := infinitePi_map_pi_fun (I := FreeGen 2)
    (fun _ => singleCenterLaw.prod (fairProd {n : ℤ // n ≤ 0}))
    (fun _ => rawSingleLaw) (fun _ => combZ) (fun _ => ⟨measurable_combZ, rfl⟩)
  unfold allParityLaw
  have hfact : combineAllParities =
      (fun (x : FreeGen 2 → (ℕ+ → Sign) × ({n : ℤ // n ≤ 0} → Sign)) g => combZ (x g)) ∘
      (fun (fg : (FreeGen 2 → ℕ+ → Sign) × (FreeGen 2 → {n : ℤ // n ≤ 0} → Sign)) g => (fg.1 g, fg.2 g)) ∘
      (Prod.map id (fun (f : FreeGen 2 × {n : ℤ // n ≤ 0} → Sign) g n => f (g, n))) := by
    funext ⟨ppos, pneg⟩ g n
    simp only [Function.comp_apply, Prod.map_apply, id_eq, combineAllParities, combZ]
  rw [hfact, ← Measure.map_map hpi.measurable (hmeas_zip.comp (measurable_id.prodMap hmeas_curry)),
    ← Measure.map_map hmeas_zip (measurable_id.prodMap hmeas_curry)]
  have hprod : Measure.map (Prod.map id (fun (f : FreeGen 2 × {n : ℤ // n ≤ 0} → Sign) g n => f (g, n)))
      ((parityLaw 2).prod (fairProd (FreeGen 2 × {n : ℤ // n ≤ 0}))) =
      (parityLaw 2).prod (Measure.infinitePi (fun _ : FreeGen 2 => fairProd {n : ℤ // n ≤ 0})) := by
    rw [← Measure.map_prod_map (μa := parityLaw 2) (μc := fairProd (FreeGen 2 × {n : ℤ // n ≤ 0}))
      measurable_id hmeas_curry, Measure.map_id, hcurry]
  rw [hprod, parityLaw, hzip, hpi.map_eq]

/-- Explicit bijection `{n : ℤ // n ≤ 0} ≃ (Fin 2 × ℕ+) × ℕ`. -/
def nonposIntEquiv : {n : ℤ // n ≤ 0} ≃ (Fin 2 × ℕ+) × ℕ :=
  let e1 : {n : ℤ // n ≤ 0} ≃ ℕ :=
    { toFun := fun n => (-n.1).toNat
      invFun := fun k => ⟨-(k : ℤ), by omega⟩
      left_inv := fun ⟨n, hn⟩ => by apply Subtype.ext; dsimp; omega
      right_inv := fun k => by dsimp; omega }
  let e2 : ℕ ≃ Fin 2 × ℕ+ :=
    { toFun := fun m => (⟨m % 2, by omega⟩, ⟨m / 2 + 1, by omega⟩)
      invFun := fun bj => 2 * ((bj.2 : ℕ) - 1) + bj.1.1
      left_inv := fun m => by dsimp; omega
      right_inv := fun ⟨⟨b, hb⟩, ⟨j, hj⟩⟩ => by
        apply Prod.ext
        · apply Fin.ext; dsimp; omega
        · apply PNat.eq; change (2 * (j - 1) + b) / 2 + 1 = j; omega }
  e1.trans (Nat.pairEquiv.symm.trans (e2.prodCongr (Equiv.refl ℕ)))

/-- Product law of trigger flags `(F b j)_{b : Fin 2, j : ℕ+}`. -/
noncomputable def flagLaw : Measure (Fin 2 → ℕ+ → Bool) :=
  Measure.infinitePi (fun _ : Fin 2 => Measure.infinitePi (fun j : ℕ+ => bernMeas (blockTrigProb j)))

instance instIsProbabilityBernBlock (j : ℕ+) : IsProbabilityMeasure (bernMeas (blockTrigProb j)) :=
  isProbabilityMeasure_bernMeas (blockTrigProb_pos j).le (blockTrigProb_lt_one j).le

instance instIsProbabilityFlagLaw : IsProbabilityMeasure flagLaw := by
  unfold flagLaw; infer_instance

/-- Eligibility of coordinate `(b, z)` under flags `F`: nonpositive or untriggered block. -/
def isEligible (F : Fin 2 → ℕ+ → Bool) (b : Fin 2) (z : ℤ) : Bool :=
  if h : 0 < z then !(F b (blockOf ⟨z.toNat, by omega⟩)) else true

/-- Good-period predicate for delays `(D0, D1)`: at every `n : ℤ`, at least one of edge 0 at `n + D0`
or edge 1 at `n + D1` is eligible. -/
def isGoodFlags (D0 D1 : ℤ) (F : Fin 2 → ℕ+ → Bool) : Prop :=
  ∀ n : ℤ, isEligible F ⟨0, by omega⟩ (n + D0) = true ∨ isEligible F ⟨1, by omega⟩ (n + D1) = true

lemma measurableSet_isGoodFlags (D0 D1 : ℤ) : MeasurableSet {F | isGoodFlags D0 D1 F} := by
  have heq : {F | isGoodFlags D0 D1 F} =
      ⋂ n : ℤ, ({F | isEligible F ⟨0, by omega⟩ (n + D0) = true} ∪
        {F | isEligible F ⟨1, by omega⟩ (n + D1) = true}) := by
    ext F; simp [isGoodFlags]
  rw [heq]
  refine MeasurableSet.iInter fun n => MeasurableSet.union ?_ ?_
  · have hm : Measurable (fun F : Fin 2 → ℕ+ → Bool => isEligible F ⟨0, by omega⟩ (n + D0)) := by
      unfold isEligible
      split_ifs with h
      · exact (measurable_of_countable Bool.not).comp
          ((measurable_pi_apply _).comp (measurable_pi_apply _))
      · exact measurable_const
    exact hm (MeasurableSet.singleton true)
  · have hm : Measurable (fun F : Fin 2 → ℕ+ → Bool => isEligible F ⟨1, by omega⟩ (n + D1)) := by
      unfold isEligible
      split_ifs with h
      · exact (measurable_of_countable Bool.not).comp
          ((measurable_pi_apply _).comp (measurable_pi_apply _))
      · exact measurable_const
    exact hm (MeasurableSet.singleton true)

lemma blockEnd_add_le (a b : ℕ) (hab : a ≤ b) : blockEnd a + (b - a) ≤ blockEnd b := by
  induction b with
  | zero => rcases Nat.eq_zero_of_le_zero hab with rfl; simp
  | succ b ih =>
    by_cases ha : a = b + 1
    · subst ha; simp
    · have hab' : a ≤ b := by omega
      have h1 := ih hab'
      have h2 : blockEnd b < blockEnd (b + 1) := blockEnd_strictMono (Nat.lt_succ_self b)
      omega

lemma flagLaw_eq_map_curry :
    Measure.map (fun (f : Fin 2 × ℕ+ → Bool) (b : Fin 2) (j : ℕ+) => f (b, j))
      (Measure.infinitePi (fun p : Fin 2 × ℕ+ => bernMeas (blockTrigProb p.2))) = flagLaw := by
  let μp : Measure (Fin 2 × ℕ+ → Bool) := Measure.infinitePi (fun p : Fin 2 × ℕ+ => bernMeas (blockTrigProb p.2))
  let curry : (Fin 2 × ℕ+ → Bool) → (Fin 2 → ℕ+ → Bool) := fun f b j => f (b, j)
  have hcurry_meas : Measurable curry :=
    Measurable.of_eval fun b => Measurable.of_eval fun j => measurable_pi_apply (b, j)
  have : IsProbabilityMeasure (Measure.map curry μp) := by
    constructor
    rw [Measure.map_apply hcurry_meas MeasurableSet.univ, Set.preimage_univ, measure_univ]
  refine Measure.eq_infinitePi_generateFrom
    (μ := fun _ : Fin 2 => Measure.infinitePi (fun j : ℕ+ => bernMeas (blockTrigProb j)))
    (C := fun _ : Fin 2 => {S | ∃ (K : Finset ℕ+) (t : ℕ+ → Set Bool),
      (∀ j ∈ K, MeasurableSet (t j)) ∧ S = Set.pi (K : Set ℕ+) t}) ?_ ?_ ?_
  · intro _
    apply le_antisymm
    · refine MeasurableSpace.generateFrom_le fun S hS => ?_
      rcases hS with ⟨K, t, ht, rfl⟩
      exact MeasurableSet.pi K.countable_toSet ht
    · refine iSup_le fun j => ?_
      rintro S ⟨t, ht, rfl⟩
      refine MeasurableSpace.measurableSet_generateFrom
        ⟨{j}, fun j' => if j' = j then t else Set.univ,
          fun j' hj' => by rw [Finset.mem_singleton.mp hj']; simpa using ht, ?_⟩
      ext g; simp
  · intro _
    rintro _ ⟨K₁, t₁, ht₁, rfl⟩ _ ⟨K₂, t₂, ht₂, rfl⟩ _
    refine ⟨K₁ ∪ K₂, fun j => (if j ∈ K₁ then t₁ j else Set.univ) ∩ (if j ∈ K₂ then t₂ j else Set.univ),
      fun j _ => MeasurableSet.inter (by split_ifs with h <;> [exact ht₁ j h; exact MeasurableSet.univ])
        (by split_ifs with h <;> [exact ht₂ j h; exact MeasurableSet.univ]), ?_⟩
    ext g
    simp only [Set.mem_inter_iff, Set.mem_pi, Finset.mem_coe, Finset.mem_union]
    constructor
    · rintro ⟨h1, h2⟩ j (hj | hj)
      · exact ⟨by simp [hj, h1 j hj], by split_ifs with h <;> [exact h2 j h; trivial]⟩
      · exact ⟨by split_ifs with h <;> [exact h1 j h; trivial], by simp [hj, h2 j hj]⟩
    · intro h
      exact ⟨fun j hj => by simpa [hj] using (h j (Or.inl hj)).1,
             fun j hj => by simpa [hj] using (h j (Or.inr hj)).2⟩
  · intro s t ht
    choose Kj tj htj hteq using fun b : s => ht b.1 b.2
    have hmeas_pi : MeasurableSet (Set.pi (s : Set (Fin 2)) t) := by
      refine MeasurableSet.pi s.countable_toSet fun b hb => ?_
      rw [hteq ⟨b, hb⟩]; exact MeasurableSet.pi (Kj ⟨b, hb⟩).countable_toSet (htj ⟨b, hb⟩)
    rw [Measure.map_apply hcurry_meas hmeas_pi]
    let M : Finset (Fin 2 × ℕ+) := s.attach.biUnion fun b => (Kj b).image fun j => (b.1, j)
    let u (p : Fin 2 × ℕ+) : Set Bool := if hp : p.1 ∈ s then tj ⟨p.1, hp⟩ p.2 else Set.univ
    have hpre : curry ⁻¹' Set.pi (s : Set (Fin 2)) t = Set.pi (M : Set (Fin 2 × ℕ+)) u := by
      ext f
      simp only [Set.mem_preimage, Set.mem_pi, Finset.mem_coe, M, Finset.mem_biUnion,
        Finset.mem_attach, true_and, Finset.mem_image, u, curry]
      constructor
      · rintro hf ⟨b, j⟩ ⟨⟨b', hb'⟩, j', hj', hpair⟩
        rcases Prod.mk.inj hpair with ⟨rfl, rfl⟩
        simp only [hb', ↓reduceDIte]
        have hfb := hf b' hb'
        rw [hteq ⟨b', hb'⟩] at hfb
        exact hfb j' hj'
      · intro hf b hb
        rw [hteq ⟨b, hb⟩]
        intro j hj
        have := hf (b, j) ⟨⟨b, hb⟩, j, hj, rfl⟩
        simpa [hb] using this
    rw [hpre, Measure.infinitePi_pi (μ := fun p : Fin 2 × ℕ+ => bernMeas (blockTrigProb p.2)) (fun p hp => by
      dsimp [u]; split_ifs with hps
      · rcases Finset.mem_biUnion.mp hp with ⟨⟨b', hb'⟩, _, hpimg⟩
        rcases Finset.mem_image.mp hpimg with ⟨j', hj', hpair⟩
        rcases p with ⟨pb, pj⟩; rcases Prod.mk.inj hpair with ⟨rfl, rfl⟩
        exact htj ⟨b', hb'⟩ j' hj'
      · exact MeasurableSet.univ)]
    have hdisj : ∀ b₁ ∈ s.attach, ∀ b₂ ∈ s.attach, b₁ ≠ b₂ →
        Disjoint ((Kj b₁).image fun j => (b₁.1, j)) ((Kj b₂).image fun j => (b₂.1, j)) := by
      intro b₁ _ b₂ _ hne
      rw [Finset.disjoint_left]; intro p hp1 hp2
      rcases Finset.mem_image.mp hp1 with ⟨j₁, _, rfl⟩
      rcases Finset.mem_image.mp hp2 with ⟨j₂, _, hpair⟩
      exact hne (Subtype.ext (congrArg Prod.fst hpair).symm)
    rw [Finset.prod_biUnion hdisj, ← Finset.prod_attach s]
    refine Finset.prod_congr rfl fun ⟨b, hb⟩ _ => ?_
    rw [hteq ⟨b, hb⟩,
      Measure.infinitePi_pi (μ := fun j : ℕ+ => bernMeas (blockTrigProb j)) (htj ⟨b, hb⟩),
      Finset.prod_image (fun _ _ _ _ heq => congrArg Prod.snd heq)]
    refine Finset.prod_congr rfl fun j _ => by simp [u, hb]

/-- Positive good-period probability: `flagLaw {F | isGoodFlags D0 D1 F} > 0`. -/
lemma flagLaw_isGoodFlags_pos (D0 D1 : ℤ) : 0 < flagLaw {F | isGoodFlags D0 D1 F} := by
  let μp : Measure (Fin 2 × ℕ+ → Bool) := Measure.infinitePi (fun p : Fin 2 × ℕ+ => bernMeas (blockTrigProb p.2))
  let curry : (Fin 2 × ℕ+ → Bool) → (Fin 2 → ℕ+ → Bool) := fun f b j => f (b, j)
  have hcurry_meas : Measurable curry :=
    Measurable.of_eval fun b => Measurable.of_eval fun j => measurable_pi_apply (b, j)
  rw [← flagLaw_eq_map_curry, Measure.map_apply hcurry_meas (measurableSet_isGoodFlags D0 D1)]
  let d : ℕ := (D0 - D1).natAbs
  have hshell_dist : ∀ (n : ℤ) (h0 : 0 < n + D0) (h1 : 0 < n + D1),
      |((blockOf ⟨(n + D0).toNat, by omega⟩ : ℕ) : ℤ) -
        ((blockOf ⟨(n + D1).toNat, by omega⟩ : ℕ) : ℤ)| ≤ (d : ℤ) := by
    intro n h0 h1
    set p0 : ℕ+ := ⟨(n + D0).toNat, by omega⟩
    set p1 : ℕ+ := ⟨(n + D1).toNat, by omega⟩
    set j0 : ℕ+ := blockOf p0
    set j1 : ℕ+ := blockOf p1
    have hdiff : |(p0 : ℤ) - (p1 : ℤ)| = (d : ℤ) := by
      have hsub_eq : (p0 : ℤ) - (p1 : ℤ) = D0 - D1 := by dsimp [p0, p1]; omega
      rw [hsub_eq]; exact Int.abs_eq_natAbs (D0 - D1)
    have h4a : (p1 : ℕ) ≤ (p0 : ℕ) + d := by
      have := abs_le.mp hdiff.le; omega
    have h4b : (p0 : ℕ) ≤ (p1 : ℕ) + d := by
      have := abs_le.mp hdiff.le; omega
    rw [abs_le]
    constructor
    · by_contra hlt; push Not at hlt
      have h1' := blockEnd_add_le (j0 : ℕ) ((j1 : ℕ) - 1) (by omega)
      have h2' : (p0 : ℕ) ≤ blockEnd (j0 : ℕ) := blockOf_le p0
      have h3' : blockEnd ((j1 : ℕ) - 1) < (p1 : ℕ) := blockEnd_pred_lt p1
      omega
    · by_contra hlt; push Not at hlt
      have h1' := blockEnd_add_le (j1 : ℕ) ((j0 : ℕ) - 1) (by omega)
      have h2' : (p1 : ℕ) ≤ blockEnd (j1 : ℕ) := blockOf_le p1
      have h3' : blockEnd ((j0 : ℕ) - 1) < (p0 : ℕ) := blockEnd_pred_lt p0
      omega
  let f : ℕ → ℝ := fun m => (2 * (d + 1) : ℝ) * (((m : ℝ) + 1) ^ 2)⁻¹
  have hsum_inv_sq : Summable f := by
    have h1 : Summable (fun m : ℕ => ((m : ℝ) ^ 2)⁻¹) :=
      Real.summable_nat_pow_inv.mpr (by norm_num)
    have h2 : Summable (fun m : ℕ => (((m + 1 : ℕ) : ℝ) ^ 2)⁻¹) :=
      (summable_nat_add_iff 1).mpr h1
    have h3 : Summable (fun m : ℕ => (((m : ℝ) + 1) ^ 2)⁻¹) := by
      convert h2 using 1; ext m; push_cast; rfl
    exact h3.mul_left _
  have htail_tend : Tendsto (fun J : ℕ => ∑' m : ℕ, f (m + J + 1)) atTop (𝓝 0) := by
    have h2 : Tendsto (fun N : ℕ => ∑' m : ℕ, f (m + N)) atTop (𝓝 0) := by
      have hsub := hsum_inv_sq.hasSum.tendsto_sum_nat
      have heq : ∀ N : ℕ, (∑' m : ℕ, f (m + N)) = (∑' m : ℕ, f m) - ∑ m ∈ Finset.range N, f m := by
        intro N
        have := hsum_inv_sq.sum_add_tsum_nat_add N
        linarith
      simp_rw [heq]
      have hlim : Tendsto (fun N : ℕ => (∑' m : ℕ, f m) - ∑ m ∈ Finset.range N, f m) atTop
          (𝓝 ((∑' m : ℕ, f m) - ∑' m : ℕ, f m)) := tendsto_const_nhds.sub hsub
      rwa [sub_self] at hlim
    have hcomp := h2.comp (tendsto_add_atTop_nat 1)
    convert hcomp using 1; ext J; simp only [Function.comp_apply, add_assoc]
  have hex_J : ∃ J : ℕ, (∑' m : ℕ, f (m + J + 1)) < (2 : ℝ)⁻¹ := by
    have hev := (tendsto_order.mp htail_tend).2 (2 : ℝ)⁻¹ (by norm_num)
    rcases Filter.eventually_atTop.mp hev with ⟨J, hJ⟩
    exact ⟨J, hJ J le_rfl⟩
  rcases hex_J with ⟨J, hJ_lt⟩
  let P : Fin 2 × ℕ+ → Prop := fun p => (p.2 : ℕ) ≤ J
  let E_low : Set (Fin 2 × ℕ+ → Bool) := {f | ∀ p : Fin 2 × ℕ+, P p → f p = false}
  let E_tail : Set (Fin 2 × ℕ+ → Bool) :=
    {f | ∃ (m : ℕ) (k : Fin (d + 1)),
      (f (⟨0, by omega⟩, ⟨m + J + 1, by omega⟩) = true ∧ f (⟨1, by omega⟩, ⟨m + J + 1 + k.1, by omega⟩) = true) ∨
      (f (⟨1, by omega⟩, ⟨m + J + 1, by omega⟩) = true ∧ f (⟨0, by omega⟩, ⟨m + J + 1 + k.1, by omega⟩) = true)}
  have hsub : E_low ∩ E_tailᶜ ⊆ curry ⁻¹' {F | isGoodFlags D0 D1 F} := by
    intro f ⟨hlow, hntail⟩ n
    change isEligible (curry f) ⟨0, by omega⟩ (n + D0) = true ∨
      isEligible (curry f) ⟨1, by omega⟩ (n + D1) = true
    unfold isEligible
    by_cases h0 : 0 < n + D0
    · by_cases h1 : 0 < n + D1
      · simp only [h0, h1, ↓reduceDIte, curry]
        set j0 : ℕ+ := blockOf ⟨(n + D0).toNat, by omega⟩
        set j1 : ℕ+ := blockOf ⟨(n + D1).toNat, by omega⟩
        by_cases hj0 : (j0 : ℕ) ≤ J
        · left; rw [hlow (⟨0, by omega⟩, j0) hj0]; rfl
        · by_cases hj1 : (j1 : ℕ) ≤ J
          · right; rw [hlow (⟨1, by omega⟩, j1) hj1]; rfl
          · have hdist : |((j0 : ℕ) : ℤ) - ((j1 : ℕ) : ℤ)| ≤ (d : ℤ) := hshell_dist n h0 h1
            have hnotboth : ¬(f (⟨0, by omega⟩, j0) = true ∧ f (⟨1, by omega⟩, j1) = true) := by
              rintro ⟨ht0, ht1⟩
              apply hntail
              by_cases hle : (j0 : ℕ) ≤ (j1 : ℕ)
              · refine ⟨(j0 : ℕ) - J - 1, ⟨(j1 : ℕ) - (j0 : ℕ), by have := abs_le.mp hdist; omega⟩, Or.inl ?_⟩
                have hj0_eq : (⟨(j0 : ℕ) - J - 1 + J + 1, by omega⟩ : ℕ+) = j0 := by apply PNat.eq; dsimp; omega
                have hj1_eq : (⟨(j0 : ℕ) - J - 1 + J + 1 + ((j1 : ℕ) - (j0 : ℕ)), by omega⟩ : ℕ+) = j1 := by
                  apply PNat.eq; dsimp; omega
                rw [hj0_eq, hj1_eq]; exact ⟨ht0, ht1⟩
              · refine ⟨(j1 : ℕ) - J - 1, ⟨(j0 : ℕ) - (j1 : ℕ), by have := abs_le.mp hdist; omega⟩, Or.inr ?_⟩
                have hj1_eq : (⟨(j1 : ℕ) - J - 1 + J + 1, by omega⟩ : ℕ+) = j1 := by apply PNat.eq; dsimp; omega
                have hj0_eq : (⟨(j1 : ℕ) - J - 1 + J + 1 + ((j0 : ℕ) - (j1 : ℕ)), by omega⟩ : ℕ+) = j0 := by
                  apply PNat.eq; dsimp; omega
                rw [hj1_eq, hj0_eq]; exact ⟨ht1, ht0⟩
            cases hf0 : f (⟨0, by omega⟩, j0)
            · left; rfl
            · cases hf1 : f (⟨1, by omega⟩, j1)
              · right; rfl
              · exact absurd ⟨hf0, hf1⟩ hnotboth
      · right; simp [h1]
    · left; simp [h0]
  -- Split `μp` along `P` to factor `μp (E_low ∩ E_tailᶜ) = μp E_low * μp E_tailᶜ`!
  have ⟨hsplit, _⟩ := infinitePi_split_subtype (fun p : Fin 2 × ℕ+ => bernMeas (blockTrigProb p.2)) P
  let A_low : Set ({p : Fin 2 × ℕ+ // P p} → Bool) := {u | ∀ p, u p = false}
  let A_tail : Set ({p : Fin 2 × ℕ+ // ¬ P p} → Bool) :=
    {u | ∃ (m : ℕ) (k : Fin (d + 1)),
      (u ⟨(⟨0, by omega⟩, ⟨m + J + 1, by omega⟩), by dsimp [P]; omega⟩ = true ∧
       u ⟨(⟨1, by omega⟩, ⟨m + J + 1 + k.1, by omega⟩), by dsimp [P]; omega⟩ = true) ∨
      (u ⟨(⟨1, by omega⟩, ⟨m + J + 1, by omega⟩), by dsimp [P]; omega⟩ = true ∧
       u ⟨(⟨0, by omega⟩, ⟨m + J + 1 + k.1, by omega⟩), by dsimp [P]; omega⟩ = true)}
  have hmeas_Alow : MeasurableSet A_low := by
    have : A_low = ⋂ p : {p : Fin 2 × ℕ+ // P p}, (fun u : {p : Fin 2 × ℕ+ // P p} → Bool => u p) ⁻¹' {false} := by
      ext u; simp [A_low]
    rw [this]; exact MeasurableSet.iInter fun p => (measurable_pi_apply p) (MeasurableSet.singleton false)
  have hmeas_Atail : MeasurableSet A_tail := by
    have : A_tail = ⋃ (m : ℕ) (k : Fin (d + 1)),
        (((fun u : {p : Fin 2 × ℕ+ // ¬ P p} → Bool => u ⟨(⟨0, by omega⟩, ⟨m + J + 1, by omega⟩), by dsimp [P]; omega⟩) ⁻¹' {true}) ∩
         ((fun u : {p : Fin 2 × ℕ+ // ¬ P p} → Bool => u ⟨(⟨1, by omega⟩, ⟨m + J + 1 + k.1, by omega⟩), by dsimp [P]; omega⟩) ⁻¹' {true})) ∪
        (((fun u : {p : Fin 2 × ℕ+ // ¬ P p} → Bool => u ⟨(⟨1, by omega⟩, ⟨m + J + 1, by omega⟩), by dsimp [P]; omega⟩) ⁻¹' {true}) ∩
         ((fun u : {p : Fin 2 × ℕ+ // ¬ P p} → Bool => u ⟨(⟨0, by omega⟩, ⟨m + J + 1 + k.1, by omega⟩), by dsimp [P]; omega⟩) ⁻¹' {true})) := by
      ext u; simp [A_tail]
    rw [this]
    refine MeasurableSet.iUnion fun m => MeasurableSet.iUnion fun k =>
      MeasurableSet.union (MeasurableSet.inter ((measurable_pi_apply _) (MeasurableSet.singleton true))
        ((measurable_pi_apply _) (MeasurableSet.singleton true)))
        (MeasurableSet.inter ((measurable_pi_apply _) (MeasurableSet.singleton true))
          ((measurable_pi_apply _) (MeasurableSet.singleton true)))
  have hpre_inter : (fun (u : Fin 2 × ℕ+ → Bool) => (fun i : {x // P x} => u i.1, fun i : {x // ¬ P x} => u i.1)) ⁻¹'
      (A_low ×ˢ A_tailᶜ) = E_low ∩ E_tailᶜ := by
    ext f; simp [E_low, E_tail, A_low, A_tail]
  have hfact : μp (E_low ∩ E_tailᶜ) =
      (Measure.infinitePi (fun p : {x : Fin 2 × ℕ+ // P x} => bernMeas (blockTrigProb p.1.2))) A_low *
      (Measure.infinitePi (fun p : {x : Fin 2 × ℕ+ // ¬ P x} => bernMeas (blockTrigProb p.1.2))) A_tailᶜ := by
    rw [← hpre_inter, hsplit.measure_preimage (hmeas_Alow.prod hmeas_Atail.compl).nullMeasurableSet,
      Measure.prod_prod]
  -- 1. `A_low` has strictly positive probability (finite product over `{p // p.2 ≤ J}`).
  have hpos_low : 0 < (Measure.infinitePi (fun p : {x : Fin 2 × ℕ+ // P x} => bernMeas (blockTrigProb p.1.2))) A_low := by
    let hFin : Fintype {x : Fin 2 × ℕ+ // P x} :=
      Fintype.ofInjective (fun x : {x : Fin 2 × ℕ+ // P x} => (x.1.1, (⟨(x.1.2 : ℕ), Nat.lt_succ_of_le x.2⟩ : Fin (J + 1))))
        (fun a b h => by
          apply Subtype.ext; apply Prod.ext
          · exact congrArg (fun p : Fin 2 × Fin (J + 1) => p.1) h
          · apply PNat.eq; exact congrArg (fun p : Fin 2 × Fin (J + 1) => p.2.1) h)
    have hpi : A_low = Set.pi ((Finset.univ : Finset {x : Fin 2 × ℕ+ // P x}) : Set _) (fun _ => ({false} : Set Bool)) := by
      ext u; simp [A_low]
    rw [hpi, Measure.infinitePi_pi (μ := fun p : {x : Fin 2 × ℕ+ // P x} => bernMeas (blockTrigProb p.1.2))
      (fun _ _ => MeasurableSet.singleton false)]
    rw [pos_iff_ne_zero, Finset.prod_ne_zero_iff]
    intro p _
    have hbf : bernMeas (blockTrigProb p.1.2) {false} = ENNReal.ofReal (1 - blockTrigProb p.1.2) := by
      simp [bernMeas, Measure.dirac_apply' _ (MeasurableSet.singleton _)]
    rw [hbf]
    exact (ENNReal.ofReal_pos.mpr (sub_pos.mpr (blockTrigProb_lt_one p.1.2))).ne'
  -- 2. `A_tail` has probability `< 1 / 2`, so `A_tailᶜ` has probability `> 0`!
  have hlt_tail : (Measure.infinitePi (fun p : {x : Fin 2 × ℕ+ // ¬ P x} => bernMeas (blockTrigProb p.1.2))) A_tail <
      ENNReal.ofReal (2 : ℝ)⁻¹ := by
    let μt := Measure.infinitePi (fun p : {x : Fin 2 × ℕ+ // ¬ P x} => bernMeas (blockTrigProb p.1.2))
    have hpair : ∀ (p0 p1 : {x : Fin 2 × ℕ+ // ¬ P x}), p0 ≠ p1 →
        μt ({u | u p0 = true} ∩ {u | u p1 = true}) =
          ENNReal.ofReal (blockTrigProb p0.1.2) * ENNReal.ofReal (blockTrigProb p1.1.2) := by
      intro p0 p1 hne
      have hpi : ({u : {x : Fin 2 × ℕ+ // ¬ P x} → Bool | u p0 = true} ∩ {u | u p1 = true}) =
          Set.pi (({p0, p1} : Finset _) : Set _) (fun _ => ({true} : Set Bool)) := by
        ext u; simp
      rw [hpi, Measure.infinitePi_pi (μ := fun p : {x : Fin 2 × ℕ+ // ¬ P x} => bernMeas (blockTrigProb p.1.2))
        (fun _ _ => MeasurableSet.singleton true), Finset.prod_pair hne]
      simp [bernMeas, Measure.dirac_apply' _ (MeasurableSet.singleton _)]
    have hbound : μt A_tail ≤
        ∑' m : ℕ, ENNReal.ofReal ((2 * (d + 1) : ℝ) * ((((m + J + 1 : ℕ) : ℝ) + 1) ^ 2)⁻¹) := by
      have hcov : A_tail = ⋃ m : ℕ, ⋃ k : Fin (d + 1),
          (({u | u ⟨(⟨0, by omega⟩, ⟨m + J + 1, by omega⟩), by dsimp [P]; omega⟩ = true} ∩
            {u | u ⟨(⟨1, by omega⟩, ⟨m + J + 1 + k.1, by omega⟩), by dsimp [P]; omega⟩ = true}) ∪
           ({u | u ⟨(⟨1, by omega⟩, ⟨m + J + 1, by omega⟩), by dsimp [P]; omega⟩ = true} ∩
            {u | u ⟨(⟨0, by omega⟩, ⟨m + J + 1 + k.1, by omega⟩), by dsimp [P]; omega⟩ = true})) := by
        ext u; simp [A_tail]
      rw [hcov]
      refine le_trans (measure_iUnion_le _) (Summable.tsum_le_tsum (fun m => ?_) ENNReal.summable ENNReal.summable)
      refine le_trans (measure_iUnion_fintype_le _ _) ?_
      have hterm : ∀ k : Fin (d + 1),
          μt (({u | u ⟨(⟨0, by omega⟩, ⟨m + J + 1, by omega⟩), by dsimp [P]; omega⟩ = true} ∩
               {u | u ⟨(⟨1, by omega⟩, ⟨m + J + 1 + k.1, by omega⟩), by dsimp [P]; omega⟩ = true}) ∪
              ({u | u ⟨(⟨1, by omega⟩, ⟨m + J + 1, by omega⟩), by dsimp [P]; omega⟩ = true} ∩
               {u | u ⟨(⟨0, by omega⟩, ⟨m + J + 1 + k.1, by omega⟩), by dsimp [P]; omega⟩ = true})) ≤
            ENNReal.ofReal (2 * ((((m + J + 1 : ℕ) : ℝ) + 1) ^ 2)⁻¹) := by
        intro k
        let jp1 : ℕ+ := ⟨m + J + 1, by omega⟩
        let jp2 : ℕ+ := ⟨m + J + 1 + k.1, by omega⟩
        have hne1 : (⟨(⟨0, by omega⟩, jp1), by dsimp [P, jp1]; omega⟩ : {x : Fin 2 × ℕ+ // ¬ P x}) ≠
            ⟨(⟨1, by omega⟩, jp2), by dsimp [P, jp2]; omega⟩ := by
          intro h; have := congrArg (fun x => x.1.1.1) h; simp at this
        have hne2 : (⟨(⟨1, by omega⟩, jp1), by dsimp [P, jp1]; omega⟩ : {x : Fin 2 × ℕ+ // ¬ P x}) ≠
            ⟨(⟨0, by omega⟩, jp2), by dsimp [P, jp2]; omega⟩ := by
          intro h; have := congrArg (fun x => x.1.1.1) h; simp at this
        refine le_trans (measure_union_le _ _) ?_
        rw [hpair _ _ hne1, hpair _ _ hne2]
        have hle_p : blockTrigProb jp2 ≤ blockTrigProb jp1 := by
          unfold blockTrigProb
          rw [inv_le_inv₀ (by positivity) (by positivity)]
          have hle_n : (jp1 : ℕ) ≤ (jp2 : ℕ) := by dsimp [jp1, jp2]; omega
          have hle_r : (jp1 : ℝ) ≤ (jp2 : ℝ) := by exact_mod_cast hle_n
          linarith
        have hprod_le : ENNReal.ofReal (blockTrigProb jp1) * ENNReal.ofReal (blockTrigProb jp2) ≤
            ENNReal.ofReal ((((m + J + 1 : ℕ) : ℝ) + 1) ^ 2)⁻¹ := by
          rw [← ENNReal.ofReal_mul (blockTrigProb_pos jp1).le]
          refine ENNReal.ofReal_le_ofReal ?_
          calc blockTrigProb jp1 * blockTrigProb jp2
              ≤ blockTrigProb jp1 * blockTrigProb jp1 :=
                mul_le_mul_of_nonneg_left hle_p (blockTrigProb_pos jp1).le
            _ = ((((m + J + 1 : ℕ) : ℝ) + 1) ^ 2)⁻¹ := by
                unfold blockTrigProb; rw [sq, mul_inv]; rfl
        have h2 : ENNReal.ofReal (2 * ((((m + J + 1 : ℕ) : ℝ) + 1) ^ 2)⁻¹) =
            ENNReal.ofReal ((((m + J + 1 : ℕ) : ℝ) + 1) ^ 2)⁻¹ +
            ENNReal.ofReal ((((m + J + 1 : ℕ) : ℝ) + 1) ^ 2)⁻¹ := by
          rw [two_mul, ENNReal.ofReal_add (by positivity) (by positivity)]
        rw [h2]
        exact add_le_add hprod_le hprod_le
      calc ∑ k : Fin (d + 1), _
          ≤ ∑ _k : Fin (d + 1), ENNReal.ofReal (2 * ((((m + J + 1 : ℕ) : ℝ) + 1) ^ 2)⁻¹) :=
            Finset.sum_le_sum fun k _ => hterm k
        _ = ((d + 1 : ℕ) : ℝ≥0∞) * ENNReal.ofReal (2 * ((((m + J + 1 : ℕ) : ℝ) + 1) ^ 2)⁻¹) := by
            simp
        _ = ENNReal.ofReal ((2 * (d + 1) : ℝ) * ((((m + J + 1 : ℕ) : ℝ) + 1) ^ 2)⁻¹) := by
            rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
            congr 1; push_cast; ring
    have hsum_shift : Summable (fun m : ℕ => f (m + J + 1)) := by
      have h1 := (summable_nat_add_iff (J + 1)).mpr hsum_inv_sq
      simpa [add_assoc] using h1
    calc μt A_tail
        ≤ ∑' m : ℕ, ENNReal.ofReal (f (m + J + 1)) := hbound
      _ = ENNReal.ofReal (∑' m : ℕ, f (m + J + 1)) :=
          (ENNReal.ofReal_tsum_of_nonneg (fun _ => by dsimp [f]; positivity) hsum_shift).symm
      _ < ENNReal.ofReal (2 : ℝ)⁻¹ := ENNReal.ofReal_lt_ofReal_iff (by norm_num) |>.mpr hJ_lt
  have hpos_tailc : 0 < (Measure.infinitePi (fun p : {x : Fin 2 × ℕ+ // ¬ P x} => bernMeas (blockTrigProb p.1.2))) A_tailᶜ := by
    rw [prob_compl_eq_one_sub hmeas_Atail]
    have hlt1 : (Measure.infinitePi (fun p : {x : Fin 2 × ℕ+ // ¬ P x} => bernMeas (blockTrigProb p.1.2))) A_tail < 1 :=
      lt_trans hlt_tail (by rw [show (1 : ℝ≥0∞) = ENNReal.ofReal 1 by simp]; exact ENNReal.ofReal_lt_ofReal_iff (by norm_num) |>.mpr (by norm_num))
    exact tsub_pos_of_lt hlt1
  calc (0 : ℝ≥0∞) < _ * _ := ENNReal.mul_pos hpos_low.ne' hpos_tailc.ne'
    _ = μp (E_low ∩ E_tailᶜ) := hfact.symm
    _ ≤ μp (curry ⁻¹' {F | isGoodFlags D0 D1 F}) := measure_mono hsub

/-- Almost every two-sided i.i.d. sequence hits a positive-probability measurable set arbitrarily far in the past. -/
lemma ae_exists_good_past {B : Type*} [MeasurableSpace B]
    (β : Measure B) [IsProbabilityMeasure β] {G : Set B} (hG : MeasurableSet G) (hpos : 0 < β G) :
    ∀ᵐ ω ∂(Measure.infinitePi fun _ : ℤ => β), ∀ t : ℤ, ∃ k : ℕ, ω (t - 1 - (k : ℤ)) ∈ G := by
  rw [ae_all_iff]
  intro t
  have hnull : (Measure.infinitePi fun _ : ℤ => β) {ω | ∀ k : ℕ, ω (t - 1 - (k : ℤ)) ∉ G} = 0 := by
    apply le_antisymm _ bot_le
    have hle : ∀ N : ℕ, (Measure.infinitePi fun _ : ℤ => β) {ω | ∀ k : ℕ, ω (t - 1 - (k : ℤ)) ∉ G} ≤
        (β Gᶜ) ^ N := by
      intro N
      let S : Finset ℤ := (Finset.range N).image (fun k : ℕ => t - 1 - (k : ℤ))
      have hinj : Function.Injective (fun k : ℕ => t - 1 - (k : ℤ)) := fun a b h => by
        dsimp only at h; omega
      have hsub : {ω : ℤ → B | ∀ k : ℕ, ω (t - 1 - (k : ℤ)) ∉ G} ⊆ Set.pi (S : Set ℤ) (fun _ => Gᶜ) := by
        intro ω hω z hz
        rcases Finset.mem_image.mp hz with ⟨k, _, rfl⟩
        exact hω k
      calc (Measure.infinitePi fun _ : ℤ => β) {ω | ∀ k : ℕ, ω (t - 1 - (k : ℤ)) ∉ G}
          ≤ (Measure.infinitePi fun _ : ℤ => β) (Set.pi (S : Set ℤ) (fun _ => Gᶜ)) := measure_mono hsub
        _ = ∏ _ ∈ S, β Gᶜ := Measure.infinitePi_pi (μ := fun _ : ℤ => β) (fun _ _ => hG.compl)
        _ = (β Gᶜ) ^ N := by
            rw [Finset.prod_const, Finset.card_image_of_injective _ hinj, Finset.card_range]
    have hlt1 : β Gᶜ < 1 := by
      rw [prob_compl_eq_one_sub hG]
      exact ENNReal.sub_lt_self ENNReal.one_ne_top one_ne_zero hpos.ne'
    exact ge_of_tendsto' (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one hlt1) hle
  rw [ae_iff]
  convert hnull using 2
  ext ω; simp

/-! ### Part C (Main): Alternating-Ends Word Data, Axis Propagation, and Orbit Decomposition -/

/-- Data of a cyclically reduced alternating-ends word `w = ∏_{r=0}^{m-1} s_{col r}^{exp r}` in `F_2`. -/
structure AltWordData where
  m : ℕ
  hm2 : 2 ≤ m
  col : Fin m → Fin 2
  exp : Fin m → ℤ
  hexp : ∀ r : Fin m, exp r ≠ 0
  hcol_cyc : ∀ r : Fin m, col r ≠ col ⟨(r.1 + 1) % m, Nat.mod_lt _ (by omega)⟩
  w : FreeGen 2
  hw_eq : w = (List.finRange m).foldl (fun acc r => acc * (gen (col r)) ^ (exp r)) 1

lemma exists_altWordData {w : FreeGen 2} (hw_ne : w.toWord ≠ [])
    (hw_alt : ∀ a ∈ w.toWord.head?, ∀ b ∈ w.toWord.getLast?, a.1 ≠ b.1) :
    ∃ D : AltWordData, D.w = w := by
  have hdecomp : ∀ (n : ℕ) (L : List (Fin 2 × Bool)),
      L.length = n → FreeGroup.IsReduced L → L ≠ [] →
      ∃ (m : ℕ) (hm : 1 ≤ m) (col : Fin m → Fin 2) (exp : Fin m → ℤ),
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
        have hrun_ne : run ≠ [] := by dsimp [run]; simp
        have hrun_col : ∀ p ∈ run, p.1 = a₀.1 := fun p hp =>
          beq_iff_eq.mp (mem_takeWhile_prop (p := fun q : Fin 2 × Bool => q.1 == a₀.1) hp)
        have hrun_red : FreeGroup.IsReduced run := by
          rw [← hsplit] at hred; exact List.IsChain.left_of_append hred
        have hrun_pow : ∃ e : ℤ, e ≠ 0 ∧ FreeGroup.mk run = (gen a₀.1) ^ e := by
          have hsame_b : ∀ p ∈ run, p.2 = a₀.2 := by
            have hrun_head : run.head? = some a₀ := by dsimp [run]; simp
            have haux : ∀ (M : List (Fin 2 × Bool)) (x : Fin 2 × Bool),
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
                · exact (ihM y (List.IsChain.tail hredM)
                    (fun r hr => by rw [← hxy1]; exact hcolM r (List.mem_cons_of_mem _ hr)) q hq').trans hxy2.symm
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
            have hf := List.head?_dropWhile_not (p := fun q : Fin 2 × Bool => q.1 == a₀.1) (l := a₀ :: as)
            dsimp [rest] at hrest; rw [hrest] at hf; simpa using hf
          rcases ih (b₀ :: bs).length hrest_len (b₀ :: bs) rfl hrest_red (by simp) with
            ⟨m', hm'1, col', exp', hexp', hcol', hhead', hlast', hmk'⟩
          let col : Fin (m' + 1) → Fin 2 := Fin.cons a₀.1 col'
          let exp : Fin (m' + 1) → ℤ := Fin.cons e₀ exp'
          refine ⟨m' + 1, by omega, col, exp, ?_, ?_, ?_, ?_, ?_⟩
          · intro r; refine Fin.cases he0_ne hexp' r
          · intro r hr
            cases r with
            | zero =>
              change a₀.1 ≠ col' ⟨0, by omega⟩
              rw [hhead' b₀ rfl]; exact hb0_ne.symm
            | succ r' => exact hcol' r' (by omega)
          · intro a ha; simp at ha; rw [← ha]; rfl
          · intro b hb
            have hbl : b ∈ (b₀ :: bs).getLast? := by
              rw [← hsplit, hrest, List.getLast?_append_of_ne_nil _ (by simp)] at hb; exact hb
            have h1 := hlast' b hbl
            have : (⟨m', by omega⟩ : Fin (m' + 1)) = Fin.succ ⟨m' - 1, by omega⟩ := by
              apply Fin.ext; dsimp; omega
            change col ⟨m', by omega⟩ = b.1; rw [this]; exact h1
          · have hmk_split : FreeGroup.mk (a₀ :: as) = FreeGroup.mk run * FreeGroup.mk (b₀ :: bs) := by
              rw [← hsplit, hrest]; rfl
            rw [hmk_split, he0_mk, hmk', List.finRange_succ, List.foldl_cons, one_mul]
            change (gen a₀.1) ^ e₀ * (List.finRange m').foldl (fun acc r => acc * (gen (col' r)) ^ (exp' r)) 1 =
              (List.map Fin.succ (List.finRange m')).foldl (fun acc r => acc * (gen (col r)) ^ (exp r)) ((gen a₀.1) ^ e₀)
            rw [List.foldl_map]
            have hfold_mul : ∀ (L' : List (Fin m')) (init : FreeGen 2),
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
        rw [hhead a h1, hlast b h2]; exact hw_alt a h1 b h2
  have hm2 : 2 ≤ m := by
    by_contra hlt; have hm_eq : m = 1 := by omega
    subst hm_eq; exact hfirst_ne_last rfl
  refine ⟨⟨m, hm2, col, exp, hexp, fun r => ?_, w, by rw [← FreeGroup.mk_toWord (x := w)]; exact hmk⟩, rfl⟩
  by_cases hr : r.1 + 1 < m
  · have hfin : (⟨(r.1 + 1) % m, Nat.mod_lt _ (by omega)⟩ : Fin m) = ⟨r.1 + 1, hr⟩ :=
      Fin.ext (Nat.mod_eq_of_lt hr)
    rw [hfin]; exact hcol r.1 hr
  · have hrend : r.1 = m - 1 := by have := r.isLt; omega
    have hfin : (⟨(r.1 + 1) % m, Nat.mod_lt _ (by omega)⟩ : Fin m) = ⟨0, by omega⟩ := by
      apply Fin.ext; dsimp; rw [hrend, Nat.sub_add_cancel (by omega), Nat.mod_self]
    have hrfin : r = ⟨m - 1, by omega⟩ := Fin.ext hrend
    rw [hfin, show col r = col ⟨m - 1, by omega⟩ from congrArg col hrfin]
    exact hfirst_ne_last.symm

namespace AltWordData

variable (D : AltWordData)

def pref (r : ℕ) : FreeGen 2 :=
  ((List.finRange D.m).take r).foldl (fun acc j => acc * (gen (D.col j)) ^ (D.exp j)) 1

def axCenter (t : ℤ) (r : Fin D.m) : FreeGen 2 :=
  D.w ^ t * D.pref r.1

def delay (r : ℕ) : ℤ :=
  ∑ j : Fin D.m, if r ≤ j.1 then D.exp j else 0

def iLast : Fin 2 := D.col ⟨D.m - 1, by have := D.hm2; omega⟩

def YAt (t : ℤ) (x : SignSpace 2) (n : ℤ) : Sign :=
  x (D.iLast, D.w ^ t * (gen D.iLast) ^ n)

lemma pref_zero : D.pref 0 = 1 := rfl

lemma pref_succ (r : Fin D.m) : D.pref (r.1 + 1) = D.pref r.1 * (gen (D.col r)) ^ (D.exp r) := by
  unfold pref
  have hlt : r.1 < (List.finRange D.m).length := by simp [r.isLt]
  rw [List.take_succ_eq_append_getElem hlt, List.foldl_append, List.foldl_cons, List.foldl_nil]
  simp

lemma pref_m : D.pref D.m = D.w := by
  unfold pref
  rw [List.take_of_length_le (by simp), ← D.hw_eq]

lemma axCenter_step (t : ℤ) (r : Fin D.m) :
    D.axCenter t r * (gen (D.col r)) ^ (D.exp r) =
      if hr : r.1 + 1 < D.m then D.axCenter t ⟨r.1 + 1, hr⟩ else D.axCenter (t + 1) ⟨0, by have := D.hm2; omega⟩ := by
  unfold axCenter
  rw [mul_assoc, ← D.pref_succ r]
  split_ifs with hr
  · rfl
  · have hrm : r.1 + 1 = D.m := by have := r.isLt; omega
    rw [hrm, D.pref_m, D.pref_zero, mul_one, zpow_add, zpow_one]

/-- Axis propagation across one period: `Y_{t+1}(n) = Y_t(n + D_0) + ∑_{r < m} P_{c_{tm+r}, n + D_r}`. -/
lemma axis_propagation (x : SignSpace 2) (t n : ℤ) :
    D.YAt (t + 1) x n =
      D.YAt t x (n + D.delay 0) + ∑ r : Fin D.m, parity (D.axCenter t r) (n + D.delay r.1) x := by
  have hm2 := D.hm2
  have h_other_eq : ∀ a b : Fin 2, a ≠ b → otherColor a = b := by decide
  have hind : ∀ (r : ℕ) (hr : r ≤ D.m) (z : ℤ),
      let c_prev : Fin 2 := if h0 : r = 0 then D.iLast else D.col ⟨r - 1, by omega⟩
      x (c_prev, (D.w ^ t * D.pref r) * (gen c_prev) ^ z) =
        D.YAt t x (z + ∑ j : Fin D.m, if j.1 < r then D.exp j else 0) +
        ∑ j : Fin D.m, if j.1 < r then
          parity (D.axCenter t j) (z + ∑ l : Fin D.m, if j.1 ≤ l.1 ∧ l.1 < r then D.exp l else 0) x
        else 0 := by
    intro r
    induction r with
    | zero =>
      intro _ z
      simp only [D.pref_zero, mul_one, ↓reduceDIte, Nat.not_lt_zero, ↓reduceIte, Finset.sum_const_zero, add_zero]
      rfl
    | succ r ih =>
      intro hr z
      let rFin : Fin D.m := ⟨r, by omega⟩
      let c_prev : Fin 2 := if h0 : r = 0 then D.iLast else D.col ⟨r - 1, by omega⟩
      have hne_col : D.col rFin ≠ c_prev := by
        dsimp [c_prev, rFin]
        split_ifs with h0
        · subst h0
          have h1 := D.hcol_cyc ⟨D.m - 1, by omega⟩
          have hmod : (D.m - 1 + 1) % D.m = 0 := by rw [Nat.sub_add_cancel (by omega), Nat.mod_self]
          have hfin : (⟨(D.m - 1 + 1) % D.m, Nat.mod_lt _ (by omega)⟩ : Fin D.m) = ⟨0, by omega⟩ := Fin.ext hmod
          rw [hfin] at h1
          exact h1.symm
        · have h1 := D.hcol_cyc ⟨r - 1, by omega⟩
          have hmod : (r - 1 + 1) % D.m = r := by rw [Nat.sub_add_cancel (by omega), Nat.mod_eq_of_lt (by omega)]
          have hfin : (⟨(r - 1 + 1) % D.m, Nat.mod_lt _ (by omega)⟩ : Fin D.m) = ⟨r, by omega⟩ := Fin.ext hmod
          rw [hfin] at h1
          exact h1.symm
      have hother : otherColor (D.col rFin) = c_prev := h_other_eq _ _ hne_col
      -- Simplify LHS using `pref_succ` and `parity` at `axCenter t rFin`:
      have hlhs : x (D.col rFin, (D.w ^ t * D.pref (r + 1)) * (gen (D.col rFin)) ^ z) =
          x (c_prev, (D.w ^ t * D.pref r) * (gen c_prev) ^ (z + D.exp rFin)) +
          parity (D.axCenter t rFin) (z + D.exp rFin) x := by
        have hpos_eq : (D.w ^ t * D.pref (r + 1)) * (gen (D.col rFin)) ^ z =
            D.axCenter t rFin * (gen (D.col rFin)) ^ (z + D.exp rFin) := by
          unfold axCenter
          rw [D.pref_succ rFin, mul_assoc, mul_assoc, ← zpow_add, add_comm (D.exp rFin) z, ← mul_assoc]
        rw [hpos_eq]
        unfold parity
        rw [fin2_sum_eq (D.col rFin), hother]
        change x (D.col rFin, D.axCenter t rFin * gen (D.col rFin) ^ (z + D.exp rFin)) =
          x (c_prev, D.axCenter t rFin * gen c_prev ^ (z + D.exp rFin)) +
          (x (D.col rFin, D.axCenter t rFin * gen (D.col rFin) ^ (z + D.exp rFin)) +
           x (c_prev, D.axCenter t rFin * gen c_prev ^ (z + D.exp rFin)))
        rw [add_comm (x (D.col rFin, _)) (x (c_prev, _)), ← add_assoc, sign_add_self, zero_add]
      change x (D.col rFin, (D.w ^ t * D.pref (r + 1)) * (gen (D.col rFin)) ^ z) = _
      rw [hlhs, ih (by omega) (z + D.exp rFin)]
      have hsum1 : z + D.exp rFin + (∑ j : Fin D.m, if j.1 < r then D.exp j else 0) =
          z + ∑ j : Fin D.m, if j.1 < r + 1 then D.exp j else 0 := by
        have hsplit_sum : (∑ j : Fin D.m, if j.1 < r + 1 then D.exp j else 0) =
            D.exp rFin + ∑ j : Fin D.m, if j.1 < r then D.exp j else 0 := by
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ rFin)]
          have hr_lt : rFin.1 < r + 1 := Nat.lt_succ_self r
          simp only [hr_lt, ↓reduceIte]
          congr 1
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ rFin)]
          have hr_not : ¬(rFin.1 < r) := lt_irrefl r
          simp only [hr_not, ↓reduceIte, zero_add]
          refine Finset.sum_congr rfl fun j hj => ?_
          have hj_ne : j.1 ≠ r := fun h => (Finset.mem_erase.mp hj).1 (Fin.ext h)
          have hiff : j.1 < r + 1 ↔ j.1 < r := by omega
          simp [hiff]
        linarith
      rw [hsum1, add_assoc]
      congr 1
      have hsplit_p : (∑ j : Fin D.m, if j.1 < r + 1 then
            parity (D.axCenter t j) (z + ∑ l : Fin D.m, if j.1 ≤ l.1 ∧ l.1 < r + 1 then D.exp l else 0) x
          else 0) =
          parity (D.axCenter t rFin) (z + D.exp rFin) x +
          ∑ j : Fin D.m, if j.1 < r then
            parity (D.axCenter t j) (z + D.exp rFin + ∑ l : Fin D.m, if j.1 ≤ l.1 ∧ l.1 < r then D.exp l else 0) x
          else 0 := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ rFin)]
        have hr_lt : rFin.1 < r + 1 := Nat.lt_succ_self r
        simp only [hr_lt, ↓reduceIte]
        have hr_inner : (∑ l : Fin D.m, if rFin.1 ≤ l.1 ∧ l.1 < r + 1 then D.exp l else 0) = D.exp rFin := by
          rw [Finset.sum_eq_single rFin]
          · have hcond : rFin.1 ≤ rFin.1 ∧ rFin.1 < r + 1 := ⟨le_rfl, Nat.lt_succ_self r⟩
            exact if_pos hcond
          · intro l _ hl
            have hne : l.1 ≠ r := fun h => hl (Fin.ext h)
            have hfalse : ¬(rFin.1 ≤ l.1 ∧ l.1 < r + 1) := by dsimp [rFin]; omega
            exact if_neg hfalse
          · intro h; exact absurd (Finset.mem_univ _) h
        rw [hr_inner]
        congr 1
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ rFin)]
        have hr_not : ¬(rFin.1 < r) := lt_irrefl r
        simp only [hr_not, ↓reduceIte, zero_add]
        refine Finset.sum_congr rfl fun j hj => ?_
        have hj_ne : j.1 ≠ r := fun h => (Finset.mem_erase.mp hj).1 (Fin.ext h)
        have hiff : j.1 < r + 1 ↔ j.1 < r := by omega
        by_cases hjr : j.1 < r
        · simp only [hiff.mpr hjr, hjr, ↓reduceIte]
          have hinner : (∑ l : Fin D.m, if j.1 ≤ l.1 ∧ l.1 < r + 1 then D.exp l else 0) =
              D.exp rFin + ∑ l : Fin D.m, if j.1 ≤ l.1 ∧ l.1 < r then D.exp l else 0 := by
            rw [← Finset.add_sum_erase _ _ (Finset.mem_univ rFin)]
            have hcond : j.1 ≤ rFin.1 ∧ rFin.1 < r + 1 := by dsimp [rFin]; omega
            simp only [hcond, ↓reduceIte]
            congr 1
            rw [← Finset.add_sum_erase _ _ (Finset.mem_univ rFin)]
            have hnot : ¬(j.1 ≤ rFin.1 ∧ rFin.1 < r) := by dsimp [rFin]; omega
            simp only [hnot, ↓reduceIte, zero_add]
            refine Finset.sum_congr rfl fun l hl => ?_
            have hl_ne : l.1 ≠ r := fun h => (Finset.mem_erase.mp hl).1 (Fin.ext h)
            have hiff2 : (j.1 ≤ l.1 ∧ l.1 < r + 1) ↔ (j.1 ≤ l.1 ∧ l.1 < r) := by omega
            simp only [hiff2]
          have harg : z + (∑ l : Fin D.m, if j.1 ≤ l.1 ∧ l.1 < r + 1 then D.exp l else 0) =
              z + D.exp rFin + (∑ l : Fin D.m, if j.1 ≤ l.1 ∧ l.1 < r then D.exp l else 0) := by linarith
          rw [harg]
        · have hjr' : ¬(j.1 < r + 1) := mt hiff.mp hjr
          simp only [hjr', hjr, ↓reduceIte]
      rw [hsplit_p, add_comm]
  have hfinal := hind D.m le_rfl n
  dsimp only at hfinal
  have hm_ne : D.m ≠ 0 := by omega
  simp only [hm_ne, ↓reduceDIte] at hfinal
  rw [D.pref_m, show D.w ^ t * D.w = D.w ^ (t + 1) by rw [zpow_add, zpow_one]] at hfinal
  change D.YAt (t + 1) x n = _ at hfinal
  rw [hfinal]
  have harg0 : n + (∑ j : Fin D.m, if j.1 < D.m then D.exp j else 0) = n + D.delay 0 := by
    unfold delay; congr 1; refine Finset.sum_congr rfl fun j _ => ?_; simp [j.isLt]
  rw [harg0]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [j.isLt, ↓reduceIte]
  have hargj : n + (∑ l : Fin D.m, if j.1 ≤ l.1 ∧ l.1 < D.m then D.exp l else 0) = n + D.delay j.1 := by
    unfold delay; congr 1; refine Finset.sum_congr rfl fun l _ => ?_; simp [l.isLt]
  rw [hargj]

/-- Linear indexing of axis centers `z ↦ axCenter (z / m) (z % m)`. -/
def axIdx (z : ℤ) : Fin D.m :=
  ⟨(z % (D.m : ℤ)).toNat, by
    have hmZ : (0 : ℤ) < (D.m : ℤ) := by have := D.hm2; omega
    have h1 := Int.emod_nonneg z hmZ.ne'
    have h2 := Int.emod_lt_of_pos z hmZ
    omega⟩

def axC (z : ℤ) : FreeGen 2 :=
  D.axCenter (z / (D.m : ℤ)) (D.axIdx z)

lemma axC_mul_step (z : ℤ) :
    D.axC (z + 1) = D.axC z * (gen (D.col (D.axIdx z))) ^ (D.exp (D.axIdx z)) := by
  have hm2 := D.hm2
  have hmZ : (0 : ℤ) < (D.m : ℤ) := by omega
  have h1 := Int.emod_nonneg z hmZ.ne'
  have h2 := Int.emod_lt_of_pos z hmZ
  have hstep := D.axCenter_step (z / (D.m : ℤ)) (D.axIdx z)
  rw [show D.axC z * (gen (D.col (D.axIdx z))) ^ (D.exp (D.axIdx z)) = _ from hstep]
  by_cases hr : (D.axIdx z).1 + 1 < D.m
  · simp only [hr, ↓reduceDIte]
    have hrem : z % (D.m : ℤ) + 1 < (D.m : ℤ) := by dsimp [axIdx] at hr; omega
    have hdiv : (z + 1) / (D.m : ℤ) = z / (D.m : ℤ) := by
      have hq : z = (D.m : ℤ) * (z / (D.m : ℤ)) + z % (D.m : ℤ) := (Int.mul_ediv_add_emod z D.m).symm
      conv_lhs => rw [hq, add_assoc]
      rw [Int.mul_add_ediv_left _ _ hmZ.ne', Int.ediv_eq_zero_of_lt (by omega) hrem, add_zero]
    have hmod : (z + 1) % (D.m : ℤ) = z % (D.m : ℤ) + 1 := by
      have hq : z = (D.m : ℤ) * (z / (D.m : ℤ)) + z % (D.m : ℤ) := (Int.mul_ediv_add_emod z D.m).symm
      conv_lhs => rw [hq, add_assoc]
      rw [Int.mul_add_emod_self_left, Int.emod_eq_of_lt (by omega) hrem]
    dsimp [axC, axIdx]; rw [hdiv]; congr 1; apply Fin.ext; dsimp; rw [hmod]; omega
  · simp only [hr, ↓reduceDIte]
    have hrem : z % (D.m : ℤ) + 1 = (D.m : ℤ) := by dsimp [axIdx] at hr; omega
    have hdiv : (z + 1) / (D.m : ℤ) = z / (D.m : ℤ) + 1 := by
      have hq : z = (D.m : ℤ) * (z / (D.m : ℤ)) + z % (D.m : ℤ) := (Int.mul_ediv_add_emod z D.m).symm
      conv_lhs => rw [hq, add_assoc, hrem]
      rw [Int.mul_add_ediv_left _ _ hmZ.ne', Int.ediv_self hmZ.ne']
    have hmod : (z + 1) % (D.m : ℤ) = 0 := by
      have hq : z = (D.m : ℤ) * (z / (D.m : ℤ)) + z % (D.m : ℤ) := (Int.mul_ediv_add_emod z D.m).symm
      conv_lhs => rw [hq, add_assoc, hrem]
      rw [Int.mul_add_emod_self_left, Int.emod_self]
    dsimp [axC, axIdx]; rw [hdiv]; congr 1; apply Fin.ext; dsimp; rw [hmod]; simp

lemma axIdx_succ_ne (z : ℤ) : D.col (D.axIdx (z + 1)) ≠ D.col (D.axIdx z) := by
  have hm2 := D.hm2
  have hmZ : (0 : ℤ) < (D.m : ℤ) := by omega
  have h1 := Int.emod_nonneg z hmZ.ne'
  have h2 := Int.emod_lt_of_pos z hmZ
  have hmod : ((D.axIdx z).1 + 1) % D.m = (D.axIdx (z + 1)).1 := by
    have hq : z = (D.m : ℤ) * (z / (D.m : ℤ)) + z % (D.m : ℤ) := (Int.mul_ediv_add_emod z D.m).symm
    have hmod_z : (z + 1) % (D.m : ℤ) = (z % (D.m : ℤ) + 1) % (D.m : ℤ) := by
      conv_lhs => rw [hq, add_assoc]
      rw [Int.mul_add_emod_self_left]
    dsimp [axIdx]; rw [hmod_z]
    have hcast : (((z % (D.m : ℤ)).toNat + 1 : ℕ) : ℤ) = z % (D.m : ℤ) + 1 := by push_cast; omega
    rw [← hcast, ← Int.natCast_emod, Int.toNat_natCast]
  have hfin : (⟨((D.axIdx z).1 + 1) % D.m, Nat.mod_lt _ (by omega)⟩ : Fin D.m) = D.axIdx (z + 1) :=
    Fin.ext hmod
  rw [← hfin]
  exact (D.hcol_cyc (D.axIdx z)).symm

lemma axC_prod_spec (z₀ : ℤ) (s : ℕ) (hs : 1 ≤ s) :
    ((D.axC z₀)⁻¹ * D.axC (z₀ + s)).toWord ≠ [] ∧
    (∀ p ∈ ((D.axC z₀)⁻¹ * D.axC (z₀ + s)).toWord.head?, p.1 = D.col (D.axIdx z₀)) ∧
    (∀ p ∈ ((D.axC z₀)⁻¹ * D.axC (z₀ + s)).toWord.getLast?, p.1 = D.col (D.axIdx (z₀ + (s - 1 : ℕ)))) ∧
    (2 ≤ s → ∃ p ∈ ((D.axC z₀)⁻¹ * D.axC (z₀ + s)).toWord, p.1 = D.col (D.axIdx (z₀ + 1))) := by
  induction s with
  | zero => omega
  | succ s ih =>
    cases s with
    | zero =>
      have heq1 : (D.axC z₀)⁻¹ * D.axC (z₀ + (1 : ℕ)) = (gen (D.col (D.axIdx z₀))) ^ (D.exp (D.axIdx z₀)) := by
        rw [Nat.cast_one, D.axC_mul_step z₀, inv_mul_cancel_left]
      rw [heq1]
      have ⟨hne, hmem⟩ := zpow_gen_toWord_spec (D.col (D.axIdx z₀)) (D.hexp (D.axIdx z₀))
      exact ⟨hne, fun p hp => hmem p (List.mem_of_head? hp),
        fun p hp => by simp only [Nat.sub_self, Nat.cast_zero, add_zero]; exact hmem p (List.mem_of_getLast? hp),
        fun h => by omega⟩
    | succ s' =>
      rcases ih (by omega) with ⟨hne_p, hh_p, hl_p, h2_p⟩
      set prefG := (D.axC z₀)⁻¹ * D.axC (z₀ + ((s' + 1 : ℕ) : ℤ))
      set stepG := (gen (D.col (D.axIdx (z₀ + ((s' + 1 : ℕ) : ℤ))))) ^ (D.exp (D.axIdx (z₀ + ((s' + 1 : ℕ) : ℤ))))
      have ⟨hne_s, hmem_s⟩ := zpow_gen_toWord_spec (D.col (D.axIdx (z₀ + ((s' + 1 : ℕ) : ℤ))))
        (D.hexp (D.axIdx (z₀ + ((s' + 1 : ℕ) : ℤ))))
      have hmul_eq : (D.axC z₀)⁻¹ * D.axC (z₀ + ((s' + 2 : ℕ) : ℤ)) = prefG * stepG := by
        dsimp [prefG, stepG]
        have hadd : z₀ + ((s' : ℤ) + 2) = (z₀ + ((s' : ℤ) + 1)) + 1 := by ring
        push_cast
        rw [hadd, D.axC_mul_step]
        group
      have hcat_red : FreeGroup.IsReduced (prefG.toWord ++ stepG.toWord) := by
        rw [FreeGroup.IsReduced, List.isChain_append]
        refine ⟨FreeGroup.isReduced_toWord, FreeGroup.isReduced_toWord, fun a ha b hb => ?_⟩
        have ha_col : a.1 = D.col (D.axIdx (z₀ + (s' : ℕ))) := hl_p a ha
        have hb_col : b.1 = D.col (D.axIdx (z₀ + ((s' + 1 : ℕ) : ℤ))) := hmem_s b (List.mem_of_head? hb)
        have hne_col := D.axIdx_succ_ne (z₀ + (s' : ℕ))
        rw [show z₀ + (s' : ℕ) + 1 = z₀ + ((s' + 1 : ℕ) : ℤ) by push_cast; ring] at hne_col
        intro heq; exact False.elim (hne_col (by rw [← hb_col, ← heq, ha_col]))
      have htw : (prefG * stepG).toWord = prefG.toWord ++ stepG.toWord := by
        have : prefG * stepG = FreeGroup.mk (prefG.toWord ++ stepG.toWord) := by
          calc prefG * stepG = FreeGroup.mk prefG.toWord * FreeGroup.mk stepG.toWord := by
                rw [FreeGroup.mk_toWord, FreeGroup.mk_toWord]
            _ = FreeGroup.mk (prefG.toWord ++ stepG.toWord) := rfl
        rw [this, FreeGroup.toWord_mk, FreeGroup.IsReduced.reduce_eq hcat_red]
      rw [hmul_eq, htw]
      refine ⟨by simp [hne_p], fun p hp => ?_, fun p hp => ?_, fun _ => ?_⟩
      · rw [List.head?_append_of_ne_nil _ hne_p] at hp; exact hh_p p hp
      · rw [List.getLast?_append_of_ne_nil _ hne_s] at hp
        simp only [Nat.add_sub_cancel]
        exact hmem_s p (List.mem_of_getLast? hp)
      · cases s' with
        | zero =>
          cases hhd : stepG.toWord.head? with
          | none => exact absurd (List.head?_eq_none_iff.mp hhd) hne_s
          | some p =>
            refine ⟨p, List.mem_append_right _ (List.mem_of_head? hhd), ?_⟩
            simpa using hmem_s p (List.mem_of_head? hhd)
        | succ s'' =>
          rcases h2_p (by omega) with ⟨p, hp, hpc⟩
          exact ⟨p, List.mem_append_left _ hp, hpc⟩

lemma axC_injective : Function.Injective D.axC := by
  intro z₁ z₂ h
  rcases lt_trichotomy z₁ z₂ with hlt | heq | hgt
  · have ⟨hne, _, _, _⟩ := D.axC_prod_spec z₁ (z₂ - z₁).toNat (by omega)
    have hzs : z₁ + ((z₂ - z₁).toNat : ℤ) = z₂ := by omega
    rw [hzs, h, inv_mul_cancel, FreeGroup.toWord_one] at hne
    exact absurd rfl hne
  · exact heq
  · have ⟨hne, _, _, _⟩ := D.axC_prod_spec z₂ (z₁ - z₂).toNat (by omega)
    have hzs : z₂ + ((z₁ - z₂).toNat : ℤ) = z₁ := by omega
    rw [hzs, h, inv_mul_cancel, FreeGroup.toWord_one] at hne
    exact absurd rfl hne

lemma axCenter_eq_axC (t : ℤ) (r : Fin D.m) : D.axCenter t r = D.axC (t * (D.m : ℤ) + (r.1 : ℤ)) := by
  have hm2 := D.hm2
  have hmZ : (0 : ℤ) < (D.m : ℤ) := by omega
  have hr1 : (0 : ℤ) ≤ (r.1 : ℤ) := by positivity
  have hr2 : (r.1 : ℤ) < (D.m : ℤ) := by exact_mod_cast r.isLt
  have hdiv : (t * (D.m : ℤ) + (r.1 : ℤ)) / (D.m : ℤ) = t := by
    rw [mul_comm t (D.m : ℤ), Int.mul_add_ediv_left _ _ hmZ.ne', Int.ediv_eq_zero_of_lt hr1 hr2, add_zero]
  have hmod : (t * (D.m : ℤ) + (r.1 : ℤ)) % (D.m : ℤ) = (r.1 : ℤ) := by
    rw [mul_comm t (D.m : ℤ), Int.mul_add_emod_self_left, Int.emod_eq_of_lt hr1 hr2]
  dsimp [axC, axIdx]; rw [hdiv]; congr 1; apply Fin.ext; dsimp; rw [hmod]; exact Int.toNat_natCast r.1

lemma axCenter_injective : Function.Injective (fun tr : ℤ × Fin D.m => D.axCenter tr.1 tr.2) := by
  rintro ⟨t₁, r₁⟩ ⟨t₂, r₂⟩ h
  dsimp only at h
  rw [D.axCenter_eq_axC, D.axCenter_eq_axC] at h
  have hz := D.axC_injective h
  have hr1 := r₁.isLt; have hr2 := r₂.isLt
  have ht : t₁ = t₂ := by
    have hmZ : (0 : ℤ) < (D.m : ℤ) := by have := D.hm2; omega
    have h1 : (t₁ * (D.m : ℤ) + (r₁.1 : ℤ)) / (D.m : ℤ) = t₁ := by
      rw [mul_comm t₁ (D.m : ℤ), Int.mul_add_ediv_left _ _ hmZ.ne',
        Int.ediv_eq_zero_of_lt (by positivity) (by exact_mod_cast hr1), add_zero]
    have h2 : (t₂ * (D.m : ℤ) + (r₂.1 : ℤ)) / (D.m : ℤ) = t₂ := by
      rw [mul_comm t₂ (D.m : ℤ), Int.mul_add_ediv_left _ _ hmZ.ne',
        Int.ediv_eq_zero_of_lt (by positivity) (by exact_mod_cast hr2), add_zero]
    rw [← h1, hz, h2]
  subst ht
  have hr : r₁ = r₂ := Fin.ext (by omega)
  exact Prod.ext rfl hr

lemma w_ne_one : D.w ≠ 1 := by
  intro hw1
  have h := D.axCenter_injective (a₁ := (0, ⟨0, by have := D.hm2; omega⟩))
    (a₂ := (1, ⟨0, by have := D.hm2; omega⟩)) (by simp [axCenter, hw1])
  have h01 : (0 : ℤ) = 1 := congrArg (fun p : ℤ × Fin D.m => p.1) h
  omega

/-- Centers outside the bi-infinite axis of `w`. -/
abbrev OffPath : Type := {g : FreeGen 2 // ∀ t r, g ≠ D.axCenter t r}

/-- Explicit off-path witness `(gen (col 0)) ^ e_off` with `e_off ∉ {0, exp 0}`. -/
def offWitness : D.OffPath :=
  let c0 := D.col ⟨0, by have := D.hm2; omega⟩
  let e_off : ℤ := if D.exp ⟨0, by have := D.hm2; omega⟩ = 1 then 2 else 1
  ⟨(gen c0) ^ e_off, by
    intro t r heq
    have hm2 := D.hm2
    have he_ne0 : e_off ≠ 0 := by dsimp [e_off]; split_ifs <;> omega
    have he_ne_exp : e_off ≠ D.exp ⟨0, by omega⟩ := by dsimp [e_off]; split_ifs <;> omega
    rw [D.axCenter_eq_axC] at heq
    set z : ℤ := t * (D.m : ℤ) + (r.1 : ℤ)
    have hax0 : D.axC 0 = 1 := by
      have : (0 : ℤ) = 0 * (D.m : ℤ) + ((⟨0, by omega⟩ : Fin D.m).1 : ℤ) := by simp
      rw [this, ← D.axCenter_eq_axC]; simp [axCenter, D.pref_zero]
    have hax1 : D.axC 1 = (gen c0) ^ (D.exp ⟨0, by omega⟩) := by
      have h := D.axC_mul_step 0
      rw [zero_add, hax0, one_mul] at h
      have hidx0 : D.axIdx 0 = ⟨0, by omega⟩ := by apply Fin.ext; simp [axIdx]
      rw [hidx0] at h; exact h
    have ⟨hne_w, hmem_w⟩ := zpow_gen_toWord_spec c0 he_ne0
    by_cases hz0 : z = 0
    · rw [hz0, hax0] at heq
      have hgen_ne1 : (gen c0 : FreeGen 2) ≠ 1 := fun h => by
        have := congrArg FreeGroup.toWord h; simp [gen, FreeGroup.toWord_of, FreeGroup.toWord_one] at this
      exact he_ne0 (freeGen_zpow_injective hgen_ne1 (by simpa using heq))
    · by_cases hz1 : z = 1
      · rw [hz1, hax1] at heq
        have hgen_ne1 : (gen c0 : FreeGen 2) ≠ 1 := fun h => by
          have := congrArg FreeGroup.toWord h; simp [gen, FreeGroup.toWord_of, FreeGroup.toWord_one] at this
        exact he_ne_exp (freeGen_zpow_injective hgen_ne1 heq)
      · by_cases hzpos : 2 ≤ z
        · rcases D.axC_prod_spec 0 z.toNat (by omega) with ⟨_, _, _, h2⟩
          have hz_eq : (0 : ℤ) + (z.toNat : ℤ) = z := by omega
          rw [hz_eq, hax0, inv_one, one_mul, ← heq] at h2
          rcases h2 (by omega) with ⟨p, hp, hpc⟩
          have hp0 : p.1 = c0 := hmem_w p hp
          have hne_col := D.axIdx_succ_ne 0
          have hidx0 : D.axIdx 0 = ⟨0, by omega⟩ := by apply Fin.ext; simp [axIdx]
          rw [hidx0] at hne_col
          exact hne_col (by rw [← hpc, hp0])
        · have hzneg : z ≤ -1 := by omega
          rcases D.axC_prod_spec z (-z).toNat (by omega) with ⟨hne_p, _, hl_p, _⟩
          have hz_eq : z + ((-z).toNat : ℤ) = 0 := by omega
          have hdiff : (D.axC z)⁻¹ * D.axC (z + ((-z).toNat : ℤ)) = (gen c0) ^ (-e_off) := by
            rw [hz_eq, hax0, mul_one, ← heq, zpow_neg]
          rw [hdiff] at hne_p hl_p
          have ⟨_, hmem_neg⟩ := zpow_gen_toWord_spec c0 (neg_ne_zero.mpr he_ne0)
          cases hlast : ((gen c0) ^ (-e_off)).toWord.getLast? with
          | none => exact absurd (List.getLast?_eq_none_iff.mp hlast) hne_p
          | some p =>
            have h1 := hl_p p hlast
            have h2 := hmem_neg p (List.mem_of_getLast? hlast)
            have hzm1 : z + (((-z).toNat - 1 : ℕ) : ℤ) = -1 := by omega
            rw [hzm1] at h1
            have hne_col := D.axIdx_succ_ne (-1)
            have hidx0 : D.axIdx 0 = ⟨0, by omega⟩ := by apply Fin.ext; simp [axIdx]
            rw [show (-1 : ℤ) + 1 = 0 by ring, hidx0] at hne_col
            dsimp [c0] at h2
            exact hne_col (by rw [← h2, h1])⟩

/-- `⟨w⟩`-orbit equivalence relation on `D.OffPath`. -/
def offSetoid : Setoid D.OffPath where
  r a b := ∃ t : ℤ, b.1 = D.w ^ t * a.1
  iseqv :=
    ⟨fun a => ⟨0, by simp⟩,
     fun ⟨t, ht⟩ => ⟨-t, by rw [ht, ← mul_assoc, ← zpow_add, neg_add_cancel, zpow_zero, one_mul]⟩,
     fun ⟨t₁, h₁⟩ ⟨t₂, h₂⟩ => ⟨t₂ + t₁, by rw [h₂, h₁, ← mul_assoc, ← zpow_add]⟩⟩

abbrev OffOrbit : Type := Quotient D.offSetoid

def o0 : D.OffOrbit := Quotient.mk D.offSetoid D.offWitness

instance instCountableOffOrbit : Countable D.OffOrbit := by
  letI : Setoid D.OffPath := D.offSetoid
  exact Quotient.countable

/-- `⟨w⟩`-equivariant bijection `FreeGen 2 ≃ ℤ × (Fin D.m ⊕ D.OffOrbit)`. -/
noncomputable def centerEquiv : FreeGen 2 ≃ ℤ × (Fin D.m ⊕ D.OffOrbit) := by
  let invF : ℤ × (Fin D.m ⊕ D.OffOrbit) → FreeGen 2 := fun p =>
    match p.2 with
    | Sum.inl r => D.axCenter p.1 r
    | Sum.inr o => D.w ^ p.1 * (Quotient.out o).1
  have hbij : Function.Bijective invF := by
    constructor
    · rintro ⟨t₁, u₁⟩ ⟨t₂, u₂⟩ h
      cases u₁ with
      | inl r₁ =>
        cases u₂ with
        | inl r₂ =>
          have htr := D.axCenter_injective (a₁ := (t₁, r₁)) (a₂ := (t₂, r₂)) h
          exact Prod.ext (congrArg (fun p : ℤ × Fin D.m => p.1) htr)
            (congrArg Sum.inl (congrArg (fun p : ℤ × Fin D.m => p.2) htr))
        | inr o₂ =>
          exfalso
          have hmem := (Quotient.out o₂).2 (t₁ - t₂) r₁
          apply hmem
          change (Quotient.out o₂).1 = D.w ^ (t₁ - t₂) * D.pref r₁.1
          have h' : D.w ^ t₁ * D.pref r₁.1 = D.w ^ t₂ * (Quotient.out o₂).1 := h
          calc (Quotient.out o₂).1 = D.w ^ (-t₂) * (D.w ^ t₂ * (Quotient.out o₂).1) := by
                rw [← mul_assoc, ← zpow_add, neg_add_cancel, zpow_zero, one_mul]
            _ = D.w ^ (-t₂) * (D.w ^ t₁ * D.pref r₁.1) := by rw [← h']
            _ = D.w ^ (t₁ - t₂) * D.pref r₁.1 := by rw [← mul_assoc, ← zpow_add, neg_add_eq_sub]
      | inr o₁ =>
        cases u₂ with
        | inl r₂ =>
          exfalso
          have hmem := (Quotient.out o₁).2 (t₂ - t₁) r₂
          apply hmem
          change (Quotient.out o₁).1 = D.w ^ (t₂ - t₁) * D.pref r₂.1
          have h' : D.w ^ t₁ * (Quotient.out o₁).1 = D.w ^ t₂ * D.pref r₂.1 := h
          calc (Quotient.out o₁).1 = D.w ^ (-t₁) * (D.w ^ t₁ * (Quotient.out o₁).1) := by
                rw [← mul_assoc, ← zpow_add, neg_add_cancel, zpow_zero, one_mul]
            _ = D.w ^ (-t₁) * (D.w ^ t₂ * D.pref r₂.1) := by rw [h']
            _ = D.w ^ (t₂ - t₁) * D.pref r₂.1 := by rw [← mul_assoc, ← zpow_add, neg_add_eq_sub]
        | inr o₂ =>
          have h' : D.w ^ t₁ * (Quotient.out o₁).1 = D.w ^ t₂ * (Quotient.out o₂).1 := h
          have ho : o₁ = o₂ := by
            rw [← Quotient.out_eq o₁, ← Quotient.out_eq o₂]
            apply Quotient.sound
            refine ⟨t₁ - t₂, ?_⟩
            calc (Quotient.out o₂).1 = D.w ^ (-t₂) * (D.w ^ t₂ * (Quotient.out o₂).1) := by
                  rw [← mul_assoc, ← zpow_add, neg_add_cancel, zpow_zero, one_mul]
              _ = D.w ^ (-t₂) * (D.w ^ t₁ * (Quotient.out o₁).1) := by rw [← h']
              _ = D.w ^ (t₁ - t₂) * (Quotient.out o₁).1 := by rw [← mul_assoc, ← zpow_add, neg_add_eq_sub]
          subst ho
          have hw_eq : D.w ^ t₁ = D.w ^ t₂ := mul_right_cancel h'
          exact Prod.ext (freeGen_zpow_injective D.w_ne_one hw_eq) rfl
    · intro g
      by_cases hax : ∃ (t : ℤ) (r : Fin D.m), g = D.axCenter t r
      · rcases hax with ⟨t, r, rfl⟩
        exact ⟨(t, Sum.inl r), rfl⟩
      · push Not at hax
        let gOff : D.OffPath := ⟨g, hax⟩
        let o : D.OffOrbit := Quotient.mk D.offSetoid gOff
        have hrel : D.offSetoid.r (Quotient.out o) gOff := Quotient.exact (Quotient.out_eq o)
        rcases hrel with ⟨t, ht⟩
        exact ⟨(t, Sum.inr o), ht.symm⟩
  exact (Equiv.ofBijective invF hbij).symm

lemma centerEquiv_symm_inl (t : ℤ) (r : Fin D.m) :
    D.centerEquiv.symm (t, Sum.inl r) = D.axCenter t r := rfl

lemma centerEquiv_symm_shift (t : ℤ) (u : Fin D.m ⊕ D.OffOrbit) :
    D.centerEquiv.symm (t - 1, u) = D.w⁻¹ * D.centerEquiv.symm (t, u) := by
  cases u with
  | inl r =>
    change D.w ^ (t - 1) * D.pref r.1 = D.w⁻¹ * (D.w ^ t * D.pref r.1)
    rw [← mul_assoc, show D.w⁻¹ = D.w ^ (-1 : ℤ) from (zpow_neg_one D.w).symm, ← zpow_add]
    congr 2; ring
  | inr o =>
    change D.w ^ (t - 1) * (Quotient.out o).1 = D.w⁻¹ * (D.w ^ t * (Quotient.out o).1)
    rw [← mul_assoc, show D.w⁻¹ = D.w ^ (-1 : ℤ) from (zpow_neg_one D.w).symm, ← zpow_add]
    congr 2; ring

/-! #### Within-Period Trigger Recoding, Independent Representation, and Involution Replacement -/

abbrev PeriodRaw : Type := (Fin D.m ⊕ D.OffOrbit) → (ℤ → Sign)

noncomputable def rawPeriodLaw : Measure D.PeriodRaw :=
  Measure.infinitePi (fun _ : Fin D.m ⊕ D.OffOrbit => rawSingleLaw)

instance instIsProbabilityRawPeriodLaw : IsProbabilityMeasure D.rawPeriodLaw := by
  unfold rawPeriodLaw; infer_instance

/-- Recoded period symbol:
`(flags, p01, resUnif, pRest, pOff0Pos, pOffRest)`. -/
abbrev RecSym : Type :=
  (Fin 2 → ℕ+ → Bool) ×
  (Fin 2 → ℤ → Sign) ×
  (Fin 2 × ℕ+ → ℝ) ×
  ({r : Fin D.m // 2 ≤ r.1} → ℤ → Sign) ×
  (ℕ+ → Sign) ×
  ({o : D.OffOrbit // o ≠ D.o0} → ℤ → Sign)

lemma standardBorel_recSym : StandardBorelSpace D.RecSym := by
  haveI : DiscreteTopology Bool := inferInstance
  haveI : PolishSpace Bool := inferInstance
  haveI : BorelSpace Bool := ⟨le_antisymm (fun s _ =>
    MeasurableSpace.measurableSet_generateFrom (isOpen_discrete s)) le_top⟩
  haveI : DiscreteTopology Sign := inferInstance
  haveI : PolishSpace Sign := inferInstance
  haveI : BorelSpace Sign := ⟨le_antisymm (fun s _ =>
    MeasurableSpace.measurableSet_generateFrom (isOpen_discrete s)) le_top⟩
  haveI : PolishSpace (Fin 2 → ℕ+ → Bool) := inferInstance
  haveI : BorelSpace (Fin 2 → ℕ+ → Bool) := Pi.borelSpace
  haveI : StandardBorelSpace (Fin 2 → ℕ+ → Bool) := inferInstance
  haveI : StandardBorelSpace (Fin 2 → ℤ → Sign) := by
    haveI : PolishSpace (ℤ → Sign) := inferInstance
    haveI : BorelSpace (ℤ → Sign) := Pi.borelSpace
    haveI : PolishSpace (Fin 2 → ℤ → Sign) := inferInstance
    haveI : BorelSpace (Fin 2 → ℤ → Sign) := Pi.borelSpace
    exact inferInstance
  haveI : StandardBorelSpace (Fin 2 × ℕ+ → ℝ) := by
    haveI : PolishSpace (Fin 2 × ℕ+ → ℝ) := inferInstance
    haveI : BorelSpace (Fin 2 × ℕ+ → ℝ) := Pi.borelSpace
    exact inferInstance
  haveI : StandardBorelSpace ({r : Fin D.m // 2 ≤ r.1} → ℤ → Sign) := by
    haveI : PolishSpace (ℤ → Sign) := inferInstance
    haveI : BorelSpace (ℤ → Sign) := Pi.borelSpace
    haveI : PolishSpace ({r : Fin D.m // 2 ≤ r.1} → ℤ → Sign) := inferInstance
    haveI : BorelSpace ({r : Fin D.m // 2 ≤ r.1} → ℤ → Sign) := Pi.borelSpace
    exact inferInstance
  haveI : StandardBorelSpace (ℕ+ → Sign) := standardBorel_pi_sign ℕ+
  haveI : StandardBorelSpace ({o : D.OffOrbit // o ≠ D.o0} → ℤ → Sign) := by
    haveI : Countable {o : D.OffOrbit // o ≠ D.o0} := inferInstance
    haveI : PolishSpace (ℤ → Sign) := inferInstance
    haveI : BorelSpace (ℤ → Sign) := Pi.borelSpace
    haveI : PolishSpace ({o : D.OffOrbit // o ≠ D.o0} → ℤ → Sign) := inferInstance
    haveI : BorelSpace ({o : D.OffOrbit // o ≠ D.o0} → ℤ → Sign) := Pi.borelSpace
    exact inferInstance
  exact inferInstance

def fin2ToM (b : Fin 2) : Fin D.m := ⟨b.1, by have := D.hm2; omega⟩

noncomputable def periodRecode (raw : D.PeriodRaw) : D.RecSym :=
  let U : Fin 2 × ℕ+ → ℝ := fun p =>
    bitsToReal (fun k => raw (Sum.inr D.o0) (nonposIntEquiv.symm (p, k)).1)
  let F : Fin 2 → ℕ+ → Bool := fun b j =>
    (blockRecode j (fun idx : BlockIdx j => raw (Sum.inl (D.fin2ToM b)) (idx.1 : ℤ), U (b, j))).1.1
  let P01 : Fin 2 → ℤ → Sign := fun b z => raw (Sum.inl (D.fin2ToM b)) z
  let V : Fin 2 × ℕ+ → ℝ := fun p =>
    (blockRecode p.2 (fun idx : BlockIdx p.2 => raw (Sum.inl (D.fin2ToM p.1)) (idx.1 : ℤ), U p)).2
  let pRest : {r : Fin D.m // 2 ≤ r.1} → ℤ → Sign := fun r z => raw (Sum.inl r.1) z
  let pOff0Pos : ℕ+ → Sign := fun n => raw (Sum.inr D.o0) (n : ℤ)
  let pOffRest : {o : D.OffOrbit // o ≠ D.o0} → ℤ → Sign := fun o z => raw (Sum.inr o.1) z
  (F, P01, V, pRest, pOff0Pos, pOffRest)

noncomputable def periodUnrecode (s : D.RecSym) : D.PeriodRaw := fun u =>
  match u with
  | Sum.inl r =>
    if hr : r.1 < 2 then s.2.1 ⟨r.1, hr⟩ else s.2.2.2.1 ⟨r, by omega⟩
  | Sum.inr o =>
    if _ho : o = D.o0 then
      fun z =>
        if hz : 0 < z then s.2.2.2.2.1 ⟨z.toNat, by omega⟩
        else
          let pk := nonposIntEquiv ⟨z, not_lt.mp hz⟩
          let uVal := (blockUnrecode pk.1.2
            ((s.1 pk.1.1 pk.1.2, fun idx : BlockIdx pk.1.2 => s.2.1 pk.1.1 (idx.1 : ℤ)),
              s.2.2.1 pk.1)).2
          realToBits uVal pk.2
    else
      s.2.2.2.2.2 ⟨o, _ho⟩

lemma measurable_periodRecode : Measurable D.periodRecode := by
  have hU : ∀ p : Fin 2 × ℕ+, Measurable (fun raw : D.PeriodRaw =>
      bitsToReal (fun k => raw (Sum.inr D.o0) (nonposIntEquiv.symm (p, k)).1)) := fun p =>
    measurable_bitsToReal.comp (Measurable.of_eval fun k =>
      (measurable_pi_apply _).comp (measurable_pi_apply (Sum.inr D.o0)))
  have hW : ∀ p : Fin 2 × ℕ+, Measurable (fun raw : D.PeriodRaw =>
      fun idx : BlockIdx p.2 => raw (Sum.inl (D.fin2ToM p.1)) (idx.1 : ℤ)) := fun p =>
    Measurable.of_eval fun idx =>
      (measurable_pi_apply (idx.1 : ℤ)).comp (measurable_pi_apply (Sum.inl (D.fin2ToM p.1)))
  refine Measurable.prodMk ?_ (Measurable.prodMk ?_ (Measurable.prodMk ?_
    (Measurable.prodMk ?_ (Measurable.prodMk ?_ ?_))))
  · refine Measurable.of_eval fun b => Measurable.of_eval fun j => ?_
    exact (measurable_fst.comp (measurable_fst.comp (measurable_blockRecode j))).comp
      ((hW (b, j)).prodMk (hU (b, j)))
  · exact Measurable.of_eval fun b => measurable_pi_apply (Sum.inl (D.fin2ToM b))
  · refine Measurable.of_eval fun p => ?_
    exact (measurable_snd.comp (measurable_blockRecode p.2)).comp ((hW p).prodMk (hU p))
  · exact Measurable.of_eval fun r => measurable_pi_apply (Sum.inl r.1)
  · exact Measurable.of_eval fun n => (measurable_pi_apply (n : ℤ)).comp (measurable_pi_apply (Sum.inr D.o0))
  · exact Measurable.of_eval fun o => measurable_pi_apply (Sum.inr o.1)

lemma measurable_periodUnrecode : Measurable D.periodUnrecode := by
  refine Measurable.of_eval fun u => ?_
  cases u with
  | inl r =>
    dsimp [periodUnrecode]
    split_ifs with hr
    · exact (measurable_pi_apply (⟨r.1, hr⟩ : Fin 2)).comp (measurable_fst.comp measurable_snd)
    · exact (measurable_pi_apply (⟨r, by omega⟩ : {r : Fin D.m // 2 ≤ r.1})).comp
        (measurable_fst.comp (measurable_snd.comp (measurable_snd.comp measurable_snd)))
  | inr o =>
    dsimp [periodUnrecode]
    split_ifs with ho
    · refine Measurable.of_eval fun z => ?_
      split_ifs with hz
      · exact (measurable_pi_apply (⟨z.toNat, by omega⟩ : ℕ+)).comp
          (measurable_fst.comp (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp measurable_snd))))
      · set pk := nonposIntEquiv ⟨z, not_lt.mp hz⟩
        have hF : Measurable (fun s : D.RecSym => s.1 pk.1.1 pk.1.2) :=
          (measurable_pi_apply pk.1.2).comp ((measurable_pi_apply pk.1.1).comp measurable_fst)
        have hW : Measurable (fun s : D.RecSym => fun idx : BlockIdx pk.1.2 => s.2.1 pk.1.1 (idx.1 : ℤ)) :=
          Measurable.of_eval fun idx =>
            (measurable_pi_apply (idx.1 : ℤ)).comp
              ((measurable_pi_apply pk.1.1).comp (measurable_fst.comp measurable_snd))
        have hV : Measurable (fun s : D.RecSym => s.2.2.1 pk.1) :=
          (measurable_pi_apply pk.1).comp (measurable_fst.comp (measurable_snd.comp measurable_snd))
        have hu : Measurable (fun s : D.RecSym =>
            (blockUnrecode pk.1.2 ((s.1 pk.1.1 pk.1.2, fun idx : BlockIdx pk.1.2 => s.2.1 pk.1.1 (idx.1 : ℤ)),
              s.2.2.1 pk.1)).2) :=
          (measurable_snd.comp (measurable_blockUnrecode pk.1.2)).comp ((hF.prodMk hW).prodMk hV)
        exact ((measurable_pi_apply pk.2).comp measurable_realToBits).comp hu
    · exact (measurable_pi_apply (⟨o, ho⟩ : {o : D.OffOrbit // o ≠ D.o0})).comp
        (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp measurable_snd))))

noncomputable def recLaw : Measure D.RecSym :=
  Measure.map D.periodRecode D.rawPeriodLaw

instance instIsProbabilityRecLaw : IsProbabilityMeasure D.recLaw := by
  constructor
  rw [recLaw, Measure.map_apply D.measurable_periodRecode MeasurableSet.univ,
    Set.preimage_univ, measure_univ]

/-- Independent raw product space used to realize `D.recLaw`:
`(flags, W_trig, U01, resUnif, pRest, pOff0Pos, pOffRest)`. -/
abbrev IndepRaw : Type :=
  (Fin 2 → ℕ+ → Bool) ×
  (Fin 2 → (j : ℕ+) → BlockIdx j → Sign) ×
  (Fin 2 × ℤ → Sign) ×
  (Fin 2 × ℕ+ → ℝ) ×
  ({r : Fin D.m // 2 ≤ r.1} → ℤ → Sign) ×
  (ℕ+ → Sign) ×
  ({o : D.OffOrbit // o ≠ D.o0} → ℤ → Sign)

noncomputable def indepRawLaw : Measure D.IndepRaw :=
  flagLaw.prod
    ((Measure.infinitePi fun _ : Fin 2 => Measure.infinitePi fun j : ℕ+ => constSignLaw (BlockIdx j)).prod
      ((fairProd (Fin 2 × ℤ)).prod
        ((Measure.infinitePi fun _ : Fin 2 × ℕ+ => unitMeasure).prod
          ((Measure.infinitePi fun _ : {r : Fin D.m // 2 ≤ r.1} => rawSingleLaw).prod
            (singleCenterLaw.prod
              (Measure.infinitePi fun _ : {o : D.OffOrbit // o ≠ D.o0} => rawSingleLaw))))))

instance instIsProbabilityIndepRawLaw : IsProbabilityMeasure D.indepRawLaw := by
  unfold indepRawLaw; infer_instance

/-- Assemble `D.RecSym` from independent `(F, W_trig, U01, V, pRest, pOff0Pos, pOffRest)`. -/
def assembleIndep (r : D.IndepRaw) : D.RecSym :=
  let F := r.1
  let W_trig := r.2.1
  let U01 := r.2.2.1
  let P01 : Fin 2 → ℤ → Sign := fun b z =>
    if hz : 0 < z then
      let n : ℕ+ := ⟨z.toNat, by omega⟩
      if F b (blockOf n) then W_trig b (blockOf n) ⟨n, blockEnd_pred_lt n, blockOf_le n⟩
      else U01 (b, z)
    else U01 (b, z)
  (F, P01, r.2.2.2)

lemma measurable_assembleIndep : Measurable D.assembleIndep := by
  refine measurable_fst.prodMk (Measurable.prodMk ?_
    (measurable_snd.comp (measurable_snd.comp measurable_snd)))
  refine Measurable.of_eval fun b => Measurable.of_eval fun z => ?_
  by_cases hz : 0 < z
  · change Measurable (fun r : D.IndepRaw =>
      if h : 0 < z then
        if r.1 b (blockOf ⟨z.toNat, by omega⟩) then
          r.2.1 b (blockOf ⟨z.toNat, by omega⟩) ⟨⟨z.toNat, by omega⟩, blockEnd_pred_lt _, blockOf_le _⟩
        else r.2.2.1 (b, z)
      else r.2.2.1 (b, z))
    simp only [hz, ↓reduceDIte]
    refine Measurable.ite ?_ ?_ ?_
    · change MeasurableSet ((fun r : D.IndepRaw => r.1 b (blockOf ⟨z.toNat, by omega⟩)) ⁻¹' {true})
      exact ((measurable_pi_apply (blockOf ⟨z.toNat, by omega⟩)).comp
        ((measurable_pi_apply b).comp measurable_fst)) (MeasurableSet.singleton true)
    · exact (measurable_pi_apply (⟨⟨z.toNat, by omega⟩, blockEnd_pred_lt _, blockOf_le _⟩ : BlockIdx (blockOf ⟨z.toNat, by omega⟩))).comp
        ((measurable_pi_apply (blockOf ⟨z.toNat, by omega⟩)).comp
          ((measurable_pi_apply b).comp (measurable_fst.comp measurable_snd)))
    · exact (measurable_pi_apply (b, z)).comp (measurable_fst.comp (measurable_snd.comp measurable_snd))
  · change Measurable (fun r : D.IndepRaw =>
      if h : 0 < z then _ else r.2.2.1 (b, z))
    simp only [hz, ↓reduceDIte]
    exact (measurable_pi_apply (b, z)).comp (measurable_fst.comp (measurable_snd.comp measurable_snd))

/-- Core within-period factorization lemma:
1. `periodUnrecode (periodRecode raw) = raw` for `D.rawPeriodLaw`-a.e. `raw`.
2. `Measure.map D.assembleIndep D.indepRawLaw = D.recLaw`. -/
lemma periodRecode_spec :
    (∀ᵐ raw ∂D.rawPeriodLaw, D.periodUnrecode (D.periodRecode raw) = raw) ∧
    Measure.map D.assembleIndep D.indepRawLaw = D.recLaw := by
  -- Step 1: Split `D.rawPeriodLaw` into `(p01, p_o0, pRest, pOffRest)` by separating the 3 special indices!
  let isCore : Fin D.m ⊕ D.OffOrbit → Prop := fun u =>
    match u with
    | Sum.inl r => r.1 < 2
    | Sum.inr o => o = D.o0
  have ⟨hsplit_core, hrecomb_core⟩ := infinitePi_split_subtype (fun _ : Fin D.m ⊕ D.OffOrbit => rawSingleLaw) isCore
  -- Reindex `{u // isCore u} ≃ Fin 2 ⊕ Unit` and `{u // ¬ isCore u} ≃ {r // 2 ≤ r.1} ⊕ {o // o ≠ o0}`!
  let eCore : {u : Fin D.m ⊕ D.OffOrbit // isCore u} ≃ Fin 2 ⊕ Unit :=
    { toFun := fun u => match u.1, u.2 with
        | Sum.inl r, hr => Sum.inl ⟨r.1, hr⟩
        | Sum.inr _, _ => Sum.inr ()
      invFun := fun x => match x with
        | Sum.inl b => ⟨Sum.inl (D.fin2ToM b), b.isLt⟩
        | Sum.inr () => ⟨Sum.inr D.o0, rfl⟩
      left_inv := fun ⟨u, hu⟩ => by
        cases u with
        | inl r => apply Subtype.ext; exact congrArg Sum.inl (Fin.ext rfl)
        | inr o => apply Subtype.ext; exact congrArg Sum.inr hu.symm
      right_inv := fun x => by
        cases x with
        | inl b => exact congrArg Sum.inl (Fin.ext rfl)
        | inr u => cases u; rfl }
  let eRest : {u : Fin D.m ⊕ D.OffOrbit // ¬ isCore u} ≃ {r : Fin D.m // 2 ≤ r.1} ⊕ {o : D.OffOrbit // o ≠ D.o0} :=
    { toFun := fun u => match u.1, u.2 with
        | Sum.inl r, hr => Sum.inl ⟨r, by dsimp [isCore] at hr; omega⟩
        | Sum.inr o, ho => Sum.inr ⟨o, ho⟩
      invFun := fun x => match x with
        | Sum.inl r => ⟨Sum.inl r.1, by dsimp [isCore]; omega⟩
        | Sum.inr o => ⟨Sum.inr o.1, o.2⟩
      left_inv := fun ⟨u, hu⟩ => by cases u <;> rfl
      right_inv := fun x => by cases x <;> rfl }
  -- Construct the direct 4-way split of `rawPeriodLaw` into
  -- `((Fin 2 → ℤ → Sign) × (ℤ → Sign)) × (({r // 2 ≤ r.1} → ℤ → Sign) × ({o // o ≠ o0} → ℤ → Sign))`!
  let split4 : D.PeriodRaw →
      ((Fin 2 → ℤ → Sign) × (ℤ → Sign)) × (({r : Fin D.m // 2 ≤ r.1} → ℤ → Sign) × ({o : D.OffOrbit // o ≠ D.o0} → ℤ → Sign)) :=
    fun raw => ((fun b => raw (Sum.inl (D.fin2ToM b)), raw (Sum.inr D.o0)),
                (fun r => raw (Sum.inl r.1), fun o => raw (Sum.inr o.1)))
  let μ4 : Measure (((Fin 2 → ℤ → Sign) × (ℤ → Sign)) ×
      (({r : Fin D.m // 2 ≤ r.1} → ℤ → Sign) × ({o : D.OffOrbit // o ≠ D.o0} → ℤ → Sign))) :=
    ((Measure.infinitePi fun _ : Fin 2 => rawSingleLaw).prod rawSingleLaw).prod
      ((Measure.infinitePi fun _ : {r : Fin D.m // 2 ≤ r.1} => rawSingleLaw).prod
        (Measure.infinitePi fun _ : {o : D.OffOrbit // o ≠ D.o0} => rawSingleLaw))
  have hsplit4_mp : MeasurePreserving split4 D.rawPeriodLaw μ4 := by
    -- Build via `Measure.infinitePi_map_piCongrLeft` + `infinitePi_split_subtype` on `Sum.isLeft`!
    have hsum_mp : ∀ (A B : Type) (ν : Measure (ℤ → Sign)) [IsProbabilityMeasure ν],
        MeasurePreserving (fun f : A ⊕ B → ℤ → Sign => (fun a => f (Sum.inl a), fun b => f (Sum.inr b)))
          (Measure.infinitePi fun _ : A ⊕ B => ν)
          ((Measure.infinitePi fun _ : A => ν).prod (Measure.infinitePi fun _ : B => ν)) := by
      intro A B ν _
      have ⟨hs, _⟩ := infinitePi_split_subtype (fun _ : A ⊕ B => ν) (fun x : A ⊕ B => x.isLeft = true)
      let eL : {x : A ⊕ B // x.isLeft = true} ≃ A :=
        { toFun := fun ⟨x, hx⟩ => match x, hx with | Sum.inl a, _ => a
          invFun := fun a => ⟨Sum.inl a, rfl⟩
          left_inv := fun ⟨x, hx⟩ => by cases x <;> simp at hx ⊢
          right_inv := fun _ => rfl }
      let eR : {x : A ⊕ B // ¬ (x.isLeft = true)} ≃ B :=
        { toFun := fun ⟨x, hx⟩ => match x, hx with | Sum.inr b, _ => b
          invFun := fun b => ⟨Sum.inr b, by simp⟩
          left_inv := fun ⟨x, hx⟩ => by cases x <;> simp at hx ⊢
          right_inv := fun _ => rfl }
      have hL : MeasurePreserving (MeasurableEquiv.piCongrLeft (fun _ : A => ℤ → Sign) eL)
          (Measure.infinitePi fun _ : {x : A ⊕ B // x.isLeft = true} => ν) (Measure.infinitePi fun _ : A => ν) :=
        ⟨(MeasurableEquiv.piCongrLeft _ eL).measurable,
          Measure.infinitePi_map_piCongrLeft (μ := fun _ : A => ν) eL⟩
      have hR : MeasurePreserving (MeasurableEquiv.piCongrLeft (fun _ : B => ℤ → Sign) eR)
          (Measure.infinitePi fun _ : {x : A ⊕ B // ¬ (x.isLeft = true)} => ν) (Measure.infinitePi fun _ : B => ν) :=
        ⟨(MeasurableEquiv.piCongrLeft _ eR).measurable,
          Measure.infinitePi_map_piCongrLeft (μ := fun _ : B => ν) eR⟩
      have hcomp := (hL.prod hR).comp hs
      have hfun : (fun f : A ⊕ B → ℤ → Sign => (fun a => f (Sum.inl a), fun b => f (Sum.inr b))) =
          (Prod.map (MeasurableEquiv.piCongrLeft (fun _ : A => ℤ → Sign) eL)
            (MeasurableEquiv.piCongrLeft (fun _ : B => ℤ → Sign) eR)) ∘
          (fun u : A ⊕ B → ℤ → Sign => (fun i : {x : A ⊕ B // x.isLeft = true} => u i.1,
            fun i : {x : A ⊕ B // ¬ (x.isLeft = true)} => u i.1)) := by
        funext f; apply Prod.ext <;> funext x <;>
          simp [MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft, eL, eR]
      rw [hfun]; exact hcomp
    have hunit_mp : MeasurePreserving (fun f : Unit → ℤ → Sign => f ())
        (Measure.infinitePi fun _ : Unit => rawSingleLaw) rawSingleLaw :=
      measurePreserving_infinitePi_eval (fun _ : Unit => rawSingleLaw) ()
    have hC1 : MeasurePreserving (MeasurableEquiv.piCongrLeft (fun _ => ℤ → Sign) eCore)
        (Measure.infinitePi fun _ : {u // isCore u} => rawSingleLaw)
        (Measure.infinitePi fun _ : Fin 2 ⊕ Unit => rawSingleLaw) :=
      ⟨(MeasurableEquiv.piCongrLeft _ eCore).measurable,
        Measure.infinitePi_map_piCongrLeft (μ := fun _ : Fin 2 ⊕ Unit => rawSingleLaw) eCore⟩
    have hR1 : MeasurePreserving (MeasurableEquiv.piCongrLeft (fun _ => ℤ → Sign) eRest)
        (Measure.infinitePi fun _ : {u // ¬ isCore u} => rawSingleLaw)
        (Measure.infinitePi fun _ : {r : Fin D.m // 2 ≤ r.1} ⊕ {o : D.OffOrbit // o ≠ D.o0} => rawSingleLaw) :=
      ⟨(MeasurableEquiv.piCongrLeft _ eRest).measurable,
        Measure.infinitePi_map_piCongrLeft (μ := fun _ : {r : Fin D.m // 2 ≤ r.1} ⊕ {o : D.OffOrbit // o ≠ D.o0} => rawSingleLaw) eRest⟩
    have hC2 := ((MeasurePreserving.id _).prod hunit_mp).comp ((hsum_mp (Fin 2) Unit rawSingleLaw).comp hC1)
    have hR2 := (hsum_mp {r : Fin D.m // 2 ≤ r.1} {o : D.OffOrbit // o ≠ D.o0} rawSingleLaw).comp hR1
    have hall := (hC2.prod hR2).comp hsplit_core
    have hfun_eq : split4 =
        (Prod.map ((Prod.map id (fun f : Unit → ℤ → Sign => f ())) ∘
            (fun f : Fin 2 ⊕ Unit → ℤ → Sign => (fun a => f (Sum.inl a), fun b => f (Sum.inr b))) ∘
            (MeasurableEquiv.piCongrLeft (fun _ => ℤ → Sign) eCore))
          ((fun f : {r : Fin D.m // 2 ≤ r.1} ⊕ {o : D.OffOrbit // o ≠ D.o0} → ℤ → Sign =>
              (fun a => f (Sum.inl a), fun b => f (Sum.inr b))) ∘
            (MeasurableEquiv.piCongrLeft (fun _ => ℤ → Sign) eRest))) ∘
        (fun raw : D.PeriodRaw => (fun i : {u // isCore u} => raw i.1, fun i : {u // ¬ isCore u} => raw i.1)) := by
      funext raw
      apply Prod.ext
      · apply Prod.ext
        · funext b; simp [split4, MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft, eCore]
        · simp [split4, MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft, eCore]
      · apply Prod.ext
        · funext r; simp [split4, MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft, eRest]
        · funext o; simp [split4, MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft, eRest]
    rw [hfun_eq]; exact hall
  -- Step 2: Unpack `((Fin 2 → ℤ → Sign) × (ℤ → Sign))` from the block/bit source space:
  -- `Src := (∀ p : Fin 2 × ℕ+, (BlockIdx p.2 → Sign) × (ℕ → Sign)) × (Fin 2 × {n : ℤ // n ≤ 0} → Sign) × (ℕ+ → Sign)`!
  let Src := (∀ p : Fin 2 × ℕ+, (BlockIdx p.2 → Sign) × (ℕ → Sign)) ×
    (Fin 2 × {n : ℤ // n ≤ 0} → Sign) × (ℕ+ → Sign)
  let μSrc : Measure Src :=
    (Measure.infinitePi fun p : Fin 2 × ℕ+ => (blockLaw p.2).prod (fairProd ℕ)).prod
      ((fairProd (Fin 2 × {n : ℤ // n ≤ 0})).prod singleCenterLaw)
  let fromSrc : Src → (Fin 2 → ℤ → Sign) × (ℤ → Sign) := fun s =>
    (fun b z => if hz : 0 < z then
        let n : ℕ+ := ⟨z.toNat, by omega⟩
        (s.1 (b, blockOf n)).1 ⟨n, blockEnd_pred_lt n, blockOf_le n⟩
      else s.2.1 (b, ⟨z, not_lt.mp hz⟩),
     fun z => if hz : 0 < z then s.2.2 ⟨z.toNat, by omega⟩
      else (s.1 (nonposIntEquiv ⟨z, not_lt.mp hz⟩).1).2 (nonposIntEquiv ⟨z, not_lt.mp hz⟩).2)
  have hfromSrc_meas : Measurable fromSrc := by
    refine Measurable.prodMk (Measurable.of_eval fun b => Measurable.of_eval fun z => ?_)
      (Measurable.of_eval fun z => ?_)
    · by_cases hz : 0 < z
      · change Measurable (fun s : Src => if h : 0 < z then
            (s.1 (b, blockOf ⟨z.toNat, by omega⟩)).1 ⟨⟨z.toNat, by omega⟩, blockEnd_pred_lt _, blockOf_le _⟩
          else s.2.1 (b, ⟨z, not_lt.mp h⟩))
        simp only [hz, ↓reduceDIte]
        exact (measurable_pi_apply _).comp (measurable_fst.comp
          ((measurable_pi_apply (b, blockOf ⟨z.toNat, by omega⟩)).comp measurable_fst))
      · change Measurable (fun s : Src => if h : 0 < z then _ else s.2.1 (b, ⟨z, not_lt.mp h⟩))
        simp only [hz, ↓reduceDIte]
        exact (measurable_pi_apply (b, (⟨z, not_lt.mp hz⟩ : {n : ℤ // n ≤ 0}))).comp (measurable_fst.comp measurable_snd)
    · by_cases hz : 0 < z
      · change Measurable (fun s : Src => if h : 0 < z then s.2.2 ⟨z.toNat, by omega⟩ else _)
        simp only [hz, ↓reduceDIte]
        exact (measurable_pi_apply (⟨z.toNat, by omega⟩ : ℕ+)).comp (measurable_snd.comp measurable_snd)
      · change Measurable (fun s : Src => if h : 0 < z then _ else
            (s.1 (nonposIntEquiv ⟨z, not_lt.mp h⟩).1).2 (nonposIntEquiv ⟨z, not_lt.mp h⟩).2)
        simp only [hz, ↓reduceDIte]
        exact (measurable_pi_apply (nonposIntEquiv ⟨z, not_lt.mp hz⟩).2).comp (measurable_snd.comp
          ((measurable_pi_apply (nonposIntEquiv ⟨z, not_lt.mp hz⟩).1).comp measurable_fst))
  have hfromSrc_mp : MeasurePreserving fromSrc μSrc
      ((Measure.infinitePi fun _ : Fin 2 => rawSingleLaw).prod rawSingleLaw) := by
    -- Show `fromSrc` pushes `μSrc` to `(Measure.infinitePi fun _ : Fin 2 => rawSingleLaw).prod rawSingleLaw`!
    -- Build via two-sided inverse `toSrc` on `(Fin 2 → (ℕ+ → Sign) × ({n // n ≤ 0} → Sign)) × ((ℕ+ → Sign) × ({n // n ≤ 0} → Sign))`!
    let Mid := (Fin 2 → (ℕ+ → Sign) × ({n : ℤ // n ≤ 0} → Sign)) × ((ℕ+ → Sign) × ({n : ℤ // n ≤ 0} → Sign))
    let μMid : Measure Mid :=
      (Measure.infinitePi fun _ : Fin 2 => singleCenterLaw.prod (fairProd {n : ℤ // n ≤ 0})).prod
        (singleCenterLaw.prod (fairProd {n : ℤ // n ≤ 0}))
    let midToZ : Mid → (Fin 2 → ℤ → Sign) × (ℤ → Sign) :=
      Prod.map (fun f b => combZ (f b)) combZ
    have hmidToZ_mp : MeasurePreserving midToZ μMid
        ((Measure.infinitePi fun _ : Fin 2 => rawSingleLaw).prod rawSingleLaw) :=
      (infinitePi_map_pi_fun (fun _ : Fin 2 => singleCenterLaw.prod (fairProd {n : ℤ // n ≤ 0}))
        (fun _ => rawSingleLaw) (fun _ => combZ) (fun _ => ⟨measurable_combZ, rfl⟩)).prod
        ⟨measurable_combZ, rfl⟩
    let srcToMid : Src → Mid := fun s =>
      (fun b => (assembleBlocks (fun j => (s.1 (b, j)).1), fun n => s.2.1 (b, n)),
       (s.2.2, fun n => (s.1 (nonposIntEquiv n).1).2 (nonposIntEquiv n).2))
    have hsrcToMid_comp : midToZ ∘ srcToMid = fromSrc := by
      funext s
      apply Prod.ext
      · funext b z
        simp only [Function.comp_apply, midToZ, srcToMid, Prod.map_apply, combZ, fromSrc, assembleBlocks]
      · funext z
        simp only [Function.comp_apply, midToZ, srcToMid, Prod.map_apply, combZ, fromSrc]
    -- Show `MeasurePreserving srcToMid μSrc μMid`!
    -- Factor `μSrc` into:
    -- 1. `W : ∀ p : Fin 2 × ℕ+, BlockIdx p.2 → Sign` (`infinitePi blockLaw`)
    -- 2. `B : Fin 2 × ℕ+ → ℕ → Sign` (`infinitePi (fairProd ℕ)`)
    -- 3. `q01 : Fin 2 × {n // n ≤ 0} → Sign` (`fairProd`)
    -- 4. `pOff0Pos : ℕ+ → Sign` (`singleCenterLaw`)
    have hsrcToMid_mp : MeasurePreserving srcToMid μSrc μMid := by
      -- Unzip `s.1` into `(W, B)`!
      let unzipWB : (∀ p : Fin 2 × ℕ+, (BlockIdx p.2 → Sign) × (ℕ → Sign)) →
          (∀ p : Fin 2 × ℕ+, BlockIdx p.2 → Sign) × (Fin 2 × ℕ+ → ℕ → Sign) :=
        fun x => (fun p => (x p).1, fun p => (x p).2)
      let zipWB : (∀ p : Fin 2 × ℕ+, BlockIdx p.2 → Sign) × (Fin 2 × ℕ+ → ℕ → Sign) →
          (∀ p : Fin 2 × ℕ+, (BlockIdx p.2 → Sign) × (ℕ → Sign)) :=
        fun wb p => (wb.1 p, wb.2 p)
      have hzipWB_meas : Measurable zipWB :=
        Measurable.of_eval fun p => ((measurable_pi_apply p).comp measurable_fst).prodMk
          ((measurable_pi_apply p).comp measurable_snd)
      have hunzipWB_meas : Measurable unzipWB :=
        (Measurable.of_eval fun p => measurable_fst.comp (measurable_pi_apply p)).prodMk
          (Measurable.of_eval fun p => measurable_snd.comp (measurable_pi_apply p))
      have hzipWB_map : Measure.map zipWB
          ((Measure.infinitePi fun p : Fin 2 × ℕ+ => blockLaw p.2).prod
            (Measure.infinitePi fun _ : Fin 2 × ℕ+ => fairProd ℕ)) =
          Measure.infinitePi (fun p : Fin 2 × ℕ+ => (blockLaw p.2).prod (fairProd ℕ)) := by
        have : IsProbabilityMeasure (Measure.map zipWB
            ((Measure.infinitePi fun p : Fin 2 × ℕ+ => blockLaw p.2).prod
              (Measure.infinitePi fun _ : Fin 2 × ℕ+ => fairProd ℕ))) := by
          constructor
          rw [Measure.map_apply hzipWB_meas MeasurableSet.univ, Set.preimage_univ, measure_univ]
        refine Measure.eq_infinitePi_generateFrom
          (μ := fun p : Fin 2 × ℕ+ => (blockLaw p.2).prod (fairProd ℕ))
          (C := fun p : Fin 2 × ℕ+ => Set.image2 (fun U V => U ×ˢ V)
            {s : Set (BlockIdx p.2 → Sign) | MeasurableSet s} {t : Set (ℕ → Sign) | MeasurableSet t})
          (fun _ => generateFrom_prod) (fun _ => isPiSystem_prod) ?_
        intro s t ht
        have hex : ∀ p : s, ∃ (U : Set (BlockIdx p.1.2 → Sign)) (V : Set (ℕ → Sign)),
            MeasurableSet U ∧ MeasurableSet V ∧ U ×ˢ V = t p.1 := fun p => by
          rcases ht p.1 p.2 with ⟨U, hU, V, hV, hUV⟩; exact ⟨U, V, hU, hV, hUV⟩
        choose U V hU hV hUV using hex
        have hmeas_pi : MeasurableSet (Set.pi (s : Set (Fin 2 × ℕ+)) t) :=
          MeasurableSet.pi s.countable_toSet fun p hp => by
            rw [← hUV ⟨p, hp⟩]; exact (hU ⟨p, hp⟩).prod (hV ⟨p, hp⟩)
        rw [Measure.map_apply hzipWB_meas hmeas_pi]
        let SA : Set (∀ p : Fin 2 × ℕ+, BlockIdx p.2 → Sign) :=
          Set.pi (s : Set (Fin 2 × ℕ+)) (fun p => if hp : p ∈ s then U ⟨p, hp⟩ else Set.univ)
        let SB : Set (Fin 2 × ℕ+ → ℕ → Sign) :=
          Set.pi (s : Set (Fin 2 × ℕ+)) (fun p => if hp : p ∈ s then V ⟨p, hp⟩ else Set.univ)
        have hpre : zipWB ⁻¹' Set.pi (s : Set (Fin 2 × ℕ+)) t = SA ×ˢ SB := by
          ext ⟨w, b⟩
          simp only [Set.mem_preimage, Set.mem_pi, Finset.mem_coe, Set.mem_prod, SA, SB, zipWB]
          constructor
          · intro h
            exact ⟨fun p hp => by have := h p hp; rw [← hUV ⟨p, hp⟩] at this; simpa [hp] using this.1,
                   fun p hp => by have := h p hp; rw [← hUV ⟨p, hp⟩] at this; simpa [hp] using this.2⟩
          · rintro ⟨hw, hb⟩ p hp
            rw [← hUV ⟨p, hp⟩]
            exact ⟨by simpa [hp] using hw p hp, by simpa [hp] using hb p hp⟩
        rw [hpre, Measure.prod_prod,
          Measure.infinitePi_pi (μ := fun p : Fin 2 × ℕ+ => blockLaw p.2)
            (fun p hp => by simp only [hp, ↓reduceDIte]; exact hU ⟨p, hp⟩),
          Measure.infinitePi_pi (μ := fun _ : Fin 2 × ℕ+ => fairProd ℕ)
            (fun p hp => by simp only [hp, ↓reduceDIte]; exact hV ⟨p, hp⟩),
          ← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun p hp => ?_
        simp only [hp, ↓reduceDIte]
        rw [← hUV ⟨p, hp⟩, Measure.prod_prod]
      have hunzipWB_mp : MeasurePreserving unzipWB
          (Measure.infinitePi fun p : Fin 2 × ℕ+ => (blockLaw p.2).prod (fairProd ℕ))
          ((Measure.infinitePi fun p : Fin 2 × ℕ+ => blockLaw p.2).prod
            (Measure.infinitePi fun _ : Fin 2 × ℕ+ => fairProd ℕ)) := by
        refine ⟨hunzipWB_meas, ?_⟩
        rw [← hzipWB_map, Measure.map_map hunzipWB_meas hzipWB_meas]
        have hid : unzipWB ∘ zipWB = id := by funext ⟨w, b⟩; rfl
        rw [hid, Measure.map_id]
      -- Next:
      -- `W ↦ fun b => assembleBlocks (fun j => W (b, j))` pushes `infinitePi blockLaw` to `infinitePi singleCenterLaw`!
      have hW_mp : MeasurePreserving
          (fun (W : ∀ p : Fin 2 × ℕ+, BlockIdx p.2 → Sign) (b : Fin 2) => assembleBlocks (fun j => W (b, j)))
          (Measure.infinitePi fun p : Fin 2 × ℕ+ => blockLaw p.2)
          (Measure.infinitePi fun _ : Fin 2 => singleCenterLaw) := by
        have hcurryW : Measure.map (fun (W : ∀ p : Fin 2 × ℕ+, BlockIdx p.2 → Sign) (b : Fin 2) (j : ℕ+) => W (b, j))
            (Measure.infinitePi fun p : Fin 2 × ℕ+ => blockLaw p.2) =
            Measure.infinitePi (fun _ : Fin 2 => Measure.infinitePi blockLaw) := by
          have hmeasC : Measurable (fun (W : ∀ p : Fin 2 × ℕ+, BlockIdx p.2 → Sign) (b : Fin 2) (j : ℕ+) => W (b, j)) :=
            Measurable.of_eval fun b => Measurable.of_eval fun j => measurable_pi_apply (b, j)
          have : IsProbabilityMeasure (Measure.map (fun (W : ∀ p : Fin 2 × ℕ+, BlockIdx p.2 → Sign) (b : Fin 2) (j : ℕ+) => W (b, j))
              (Measure.infinitePi fun p : Fin 2 × ℕ+ => blockLaw p.2)) := by
            constructor
            rw [Measure.map_apply hmeasC MeasurableSet.univ, Set.preimage_univ, measure_univ]
          refine Measure.eq_infinitePi_generateFrom (μ := fun _ : Fin 2 => Measure.infinitePi blockLaw)
            (C := fun _ : Fin 2 => {S | ∃ (K : Finset ℕ+) (t : ∀ j : ℕ+, Set (BlockIdx j → Sign)),
              (∀ j ∈ K, MeasurableSet (t j)) ∧ S = Set.pi (K : Set ℕ+) t}) ?_ ?_ ?_
          · intro _
            apply le_antisymm
            · refine MeasurableSpace.generateFrom_le fun S hS => ?_
              rcases hS with ⟨K, t, ht, rfl⟩; exact MeasurableSet.pi K.countable_toSet ht
            · refine iSup_le fun j => ?_
              rintro S ⟨t, ht, rfl⟩
              refine MeasurableSpace.measurableSet_generateFrom
                ⟨{j}, fun j' => if h : j' = j then h ▸ t else Set.univ,
                  fun j' hj' => by
                    have hjj : j' = j := Finset.mem_singleton.mp hj'
                    subst hjj; simpa using ht, ?_⟩
              ext g; simp
          · intro _
            rintro _ ⟨K₁, t₁, ht₁, rfl⟩ _ ⟨K₂, t₂, ht₂, rfl⟩ _
            refine ⟨K₁ ∪ K₂, fun j => (if j ∈ K₁ then t₁ j else Set.univ) ∩ (if j ∈ K₂ then t₂ j else Set.univ),
              fun j _ => MeasurableSet.inter (by split_ifs with h <;> [exact ht₁ j h; exact MeasurableSet.univ])
                (by split_ifs with h <;> [exact ht₂ j h; exact MeasurableSet.univ]), ?_⟩
            ext g
            simp only [Set.mem_inter_iff, Set.mem_pi, Finset.mem_coe, Finset.mem_union]
            constructor
            · rintro ⟨h1, h2⟩ j (hj | hj)
              · exact ⟨by simp [hj, h1 j hj], by split_ifs with h <;> [exact h2 j h; trivial]⟩
              · exact ⟨by split_ifs with h <;> [exact h1 j h; trivial], by simp [hj, h2 j hj]⟩
            · intro h
              exact ⟨fun j hj => by simpa [hj] using (h j (Or.inl hj)).1,
                     fun j hj => by simpa [hj] using (h j (Or.inr hj)).2⟩
          · intro s t ht
            choose Kj tj htj hteq using fun b : s => ht b.1 b.2
            have hmeas_pi : MeasurableSet (Set.pi (s : Set (Fin 2)) t) := by
              refine MeasurableSet.pi s.countable_toSet fun b hb => ?_
              rw [hteq ⟨b, hb⟩]; exact MeasurableSet.pi (Kj ⟨b, hb⟩).countable_toSet (htj ⟨b, hb⟩)
            rw [Measure.map_apply hmeasC hmeas_pi]
            let M : Finset (Fin 2 × ℕ+) := s.attach.biUnion fun b => (Kj b).image fun j => (b.1, j)
            let u (p : Fin 2 × ℕ+) : Set (BlockIdx p.2 → Sign) :=
              if hp : p.1 ∈ s then tj ⟨p.1, hp⟩ p.2 else Set.univ
            have hpre : (fun (W : ∀ p : Fin 2 × ℕ+, BlockIdx p.2 → Sign) b j => W (b, j)) ⁻¹'
                Set.pi (s : Set (Fin 2)) t = Set.pi (M : Set (Fin 2 × ℕ+)) u := by
              ext W
              simp only [Set.mem_preimage, Set.mem_pi, Finset.mem_coe, M, Finset.mem_biUnion,
                Finset.mem_attach, true_and, Finset.mem_image, u]
              constructor
              · rintro hW ⟨b, j⟩ ⟨⟨b', hb'⟩, j', hj', hpair⟩
                rcases Prod.mk.inj hpair with ⟨rfl, rfl⟩
                simp only [hb', ↓reduceDIte]
                have := hW b' hb'; rw [hteq ⟨b', hb'⟩] at this; exact this j' hj'
              · intro hW b hb
                rw [hteq ⟨b, hb⟩]
                intro j hj
                have := hW (b, j) ⟨⟨b, hb⟩, j, hj, rfl⟩
                simpa [hb] using this
            rw [hpre, Measure.infinitePi_pi (μ := fun p : Fin 2 × ℕ+ => blockLaw p.2) (fun p hp => by
              dsimp [u]; split_ifs with hps
              · rcases Finset.mem_biUnion.mp hp with ⟨⟨b', hb'⟩, _, hpimg⟩
                rcases Finset.mem_image.mp hpimg with ⟨j', hj', hpair⟩
                rcases p with ⟨pb, pj⟩; rcases Prod.mk.inj hpair with ⟨rfl, rfl⟩
                exact htj ⟨b', hb'⟩ j' hj'
              · exact MeasurableSet.univ)]
            have hdisj : ∀ b₁ ∈ s.attach, ∀ b₂ ∈ s.attach, b₁ ≠ b₂ →
                Disjoint ((Kj b₁).image fun j => (b₁.1, j)) ((Kj b₂).image fun j => (b₂.1, j)) := by
              intro b₁ _ b₂ _ hne
              rw [Finset.disjoint_left]; intro p hp1 hp2
              rcases Finset.mem_image.mp hp1 with ⟨j₁, _, rfl⟩
              rcases Finset.mem_image.mp hp2 with ⟨j₂, _, hpair⟩
              exact hne (Subtype.ext (congrArg Prod.fst hpair).symm)
            rw [Finset.prod_biUnion hdisj, ← Finset.prod_attach s]
            refine Finset.prod_congr rfl fun ⟨b, hb⟩ _ => ?_
            rw [hteq ⟨b, hb⟩, Measure.infinitePi_pi (μ := blockLaw) (htj ⟨b, hb⟩),
              Finset.prod_image (fun _ _ _ _ heq => congrArg Prod.snd heq)]
            refine Finset.prod_congr rfl fun j _ => by simp [u, hb]
        have hass := infinitePi_map_pi_fun (I := Fin 2)
          (fun _ => Measure.infinitePi blockLaw) (fun _ => singleCenterLaw)
          (fun _ => assembleBlocks) (fun _ => ⟨measurable_assembleBlocks, rfl⟩)
        exact hass.comp ⟨Measurable.of_eval fun b => Measurable.of_eval fun j => measurable_pi_apply (b, j), hcurryW⟩
      -- `B ↦ fun n => B (nonposIntEquiv n).1 (nonposIntEquiv n).2` pushes `infinitePi (fairProd ℕ)` to `fairProd {n // n ≤ 0}`!
      have hB_mp : MeasurePreserving
          (fun (B : Fin 2 × ℕ+ → ℕ → Sign) (n : {n : ℤ // n ≤ 0}) => B (nonposIntEquiv n).1 (nonposIntEquiv n).2)
          (Measure.infinitePi fun _ : Fin 2 × ℕ+ => fairProd ℕ) (fairProd {n : ℤ // n ≤ 0}) := by
        have hcurryB : Measure.map (fun (f : (Fin 2 × ℕ+) × ℕ → Sign) p k => f (p, k))
            (fairProd ((Fin 2 × ℕ+) × ℕ)) = Measure.infinitePi (fun _ : Fin 2 × ℕ+ => fairProd ℕ) :=
          infinitePi_map_curry fairCoin
        have hmeas_cB : Measurable (fun (f : (Fin 2 × ℕ+) × ℕ → Sign) p k => f (p, k)) :=
          Measurable.of_eval fun p => Measurable.of_eval fun k => measurable_pi_apply (p, k)
        have hmeas_unB : Measurable (fun (B : Fin 2 × ℕ+ → ℕ → Sign) (n : {n : ℤ // n ≤ 0}) =>
            B (nonposIntEquiv n).1 (nonposIntEquiv n).2) :=
          Measurable.of_eval fun n => (measurable_pi_apply (nonposIntEquiv n).2).comp
            (measurable_pi_apply (nonposIntEquiv n).1)
        refine ⟨hmeas_unB, ?_⟩
        rw [← hcurryB, Measure.map_map hmeas_unB hmeas_cB]
        have hfun : (fun (B : Fin 2 × ℕ+ → ℕ → Sign) (n : {n : ℤ // n ≤ 0}) =>
              B (nonposIntEquiv n).1 (nonposIntEquiv n).2) ∘
            (fun (f : (Fin 2 × ℕ+) × ℕ → Sign) p k => f (p, k)) =
            MeasurableEquiv.piCongrLeft (fun _ : {n : ℤ // n ≤ 0} => Sign) nonposIntEquiv.symm := by
          funext f n
          simp [MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft]
        rw [hfun]
        exact Measure.infinitePi_map_piCongrLeft (μ := fun _ : {n : ℤ // n ≤ 0} => fairCoin) nonposIntEquiv.symm
      -- `q01 ↦ fun b n => q01 (b, n)` pushes `fairProd (Fin 2 × {n // n ≤ 0})` to `infinitePi (fairProd {n // n ≤ 0})`!
      have hq01_mp : MeasurePreserving (fun (q01 : Fin 2 × {n : ℤ // n ≤ 0} → Sign) b n => q01 (b, n))
          (fairProd (Fin 2 × {n : ℤ // n ≤ 0}))
          (Measure.infinitePi fun _ : Fin 2 => fairProd {n : ℤ // n ≤ 0}) :=
        ⟨Measurable.of_eval fun b => Measurable.of_eval fun n => measurable_pi_apply (b, n),
          infinitePi_map_curry fairCoin⟩
      -- Swap + zip `(W, B), (q01, pOff0Pos)` → `((W, q01), (pOff0Pos, B))`!
      let rearr : ((∀ p : Fin 2 × ℕ+, BlockIdx p.2 → Sign) × (Fin 2 × ℕ+ → ℕ → Sign)) ×
          ((Fin 2 × {n : ℤ // n ≤ 0} → Sign) × (ℕ+ → Sign)) →
          ((∀ p : Fin 2 × ℕ+, BlockIdx p.2 → Sign) × (Fin 2 × {n : ℤ // n ≤ 0} → Sign)) ×
          ((ℕ+ → Sign) × (Fin 2 × ℕ+ → ℕ → Sign)) :=
        fun x => ((x.1.1, x.2.1), (x.2.2, x.1.2))
      have hrearr_mp : MeasurePreserving rearr
          (((Measure.infinitePi fun p : Fin 2 × ℕ+ => blockLaw p.2).prod
            (Measure.infinitePi fun _ : Fin 2 × ℕ+ => fairProd ℕ)).prod
            ((fairProd (Fin 2 × {n : ℤ // n ≤ 0})).prod singleCenterLaw))
          (((Measure.infinitePi fun p : Fin 2 × ℕ+ => blockLaw p.2).prod
            (fairProd (Fin 2 × {n : ℤ // n ≤ 0}))).prod
            (singleCenterLaw.prod (Measure.infinitePi fun _ : Fin 2 × ℕ+ => fairProd ℕ))) := by
        let α := Measure.infinitePi fun p : Fin 2 × ℕ+ => blockLaw p.2
        let β := Measure.infinitePi fun _ : Fin 2 × ℕ+ => fairProd ℕ
        let γ := fairProd (Fin 2 × {n : ℤ // n ≤ 0})
        let δ := singleCenterLaw
        have h1 := mp_prod_assoc α β (γ.prod δ)
        have h2 := (MeasurePreserving.id α).prod ((MeasurePreserving.id β).prod (mp_prod_swap γ δ))
        have h3 := (MeasurePreserving.id α).prod (mp_prod_assoc_symm β δ γ)
        have h4 := (MeasurePreserving.id α).prod (mp_prod_swap (β.prod δ) γ)
        have h5 := (MeasurePreserving.id α).prod ((MeasurePreserving.id γ).prod (mp_prod_swap β δ))
        have h6 := mp_prod_assoc_symm α γ (δ.prod β)
        have hcomp := h6.comp (h5.comp (h4.comp (h3.comp (h2.comp h1))))
        have heq : rearr =
            (fun p => ((p.1, p.2.1), p.2.2)) ∘
            (Prod.map id (Prod.map id Prod.swap)) ∘
            (Prod.map id Prod.swap) ∘
            (Prod.map id (fun p => ((p.1, p.2.1), p.2.2))) ∘
            (Prod.map id (Prod.map id Prod.swap)) ∘
            (fun p => (p.1.1, (p.1.2, p.2))) := by
          funext ⟨⟨w, b⟩, ⟨q, p⟩⟩; rfl
        rw [heq]; exact hcomp
      have hzip01 : MeasurePreserving
          (fun fg : (Fin 2 → ℕ+ → Sign) × (Fin 2 → {n : ℤ // n ≤ 0} → Sign) => fun b => (fg.1 b, fg.2 b))
          ((Measure.infinitePi fun _ : Fin 2 => singleCenterLaw).prod
            (Measure.infinitePi fun _ : Fin 2 => fairProd {n : ℤ // n ≤ 0}))
          (Measure.infinitePi fun _ : Fin 2 => singleCenterLaw.prod (fairProd {n : ℤ // n ≤ 0})) :=
        ⟨Measurable.of_eval fun b => ((measurable_pi_apply b).comp measurable_fst).prodMk
            ((measurable_pi_apply b).comp measurable_snd),
          infinitePi_prod_map_zip singleCenterLaw (fairProd {n : ℤ // n ≤ 0})⟩
      have hleft := hzip01.comp (hW_mp.prod hq01_mp)
      have hright := (MeasurePreserving.id singleCenterLaw).prod hB_mp
      have hall := (hleft.prod hright).comp (hrearr_mp.comp (hunzipWB_mp.prod (MeasurePreserving.id _)))
      have hfun : srcToMid =
          (Prod.map ((fun fg b => (fg.1 b, fg.2 b)) ∘
              Prod.map (fun (W : ∀ p : Fin 2 × ℕ+, BlockIdx p.2 → Sign) (b : Fin 2) => assembleBlocks (fun j => W (b, j)))
                (fun (q01 : Fin 2 × {n : ℤ // n ≤ 0} → Sign) b n => q01 (b, n)))
            (Prod.map id (fun (B : Fin 2 × ℕ+ → ℕ → Sign) (n : {n : ℤ // n ≤ 0}) => B (nonposIntEquiv n).1 (nonposIntEquiv n).2))) ∘
          rearr ∘ Prod.map unzipWB id := by
        funext ⟨wb, q, p⟩; rfl
      rw [hfun]; exact hall
    rw [← hsrcToMid_comp]
    exact hmidToZ_mp.comp hsrcToMid_mp
  -- Recombine `μ4` back into `D.PeriodRaw` via two-sided inverse `recomb4`:
  let recomb4 : ((Fin 2 → ℤ → Sign) × (ℤ → Sign)) ×
      (({r : Fin D.m // 2 ≤ r.1} → ℤ → Sign) × ({o : D.OffOrbit // o ≠ D.o0} → ℤ → Sign)) → D.PeriodRaw :=
    fun p u => match u with
      | Sum.inl r => if hr : r.1 < 2 then p.1.1 ⟨r.1, hr⟩ else p.2.1 ⟨r, by omega⟩
      | Sum.inr o => if ho : o = D.o0 then p.1.2 else p.2.2 ⟨o, ho⟩
  have hrecomb4_meas : Measurable recomb4 := by
    refine Measurable.of_eval fun u => ?_
    cases u with
    | inl r =>
      dsimp [recomb4]; split_ifs with hr
      · exact (measurable_pi_apply (⟨r.1, hr⟩ : Fin 2)).comp (measurable_fst.comp measurable_fst)
      · exact (measurable_pi_apply (⟨r, by omega⟩ : {r : Fin D.m // 2 ≤ r.1})).comp (measurable_fst.comp measurable_snd)
    | inr o =>
      dsimp [recomb4]; split_ifs with ho
      · exact measurable_snd.comp measurable_fst
      · exact (measurable_pi_apply (⟨o, ho⟩ : {o : D.OffOrbit // o ≠ D.o0})).comp (measurable_snd.comp measurable_snd)
  have hrecomb4_split4 : ∀ raw : D.PeriodRaw, recomb4 (split4 raw) = raw := by
    intro raw; funext u
    cases u with
    | inl r =>
      by_cases hr : r.1 < 2
      · simp only [recomb4, split4, hr, ↓reduceDIte]
        rfl
      · simp only [recomb4, split4, hr, ↓reduceDIte]
    | inr o =>
      by_cases ho : o = D.o0
      · subst ho; simp only [recomb4, split4, ↓reduceDIte]
      · simp only [recomb4, split4, ho, ↓reduceDIte]
  have hrecomb4_mp : MeasurePreserving recomb4 μ4 D.rawPeriodLaw := by
    refine ⟨hrecomb4_meas, ?_⟩
    rw [← hsplit4_mp.map_eq, Measure.map_map hrecomb4_meas hsplit4_mp.measurable]
    have hid : recomb4 ∘ split4 = id := funext hrecomb4_split4
    rw [hid, Measure.map_id]
  let μRest4 := (Measure.infinitePi fun _ : {r : Fin D.m // 2 ≤ r.1} => rawSingleLaw).prod
    (Measure.infinitePi fun _ : {o : D.OffOrbit // o ≠ D.o0} => rawSingleLaw)
  have hsrcToRaw_mp : MeasurePreserving (recomb4 ∘ Prod.map fromSrc id) (μSrc.prod μRest4) D.rawPeriodLaw :=
    hrecomb4_mp.comp (hfromSrc_mp.prod (MeasurePreserving.id μRest4))
  -- PART 1 of `periodRecode_spec`: `∀ᵐ raw ∂D.rawPeriodLaw, D.periodUnrecode (D.periodRecode raw) = raw`!
  constructor
  · have hmeas_eq : MeasurableSet {raw : D.PeriodRaw | D.periodUnrecode (D.periodRecode raw) = raw} := by
      have heq : {raw : D.PeriodRaw | D.periodUnrecode (D.periodRecode raw) = raw} =
          ⋂ (u : Fin D.m ⊕ D.OffOrbit) (z : ℤ),
            {raw : D.PeriodRaw | D.periodUnrecode (D.periodRecode raw) u z = raw u z} := by
        ext raw; simp [funext_iff]
      rw [heq]
      refine MeasurableSet.iInter fun u => MeasurableSet.iInter fun z => ?_
      exact measurableSet_eq_fun
        ((measurable_pi_apply z).comp ((measurable_pi_apply u).comp (D.measurable_periodUnrecode.comp D.measurable_periodRecode)))
        ((measurable_pi_apply z).comp (measurable_pi_apply u))
    rw [← hsrcToRaw_mp.map_eq, ae_map_iff hsrcToRaw_mp.measurable.aemeasurable hmeas_eq]
    -- On `μSrc.prod μRest4`, for EVERY `p : Fin 2 × ℕ+`:
    -- (a) `realToBits (bitsToReal (s.1 p).2) = (s.1 p).2` a.e.
    -- (b) `blockUnrecode p.2 (blockRecode p.2 ((s.1 p).1, bitsToReal (s.1 p).2)) = ((s.1 p).1, bitsToReal (s.1 p).2)` a.e.!
    have hae_all : ∀ᵐ x ∂(μSrc.prod μRest4), ∀ p : Fin 2 × ℕ+,
        realToBits (bitsToReal (x.1.1 p).2) = (x.1.1 p).2 ∧
        blockUnrecode p.2 (blockRecode p.2 ((x.1.1 p).1, bitsToReal (x.1.1 p).2)) =
          ((x.1.1 p).1, bitsToReal (x.1.1 p).2) := by
      rw [ae_all_iff]
      intro p
      have heval : MeasurePreserving (fun x : Src × _ => x.1.1 p) (μSrc.prod μRest4)
          ((blockLaw p.2).prod (fairProd ℕ)) :=
        (measurePreserving_infinitePi_eval (fun q : Fin 2 × ℕ+ => (blockLaw q.2).prod (fairProd ℕ)) p).comp
          (measurePreserving_fst.comp measurePreserving_fst)
      have ha1 : ∀ᵐ wb ∂((blockLaw p.2).prod (fairProd ℕ)), realToBits (bitsToReal wb.2) = wb.2 :=
        Measure.quasiMeasurePreserving_snd.ae bitsToReal_realToBits_iso.2.2.1
      have hmap_wu : MeasurePreserving (Prod.map id bitsToReal)
          ((blockLaw p.2).prod (fairProd ℕ)) ((blockLaw p.2).prod unitMeasure) :=
        (MeasurePreserving.id (blockLaw p.2)).prod bitsToReal_realToBits_iso.1
      have ha2 : ∀ᵐ wb ∂((blockLaw p.2).prod (fairProd ℕ)),
          blockUnrecode p.2 (blockRecode p.2 (wb.1, bitsToReal wb.2)) = (wb.1, bitsToReal wb.2) :=
        hmap_wu.quasiMeasurePreserving.ae (blockRecode_blockUnrecode_iso p.2).2.2.1
      exact heval.quasiMeasurePreserving.ae (ha1.and ha2)
    filter_upwards [hae_all] with ⟨s, rest⟩ hgood
    dsimp only at hgood
    change D.periodUnrecode (D.periodRecode (recomb4 (fromSrc s, rest))) = recomb4 (fromSrc s, rest)
    funext u z
    cases u with
    | inl r =>
      by_cases hr : r.1 < 2
      · simp [periodUnrecode, periodRecode, recomb4, fin2ToM, hr]
      · simp [periodUnrecode, periodRecode, recomb4, hr]
    | inr o =>
      by_cases ho : o = D.o0
      · subst ho
        by_cases hz : 0 < z
        · simp only [periodUnrecode, periodRecode, recomb4, ↓reduceDIte, hz, fromSrc]
          have hpos : 0 < (z.toNat : ℤ) := by omega
          change (if h : 0 < (z.toNat : ℤ) then s.2.2 ⟨(z.toNat : ℤ).toNat, by omega⟩ else _) = s.2.2 ⟨z.toNat, by omega⟩
          simp only [hpos, ↓reduceDIte]
          exact congrArg s.2.2 (PNat.eq (Int.toNat_natCast z.toNat))
        · set raw0 := recomb4 (fromSrc s, rest)
          set pk := nonposIntEquiv ⟨z, not_lt.mp hz⟩
          have hnonpos : ∀ k : ℕ, ¬(0 < (nonposIntEquiv.symm (pk.1, k)).1) := fun k =>
            not_lt.mpr (nonposIntEquiv.symm (pk.1, k)).2
          have hbits_eq : (fun k => raw0 (Sum.inr D.o0) (nonposIntEquiv.symm (pk.1, k)).1) = (s.1 pk.1).2 := by
            funext k
            simp only [raw0, recomb4, ↓reduceDIte, fromSrc, hnonpos k]
            have hinv : nonposIntEquiv ⟨(nonposIntEquiv.symm (pk.1, k)).1,
                not_lt.mp (hnonpos k)⟩ = (pk.1, k) := by
              convert Equiv.apply_symm_apply nonposIntEquiv (pk.1, k)
            rw [hinv]
          have hW_eq : (fun idx : BlockIdx pk.1.2 => raw0 (Sum.inl (D.fin2ToM pk.1.1)) (idx.1 : ℤ)) = (s.1 pk.1).1 := by
            funext idx
            have h1 : (D.fin2ToM pk.1.1).1 < 2 := pk.1.1.isLt
            have h2 : (⟨(D.fin2ToM pk.1.1).1, h1⟩ : Fin 2) = pk.1.1 := Fin.ext rfl
            simp only [raw0, recomb4, h1, ↓reduceDIte, h2, fromSrc]
            have hpos : 0 < (idx.1 : ℤ) := by exact_mod_cast idx.1.pos
            simp only [hpos, ↓reduceDIte]
            have hn_eq : (⟨(idx.1 : ℤ).toNat, by omega⟩ : ℕ+) = idx.1 := PNat.eq (by simp)
            have hblk : blockOf (⟨(idx.1 : ℤ).toNat, by omega⟩ : ℕ+) = pk.1.2 := by
              rw [hn_eq]; exact blockOf_eq_of_mem idx.2.1 idx.2.2
            have haux : ∀ (j' : ℕ+) (h : j' = pk.1.2) (idx' : BlockIdx j') (hval : idx'.1 = idx.1),
                (s.1 (pk.1.1, j')).1 idx' = (s.1 pk.1).1 idx := by
              rintro _ rfl idx' hval
              rw [Subtype.ext hval]
            exact haux _ hblk _ hn_eq
          change (D.periodUnrecode (D.periodRecode raw0)) (Sum.inr D.o0) z = raw0 (Sum.inr D.o0) z
          unfold periodUnrecode periodRecode
          simp only [↓reduceDIte, hz]
          change realToBits (blockUnrecode pk.1.2
              (((blockRecode pk.1.2 (fun idx => raw0 (Sum.inl (D.fin2ToM pk.1.1)) (idx.1 : ℤ),
                  bitsToReal (fun k => raw0 (Sum.inr D.o0) (nonposIntEquiv.symm (pk.1, k)).1))).1.1,
                fun idx => raw0 (Sum.inl (D.fin2ToM pk.1.1)) (idx.1 : ℤ)),
               (blockRecode pk.1.2 (fun idx => raw0 (Sum.inl (D.fin2ToM pk.1.1)) (idx.1 : ℤ),
                  bitsToReal (fun k => raw0 (Sum.inr D.o0) (nonposIntEquiv.symm (pk.1, k)).1))).2)).2 pk.2 =
            raw0 (Sum.inr D.o0) z
          rw [hW_eq, hbits_eq]
          have hpair : ((blockRecode pk.1.2 ((s.1 pk.1).1, bitsToReal (s.1 pk.1).2)).1.1, (s.1 pk.1).1) =
              (blockRecode pk.1.2 ((s.1 pk.1).1, bitsToReal (s.1 pk.1).2)).1 := rfl
          rw [hpair, (hgood pk.1).2, (hgood pk.1).1]
          simp only [raw0, recomb4, ↓reduceDIte, fromSrc, hz]
          rfl
      · simp [periodUnrecode, periodRecode, recomb4, ho]
  -- PART 2 of `periodRecode_spec`: `Measure.map D.assembleIndep D.indepRawLaw = D.recLaw`!
  · -- Define intermediate joint space `Joint` and prove BOTH sides equal `Measure.map fromJoint μJoint`!
    let Joint := (∀ p : Fin 2 × ℕ+, (Bool × (BlockIdx p.2 → Sign)) × ℝ) ×
      (Fin 2 × {n : ℤ // n ≤ 0} → Sign) × (ℕ+ → Sign) ×
      ({r : Fin D.m // 2 ≤ r.1} → ℤ → Sign) × ({o : D.OffOrbit // o ≠ D.o0} → ℤ → Sign)
    let μJoint : Measure Joint :=
      (Measure.infinitePi fun p : Fin 2 × ℕ+ => (jointBlockLaw p.2).prod unitMeasure).prod
        ((fairProd (Fin 2 × {n : ℤ // n ≤ 0})).prod
          (singleCenterLaw.prod μRest4))
    let fromJoint : Joint → D.RecSym := fun x =>
      (fun b j => (x.1 (b, j)).1.1,
       fun b z => if hz : 0 < z then
           let n : ℕ+ := ⟨z.toNat, by omega⟩
           (x.1 (b, blockOf n)).1.2 ⟨n, blockEnd_pred_lt n, blockOf_le n⟩
         else x.2.1 (b, ⟨z, not_lt.mp hz⟩),
       fun p => (x.1 p).2,
       x.2.2.2.1, x.2.2.1, x.2.2.2.2)
    have hfromJoint_meas : Measurable fromJoint := by
      refine Measurable.prodMk
        (Measurable.of_eval fun b => Measurable.of_eval fun j =>
          measurable_fst.comp (measurable_fst.comp ((measurable_pi_apply (b, j)).comp measurable_fst)))
        (Measurable.prodMk
          (Measurable.of_eval fun b => Measurable.of_eval fun z => by
            dsimp [fromJoint]; split_ifs with hz
            · exact (measurable_pi_apply _).comp (measurable_snd.comp (measurable_fst.comp
                ((measurable_pi_apply _).comp measurable_fst)))
            · exact (measurable_pi_apply _).comp (measurable_fst.comp measurable_snd))
          (Measurable.prodMk
            (Measurable.of_eval fun p => measurable_snd.comp ((measurable_pi_apply p).comp measurable_fst))
            (Measurable.prodMk
              (measurable_fst.comp (measurable_snd.comp (measurable_snd.comp measurable_snd)))
              (Measurable.prodMk
                (measurable_fst.comp (measurable_snd.comp measurable_snd))
                (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp measurable_snd)))))))
    -- Direction A: `μSrc.prod μRest4 → μJoint` gives `D.recLaw = Measure.map fromJoint μJoint`!
    have hrec_eq : D.recLaw = Measure.map fromJoint μJoint := by
      unfold recLaw
      rw [← hsrcToRaw_mp.map_eq, Measure.map_map D.measurable_periodRecode hsrcToRaw_mp.measurable]
      let srcToJoint : Src × (({r : Fin D.m // 2 ≤ r.1} → ℤ → Sign) × ({o : D.OffOrbit // o ≠ D.o0} → ℤ → Sign)) → Joint :=
        fun x => (fun p => blockRecode p.2 ((x.1.1 p).1, bitsToReal (x.1.1 p).2),
          x.1.2.1, x.1.2.2, x.2)
      have hsrcToJoint_mp : MeasurePreserving srcToJoint (μSrc.prod μRest4) μJoint := by
        have hstep1 : MeasurePreserving
            (fun (f : ∀ p : Fin 2 × ℕ+, (BlockIdx p.2 → Sign) × (ℕ → Sign)) (p : Fin 2 × ℕ+) =>
              blockRecode p.2 ((f p).1, bitsToReal (f p).2))
            (Measure.infinitePi fun p : Fin 2 × ℕ+ => (blockLaw p.2).prod (fairProd ℕ))
            (Measure.infinitePi fun p : Fin 2 × ℕ+ => (jointBlockLaw p.2).prod unitMeasure) :=
          infinitePi_map_pi_fun (I := Fin 2 × ℕ+)
            (fun p => (blockLaw p.2).prod (fairProd ℕ))
            (fun p => (jointBlockLaw p.2).prod unitMeasure)
            (fun p wb => blockRecode p.2 (wb.1, bitsToReal wb.2))
            (fun p => (blockRecode_blockUnrecode_iso p.2).1.comp
              ((MeasurePreserving.id (blockLaw p.2)).prod bitsToReal_realToBits_iso.1))
        have hassoc1 := mp_prod_assoc (Measure.infinitePi fun p : Fin 2 × ℕ+ => (blockLaw p.2).prod (fairProd ℕ))
          ((fairProd (Fin 2 × {n : ℤ // n ≤ 0})).prod singleCenterLaw) μRest4
        have hassoc2 := (MeasurePreserving.id (Measure.infinitePi fun p : Fin 2 × ℕ+ => (blockLaw p.2).prod (fairProd ℕ))).prod
          (mp_prod_assoc (fairProd (Fin 2 × {n : ℤ // n ≤ 0})) singleCenterLaw μRest4)
        have hcomp := (hstep1.prod (MeasurePreserving.id ((fairProd (Fin 2 × {n : ℤ // n ≤ 0})).prod (singleCenterLaw.prod μRest4)))).comp
          (hassoc2.comp hassoc1)
        have hfun : srcToJoint =
            Prod.map (fun (f : ∀ p : Fin 2 × ℕ+, (BlockIdx p.2 → Sign) × (ℕ → Sign)) p => blockRecode p.2 ((f p).1, bitsToReal (f p).2)) id ∘
            (Prod.map id fun p => (p.1.1, p.1.2, p.2)) ∘ fun p => (p.1.1, p.1.2, p.2) := by
          funext ⟨⟨wb, q, p⟩, r⟩; rfl
        rw [hfun]; exact hcomp
      have hcomp_eq : D.periodRecode ∘ (recomb4 ∘ Prod.map fromSrc id) = fromJoint ∘ srcToJoint := by
        funext ⟨s, rest⟩
        have hU : ∀ p : Fin 2 × ℕ+,
            bitsToReal (fun k => (fromSrc s).2 (nonposIntEquiv.symm (p, k)).1) = bitsToReal (s.1 p).2 := by
          intro p; congr 1; funext k; dsimp [fromSrc]
          have hnp : ¬(0 < (nonposIntEquiv.symm (p, k)).1) := not_lt.mpr (nonposIntEquiv.symm (p, k)).2
          simp only [hnp, ↓reduceDIte]
          have hinv : nonposIntEquiv ⟨(nonposIntEquiv.symm (p, k)).1, not_lt.mp hnp⟩ = (p, k) := by
            convert Equiv.apply_symm_apply nonposIntEquiv (p, k)
          rw [hinv]
        have hW : ∀ p : Fin 2 × ℕ+,
            (fun idx : BlockIdx p.2 => (fromSrc s).1 p.1 (idx.1 : ℤ)) = (s.1 p).1 := by
          intro p; funext idx; dsimp [fromSrc]
          have hpos : 0 < (idx.1 : ℤ) := by exact_mod_cast idx.1.pos
          simp only [hpos, ↓reduceDIte]
          have hn_eq : (⟨(idx.1 : ℤ).toNat, by omega⟩ : ℕ+) = idx.1 := PNat.eq (by simp)
          have hblk : blockOf (⟨(idx.1 : ℤ).toNat, by omega⟩ : ℕ+) = p.2 := by
            rw [hn_eq]; exact blockOf_eq_of_mem idx.2.1 idx.2.2
          have haux : ∀ (j' : ℕ+) (h : j' = p.2) (idx' : BlockIdx j') (hval : idx'.1 = idx.1),
              (s.1 (p.1, j')).1 idx' = (s.1 p).1 idx := by
            rintro _ rfl idx' hval; rw [Subtype.ext hval]
          exact haux _ hblk _ hn_eq
        apply Prod.ext
        · funext b j
          dsimp [periodRecode, recomb4, fromJoint, srcToJoint]
          have hb : (D.fin2ToM b).1 < 2 := b.isLt
          have hbeq : (⟨(D.fin2ToM b).1, hb⟩ : Fin 2) = b := Fin.ext rfl
          simp only [hb, ↓reduceDIte, hbeq, hU (b, j), hW (b, j)]
        apply Prod.ext
        · funext b z
          dsimp [periodRecode, recomb4, fromJoint, srcToJoint, fromSrc, blockRecode]
          have hb : (D.fin2ToM b).1 < 2 := b.isLt
          have hbeq : (⟨(D.fin2ToM b).1, hb⟩ : Fin 2) = b := Fin.ext rfl
          simp only [hb, ↓reduceDIte, hbeq]
          split_ifs with hz <;> rfl
        apply Prod.ext
        · funext p
          dsimp [periodRecode, recomb4, fromJoint, srcToJoint]
          have hb : (D.fin2ToM p.1).1 < 2 := p.1.isLt
          have hbeq : (⟨(D.fin2ToM p.1).1, hb⟩ : Fin 2) = p.1 := Fin.ext rfl
          simp only [hb, ↓reduceDIte, hbeq, hU p, hW p]
        apply Prod.ext
        · funext r z
          dsimp [periodRecode, recomb4, fromJoint, srcToJoint]
          have hnr : ¬(r.1.1 < 2) := by have := r.2; omega
          simp only [hnr, ↓reduceDIte]
        apply Prod.ext
        · funext n
          dsimp [periodRecode, recomb4, fromJoint, srcToJoint, fromSrc]
          have hpos : 0 < (n : ℤ) := by exact_mod_cast n.pos
          simp only [hpos, ↓reduceDIte]
          have hn : (⟨(n : ℤ).toNat, by omega⟩ : ℕ+) = n := PNat.eq (by simp)
          rw [hn]
        · funext o z
          dsimp [periodRecode, recomb4, fromJoint, srcToJoint]
          simp only [o.2, ↓reduceDIte]
      rw [hcomp_eq, ← Measure.map_map hfromJoint_meas hsrcToJoint_mp.measurable, hsrcToJoint_mp.map_eq]
    -- Direction B: `D.indepRawLaw → μJoint` gives `Measure.map D.assembleIndep D.indepRawLaw = Measure.map fromJoint μJoint`!
    rw [hrec_eq]
    -- Split `U01 : Fin 2 × ℤ → Sign` into `(U_pos : ∀ p : Fin 2 × ℕ+, BlockIdx p.2 → Sign)` and `(q01 : Fin 2 × {n // n ≤ 0} → Sign)`!
    let splitU01 : (Fin 2 × ℤ → Sign) →
        (∀ p : Fin 2 × ℕ+, BlockIdx p.2 → Sign) × (Fin 2 × {n : ℤ // n ≤ 0} → Sign) :=
      fun u => (fun p idx => u (p.1, (idx.1 : ℤ)), fun q => u (q.1, q.2.1))
    let combU01 : (∀ p : Fin 2 × ℕ+, BlockIdx p.2 → Sign) × (Fin 2 × {n : ℤ // n ≤ 0} → Sign) →
        (Fin 2 × ℤ → Sign) :=
      fun pq bz => if h : 0 < bz.2 then
        let n : ℕ+ := ⟨bz.2.toNat, by omega⟩
        pq.1 (bz.1, blockOf n) ⟨n, blockEnd_pred_lt n, blockOf_le n⟩
      else pq.2 (bz.1, ⟨bz.2, not_lt.mp h⟩)
    have hsplitU01_mp : MeasurePreserving splitU01 (fairProd (Fin 2 × ℤ))
        ((Measure.infinitePi fun p : Fin 2 × ℕ+ => fairProd (BlockIdx p.2)).prod
          (fairProd (Fin 2 × {n : ℤ // n ≤ 0}))) := by
      have hsplit_meas : Measurable splitU01 :=
        (Measurable.of_eval fun p => Measurable.of_eval fun idx => measurable_pi_apply (p.1, (idx.1 : ℤ))).prodMk
          (Measurable.of_eval fun q => measurable_pi_apply (q.1, q.2.1))
      have hcomb_meas : Measurable combU01 := by
        refine Measurable.of_eval fun bz => ?_
        dsimp [combU01]; split_ifs with h
        · exact (measurable_pi_apply _).comp ((measurable_pi_apply _).comp measurable_fst)
        · exact (measurable_pi_apply _).comp measurable_snd
      have hcomb_map : Measure.map combU01
          ((Measure.infinitePi fun p : Fin 2 × ℕ+ => fairProd (BlockIdx p.2)).prod
            (fairProd (Fin 2 × {n : ℤ // n ≤ 0}))) = fairProd (Fin 2 × ℤ) := by
        have : IsProbabilityMeasure (Measure.map combU01
            ((Measure.infinitePi fun p : Fin 2 × ℕ+ => fairProd (BlockIdx p.2)).prod
              (fairProd (Fin 2 × {n : ℤ // n ≤ 0})))) := by
          constructor
          rw [Measure.map_apply hcomb_meas MeasurableSet.univ, Set.preimage_univ, measure_univ]
        refine Measure.eq_infinitePi (μ := fun _ : Fin 2 × ℤ => fairCoin) fun s t ht => ?_
        rw [Measure.map_apply hcomb_meas (MeasurableSet.pi s.countable_toSet ht)]
        let s_pos : Finset (Fin 2 × ℤ) := s.filter (fun bz => 0 < bz.2)
        let s_neg : Finset (Fin 2 × {n : ℤ // n ≤ 0}) :=
          (s.filter (fun bz => ¬(0 < bz.2))).attach.image
            (fun x : {bz : Fin 2 × ℤ // bz ∈ s.filter (fun bz => ¬(0 < bz.2))} =>
              (x.1.1, ⟨x.1.2, not_lt.mp (Finset.mem_filter.mp x.2).2⟩))
        let K : Finset (Fin 2 × ℕ+) :=
          s_pos.attach.image (fun x : {bz : Fin 2 × ℤ // bz ∈ s_pos} =>
            (x.1.1, blockOf ⟨x.1.2.toNat, by have := (Finset.mem_filter.mp x.2).2; omega⟩))
        let u_pos (p : Fin 2 × ℕ+) : Set (BlockIdx p.2 → Sign) :=
          Set.pi ((Finset.univ : Finset (BlockIdx p.2)).filter (fun idx => (p.1, (idx.1 : ℤ)) ∈ s_pos) : Set (BlockIdx p.2))
            (fun idx => t (p.1, (idx.1 : ℤ)))
        let u_neg : Set (Fin 2 × {n : ℤ // n ≤ 0} → Sign) :=
          Set.pi (s_neg : Set (Fin 2 × {n : ℤ // n ≤ 0})) (fun q => t (q.1, q.2.1))
        have hpre : combU01 ⁻¹' Set.pi (s : Set (Fin 2 × ℤ)) t =
            (Set.pi (K : Set (Fin 2 × ℕ+)) u_pos) ×ˢ u_neg := by
          ext ⟨w, q⟩
          simp only [Set.mem_preimage, Set.mem_pi, Finset.mem_coe, Set.mem_prod, u_pos, u_neg,
            Finset.mem_filter, Finset.mem_univ, true_and, combU01]
          constructor
          · intro h
            refine ⟨?_, ?_⟩
            · intro p _ idx hmem
              have h1 := h (p.1, (idx.1 : ℤ)) (Finset.mem_filter.mp hmem).1
              have hpos : 0 < (idx.1 : ℤ) := by exact_mod_cast idx.1.pos
              simp only [hpos, ↓reduceDIte] at h1
              have hn_eq : (⟨(idx.1 : ℤ).toNat, by omega⟩ : ℕ+) = idx.1 := PNat.eq (by simp)
              have hblk : blockOf (⟨(idx.1 : ℤ).toNat, by omega⟩ : ℕ+) = p.2 := by
                rw [hn_eq]; exact blockOf_eq_of_mem idx.2.1 idx.2.2
              have haux : ∀ (j' : ℕ+) (heq : j' = p.2) (idx' : BlockIdx j') (hval : idx'.1 = idx.1),
                  w (p.1, j') idx' = w p idx := by
                rintro _ rfl idx' hval; rw [Subtype.ext hval]
              rwa [haux _ hblk _ hn_eq] at h1
            · intro q0 hq0
              rcases Finset.mem_image.mp hq0 with ⟨⟨⟨b, z⟩, hbz⟩, _, rfl⟩
              have hmem_s := (Finset.mem_filter.mp hbz).1
              have hnp := (Finset.mem_filter.mp hbz).2
              have h1 := h (b, z) hmem_s
              simpa [hnp] using h1
          · rintro ⟨hw, hq⟩ ⟨b, z⟩ hbz
            by_cases hz : 0 < z
            · simp only [hz, ↓reduceDIte]
              have hmem_pos : (b, z) ∈ s_pos := Finset.mem_filter.mpr ⟨hbz, hz⟩
              let n : ℕ+ := ⟨z.toNat, by omega⟩
              let p : Fin 2 × ℕ+ := (b, blockOf n)
              let idx : BlockIdx p.2 := ⟨n, blockEnd_pred_lt n, blockOf_le n⟩
              have hpK : p ∈ K := Finset.mem_image.mpr ⟨⟨(b, z), hmem_pos⟩, Finset.mem_attach _ _, rfl⟩
              have hidx_mem : (p.1, (idx.1 : ℤ)) ∈ s_pos := by
                have hz_eq : (idx.1 : ℤ) = z := by dsimp [idx, n]; omega
                rwa [hz_eq]
              have h1 := hw p hpK idx hidx_mem
              have hz_eq : (idx.1 : ℤ) = z := by dsimp [idx, n]; omega
              rwa [hz_eq] at h1
            · simp only [hz, ↓reduceDIte]
              have hmem_neg : (b, z) ∈ s.filter (fun bz => ¬(0 < bz.2)) := Finset.mem_filter.mpr ⟨hbz, hz⟩
              have hqmem : (b, ⟨z, not_lt.mp hz⟩) ∈ s_neg :=
                Finset.mem_image.mpr ⟨⟨(b, z), hmem_neg⟩, Finset.mem_attach _ _, rfl⟩
              exact hq _ hqmem
        rw [hpre, Measure.prod_prod,
          Measure.infinitePi_pi (μ := fun p : Fin 2 × ℕ+ => fairProd (BlockIdx p.2))
            (fun p _ => MeasurableSet.pi (Finset.countable_toSet _) fun idx hidx =>
              ht _ (Finset.mem_filter.mp (Finset.mem_filter.mp hidx).2).1),
          fairProd, Measure.infinitePi_pi (μ := fun _ : Fin 2 × {n : ℤ // n ≤ 0} => fairCoin)
            (fun q hq => by
              rcases Finset.mem_image.mp hq with ⟨⟨⟨b, z⟩, hbz⟩, _, rfl⟩
              exact ht (b, z) (Finset.mem_filter.mp hbz).1)]
        have hpos_prod : (∏ p ∈ K, fairProd (BlockIdx p.2) (u_pos p)) = ∏ bz ∈ s_pos, fairCoin (t bz) := by
          let grp : Fin 2 × ℤ → Fin 2 × ℕ+ := fun bz =>
            (bz.1, blockOf ⟨max 1 bz.2.toNat, by omega⟩)
          have h1 : ∀ p ∈ K, fairProd (BlockIdx p.2) (u_pos p) =
              ∏ bz ∈ s_pos.filter (fun bz => grp bz = p), fairCoin (t bz) := by
            intro p _
            dsimp [u_pos]
            rw [fairProd, Measure.infinitePi_pi (μ := fun _ : BlockIdx p.2 => fairCoin)
              (fun idx hidx => ht _ (Finset.mem_filter.mp (Finset.mem_filter.mp hidx).2).1)]
            refine Finset.prod_bij (fun idx _ => (p.1, (idx.1 : ℤ)))
              (fun idx hidx => by
                have hmem := (Finset.mem_filter.mp hidx).2
                refine Finset.mem_filter.mpr ⟨hmem, ?_⟩
                dsimp [grp]; apply Prod.ext
                · rfl
                · have hn_eq : (⟨max 1 (idx.1 : ℤ).toNat, by omega⟩ : ℕ+) = idx.1 :=
                    PNat.eq (by have := idx.1.pos; change max 1 ((idx.1 : ℕ) : ℤ).toNat = (idx.1 : ℕ); omega)
                  change blockOf ⟨max 1 (idx.1 : ℤ).toNat, by omega⟩ = p.2
                  rw [hn_eq]; exact blockOf_eq_of_mem idx.2.1 idx.2.2)
              (fun a _ b _ heq => Subtype.ext (PNat.eq (Int.ofNat.inj (congrArg Prod.snd heq))))
              (fun ⟨b, z⟩ hmem => by
                rcases p with ⟨pb, pj⟩
                rcases Finset.mem_filter.mp hmem with ⟨hpos_m, hp_eq⟩
                have hz : 0 < z := (Finset.mem_filter.mp hpos_m).2
                dsimp [grp] at hp_eq
                have hmax : (⟨max 1 z.toNat, by omega⟩ : ℕ+) = ⟨z.toNat, by omega⟩ := PNat.eq (by dsimp; omega)
                rw [hmax] at hp_eq
                rcases Prod.mk.inj hp_eq with ⟨rfl, rfl⟩
                let n : ℕ+ := ⟨z.toNat, by omega⟩
                refine ⟨⟨n, blockEnd_pred_lt n, blockOf_le n⟩,
                  Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
                    have hz_eq : (n : ℤ) = z := by dsimp [n]; omega
                    rwa [hz_eq]⟩,
                  Prod.ext rfl (by dsimp [n]; omega)⟩)
              (fun _ _ => rfl)
          rw [Finset.prod_congr rfl h1]
          have hmaps : ∀ bz ∈ s_pos, grp bz ∈ K := fun bz hbz =>
            Finset.mem_image.mpr ⟨⟨bz, hbz⟩, Finset.mem_attach _ _, by
              have hz : 0 < bz.2 := (Finset.mem_filter.mp hbz).2
              dsimp [grp]; congr 2; apply PNat.eq; dsimp; omega⟩
          exact (Finset.prod_fiberwise_of_maps_to hmaps (fun bz => fairCoin (t bz)))
        have hneg_prod : (∏ q ∈ s_neg, fairCoin (t (q.1, q.2.1))) =
            ∏ bz ∈ s.filter (fun bz => ¬(0 < bz.2)), fairCoin (t bz) := by
          refine Finset.prod_bij (fun q _ => (q.1, q.2.1))
            (fun q hq => by
              rcases Finset.mem_image.mp hq with ⟨⟨bz, hbz⟩, _, rfl⟩
              exact hbz)
            (fun a _ b _ heq => Prod.ext (congrArg (fun p : Fin 2 × ℤ => p.1) heq)
              (Subtype.ext (congrArg (fun p : Fin 2 × ℤ => p.2) heq)))
            (fun ⟨b, z⟩ hmem => ⟨(b, ⟨z, not_lt.mp (Finset.mem_filter.mp hmem).2⟩),
              Finset.mem_image.mpr ⟨⟨(b, z), hmem⟩, Finset.mem_attach _ _, rfl⟩, rfl⟩)
            (fun _ _ => rfl)
        rw [hpos_prod, hneg_prod]
        exact Finset.prod_filter_mul_prod_filter_not s (fun bz => 0 < bz.2) (fun bz => fairCoin (t bz))
      refine ⟨hsplit_meas, ?_⟩
      rw [← hcomb_map, Measure.map_map hsplit_meas hcomb_meas]
      have hid : splitU01 ∘ combU01 = id := by
        funext ⟨w, q⟩
        apply Prod.ext
        · funext p idx
          dsimp [splitU01, combU01]
          have hpos : 0 < (idx.1 : ℤ) := by exact_mod_cast idx.1.pos
          simp only [hpos, ↓reduceDIte]
          have hn_eq : (⟨(idx.1 : ℤ).toNat, by omega⟩ : ℕ+) = idx.1 := PNat.eq (by simp)
          have hblk : blockOf (⟨(idx.1 : ℤ).toNat, by omega⟩ : ℕ+) = p.2 := by
            rw [hn_eq]; exact blockOf_eq_of_mem idx.2.1 idx.2.2
          have haux : ∀ (j' : ℕ+) (heq : j' = p.2) (idx' : BlockIdx j') (hval : idx'.1 = idx.1),
              w (p.1, j') idx' = w p idx := by rintro _ rfl idx' hval; rw [Subtype.ext hval]
          exact haux _ hblk _ hn_eq
        · funext ⟨b, ⟨z, hz⟩⟩
          dsimp [splitU01, combU01]
          have hnp : ¬(0 < z) := not_lt.mpr hz
          simp only [hnp, ↓reduceDIte]
      rw [hid, Measure.map_id]
    -- Now zip `(F, W_trig, U_pos, V)` and map by `Prod.map selectBlock id` to land in `μJoint`!
    let indepToJoint : D.IndepRaw → Joint := fun r =>
      (fun p => (selectBlock (r.1 p.1 p.2, (r.2.1 p.1 p.2, fun idx : BlockIdx p.2 => r.2.2.1 (p.1, (idx.1 : ℤ)))),
                 r.2.2.2.1 p),
       fun q => r.2.2.1 (q.1, q.2.1),
       r.2.2.2.2.2.1, r.2.2.2.2.1, r.2.2.2.2.2.2)
    have hindepToJoint_mp : MeasurePreserving indepToJoint D.indepRawLaw μJoint := by
      -- Uncurry `F` and `W_trig`, split `U01` into `(U_pos, q01)`, reassociate, zip into `rawBlockLaw × unitMeasure`, apply `selectBlock`!
      let μF := Measure.infinitePi fun p : Fin 2 × ℕ+ => bernMeas (blockTrigProb p.2)
      let μWt := Measure.infinitePi fun p : Fin 2 × ℕ+ => constSignLaw (BlockIdx p.2)
      let μWu := Measure.infinitePi fun p : Fin 2 × ℕ+ => fairProd (BlockIdx p.2)
      let μq := fairProd (Fin 2 × {n : ℤ // n ≤ 0})
      let μV := Measure.infinitePi fun _ : Fin 2 × ℕ+ => unitMeasure
      let μR1 := Measure.infinitePi fun _ : {r : Fin D.m // 2 ≤ r.1} => rawSingleLaw
      let μP0 := singleCenterLaw
      let μR2 := Measure.infinitePi fun _ : {o : D.OffOrbit // o ≠ D.o0} => rawSingleLaw
      have hF_un := infinitePi_map_uncurry_dep (H := Fin 2) (J := ℕ+)
        (fun j => bernMeas (blockTrigProb j))
      have hWt_un := infinitePi_map_uncurry_dep (H := Fin 2) (J := ℕ+)
        (fun j => constSignLaw (BlockIdx j))
      -- Step 1: Map `D.indepRawLaw` → `μF × (μWt × ((μWu × μq) × (μV × (μR1 × (μP0 × μR2)))))`!
      have hs1 := hF_un.prod (hWt_un.prod (hsplitU01_mp.prod (MeasurePreserving.id (μV.prod (μR1.prod (μP0.prod μR2))))))
      -- Step 2: Reassociate `((μWu × μq) × (μV × (μR1 × (μP0 × μR2))))` → `(μWu × (μV × (μq × (μP0 × (μR1 × μR2)))))`!
      have hr_tail : MeasurePreserving
          (fun x : (({r : Fin D.m // 2 ≤ r.1} → ℤ → Sign) × ((ℕ+ → Sign) × ({o : D.OffOrbit // o ≠ D.o0} → ℤ → Sign))) =>
            (x.2.1, (x.1, x.2.2)))
          (μR1.prod (μP0.prod μR2)) (μP0.prod (μR1.prod μR2)) := by
        have a1 := mp_prod_assoc_symm μR1 μP0 μR2
        have a2 := (mp_prod_swap μR1 μP0).prod (MeasurePreserving.id μR2)
        have a3 := mp_prod_assoc μP0 μR1 μR2
        convert a3.comp (a2.comp a1) using 1
        funext ⟨r1, p0, r2⟩; rfl
      have hr_mid : MeasurePreserving
          (fun x : ((∀ p : Fin 2 × ℕ+, BlockIdx p.2 → Sign) × (Fin 2 × {n : ℤ // n ≤ 0} → Sign)) ×
              ((Fin 2 × ℕ+ → ℝ) × ((ℕ+ → Sign) × (({r : Fin D.m // 2 ≤ r.1} → ℤ → Sign) × ({o : D.OffOrbit // o ≠ D.o0} → ℤ → Sign)))) =>
            (x.1.1, (x.2.1, (x.1.2, x.2.2))))
          ((μWu.prod μq).prod (μV.prod (μP0.prod μRest4)))
          (μWu.prod (μV.prod (μq.prod (μP0.prod μRest4)))) := by
        have a1 := mp_prod_assoc μWu μq (μV.prod (μP0.prod μRest4))
        have a2 := (MeasurePreserving.id μWu).prod (mp_prod_assoc_symm μq μV (μP0.prod μRest4))
        have a3 := (MeasurePreserving.id μWu).prod ((mp_prod_swap μq μV).prod (MeasurePreserving.id (μP0.prod μRest4)))
        have a4 := (MeasurePreserving.id μWu).prod (mp_prod_assoc μV μq (μP0.prod μRest4))
        convert a4.comp (a3.comp (a2.comp a1)) using 1
        funext ⟨⟨wu, q⟩, ⟨v, rest⟩⟩; rfl
      -- Step 3: Reassociate `μF × (μWt × (μWu × (μV × Tail)))` → `((μF × (μWt × μWu)) × μV) × Tail`!
      let μTail := μq.prod (μP0.prod μRest4)
      have hr_top : MeasurePreserving
          (fun x : (Fin 2 × ℕ+ → Bool) × ((∀ p : Fin 2 × ℕ+, BlockIdx p.2 → Sign) ×
              ((∀ p : Fin 2 × ℕ+, BlockIdx p.2 → Sign) × ((Fin 2 × ℕ+ → ℝ) ×
                ((Fin 2 × {n : ℤ // n ≤ 0} → Sign) × ((ℕ+ → Sign) ×
                  (({r : Fin D.m // 2 ≤ r.1} → ℤ → Sign) × ({o : D.OffOrbit // o ≠ D.o0} → ℤ → Sign))))))) =>
            (((x.1, (x.2.1, x.2.2.1)), x.2.2.2.1), x.2.2.2.2))
          (μF.prod (μWt.prod (μWu.prod (μV.prod μTail))))
          (((μF.prod (μWt.prod μWu)).prod μV).prod μTail) := by
        have b1 := (MeasurePreserving.id μF).prod ((MeasurePreserving.id μWt).prod (mp_prod_assoc_symm μWu μV μTail))
        have b2 := (MeasurePreserving.id μF).prod (mp_prod_assoc_symm μWt (μWu.prod μV) μTail)
        have b3 := mp_prod_assoc_symm μF (μWt.prod (μWu.prod μV)) μTail
        have b4 := ((MeasurePreserving.id μF).prod (mp_prod_assoc_symm μWt μWu μV)).prod (MeasurePreserving.id μTail)
        have b5 := (mp_prod_assoc_symm μF (μWt.prod μWu) μV).prod (MeasurePreserving.id μTail)
        convert b5.comp (b4.comp (b3.comp (b2.comp b1))) using 1
        funext ⟨f, wt, wu, v, tail⟩; rfl
      -- Step 4: Zip `((μF × (μWt × μWu)) × μV)` into `infinitePi (rawBlockLaw × unitMeasure)` and map by `selectBlock × id`!
      have hz1 := infinitePi_prod_map_zip_dep (fun p : Fin 2 × ℕ+ => constSignLaw (BlockIdx p.2))
        (fun p : Fin 2 × ℕ+ => fairProd (BlockIdx p.2))
      have hz2 := infinitePi_prod_map_zip_dep (fun p : Fin 2 × ℕ+ => bernMeas (blockTrigProb p.2))
        (fun p : Fin 2 × ℕ+ => (constSignLaw (BlockIdx p.2)).prod (fairProd (BlockIdx p.2)))
      have hz3 := infinitePi_prod_map_zip_dep (fun p : Fin 2 × ℕ+ => rawBlockLaw p.2)
        (fun _ : Fin 2 × ℕ+ => unitMeasure)
      have hsel := infinitePi_map_pi_fun (I := Fin 2 × ℕ+)
        (fun p => (rawBlockLaw p.2).prod unitMeasure)
        (fun p => (jointBlockLaw p.2).prod unitMeasure)
        (fun p => Prod.map (selectBlock (j := p.2)) id)
        (fun p => ⟨(measurable_of_countable _).prodMap measurable_id, by
          rw [← Measure.map_prod_map (μa := rawBlockLaw p.2) (μc := unitMeasure)
            (measurable_of_countable _) measurable_id,
            map_selectBlock_rawBlockLaw p.2, Measure.map_id]⟩)
      have hzip_all := hsel.comp (hz3.comp ((hz2.comp ((MeasurePreserving.id μF).prod hz1)).prod (MeasurePreserving.id μV)))
      have hfinal := (hzip_all.prod (MeasurePreserving.id μTail)).comp
        (hr_top.comp ((MeasurePreserving.id μF).prod ((MeasurePreserving.id μWt).prod
          (hr_mid.comp ((MeasurePreserving.id (μWu.prod μq)).prod ((MeasurePreserving.id μV).prod hr_tail))))))
      have hfull := hfinal.comp hs1
      convert hfull using 1
      · funext ⟨f, wt, u, v, r1, p0, r2⟩; rfl
      · rfl
    have hcomp_indep : D.assembleIndep = fromJoint ∘ indepToJoint := by
      funext r
      apply Prod.ext
      · rfl
      apply Prod.ext
      · funext b z
        dsimp [assembleIndep, fromJoint, indepToJoint, selectBlock]
        split_ifs with hz hf
        · rfl
        · dsimp only
          exact congrArg r.2.2.1 (Prod.ext rfl (Int.toNat_of_nonneg (le_of_lt hz)).symm)
        · rfl
      · rfl
    rw [hcomp_indep, ← Measure.map_map hfromJoint_meas hindepToJoint_mp.measurable, hindepToJoint_mp.map_eq]

/-! #### Replacement Involution, Forward Induction, Almost-Sure Inversion, and Proposition 7 -/

/-- Outgoing line `Y_{t+1}` computed from incoming line `Y_in` and an UNREPLACED period symbol `s`. -/
def axisStep (Y_in : ℤ → Sign) (s : D.RecSym) (n : ℤ) : Sign :=
  Y_in (n + D.delay 0) +
  s.2.1 ⟨0, by omega⟩ (n + D.delay 0) +
  s.2.1 ⟨1, by omega⟩ (n + D.delay 1) +
  ∑ r : {r : Fin D.m // 2 ≤ r.1}, s.2.2.2.1 r (n + D.delay r.1.1)

lemma measurable_axisStep_uncurry :
    Measurable (fun p : (ℤ → Sign) × D.RecSym => D.axisStep p.1 p.2) := by
  refine Measurable.of_eval fun n => ?_
  unfold axisStep
  refine measurable_sign_add (measurable_sign_add (measurable_sign_add
    ((measurable_pi_apply (n + D.delay 0)).comp measurable_fst)
    ((measurable_pi_apply (n + D.delay 0)).comp ((measurable_pi_apply (⟨0, by omega⟩ : Fin 2)).comp
      (measurable_fst.comp (measurable_snd.comp measurable_snd)))))
    ((measurable_pi_apply (n + D.delay 1)).comp ((measurable_pi_apply (⟨1, by omega⟩ : Fin 2)).comp
      (measurable_fst.comp (measurable_snd.comp measurable_snd))))) ?_
  exact measurable_sign_finset_sum Finset.univ _ fun r _ =>
    (measurable_pi_apply (n + D.delay r.1.1)).comp ((measurable_pi_apply r).comp
      (measurable_fst.comp (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp measurable_snd)))))

/-- Selected first eligible edge among `{0, 1}` for offset `n : ℤ`. -/
def selEdge (F : Fin 2 → ℕ+ → Bool) (n : ℤ) : Fin 2 :=
  if isEligible F ⟨0, by omega⟩ (n + D.delay 0) then ⟨0, by omega⟩ else ⟨1, by omega⟩

lemma measurable_selEdge (n : ℤ) : Measurable (fun F : Fin 2 → ℕ+ → Bool => D.selEdge F n) := by
  by_cases h : 0 < n + D.delay 0
  · have heq : (fun F : Fin 2 → ℕ+ → Bool => D.selEdge F n) =
        fun F => if !(F ⟨0, by omega⟩ (blockOf ⟨(n + D.delay 0).toNat, by omega⟩)) then ⟨0, by omega⟩ else ⟨1, by omega⟩ := by
      funext F; unfold selEdge isEligible; simp only [h, ↓reduceDIte]
    rw [heq]
    exact (measurable_of_countable (fun b : Bool => if !b then (⟨0, by omega⟩ : Fin 2) else ⟨1, by omega⟩)).comp
      ((measurable_pi_apply (blockOf ⟨(n + D.delay 0).toNat, by omega⟩)).comp
        (measurable_pi_apply (⟨0, by omega⟩ : Fin 2)))
  · have heq : (fun F : Fin 2 → ℕ+ → Bool => D.selEdge F n) = fun _ => ⟨0, by omega⟩ := by
      funext F; unfold selEdge isEligible; simp only [h, ↓reduceDIte, ↓reduceIte]
    rw [heq]; exact measurable_const

/-- Good-period predicate on `D.RecSym`. -/
def isGoodSym (s : D.RecSym) : Prop :=
  isGoodFlags (D.delay 0) (D.delay 1) s.1

lemma measurableSet_isGoodSym : MeasurableSet {s : D.RecSym | D.isGoodSym s} :=
  measurable_fst (measurableSet_isGoodFlags (D.delay 0) (D.delay 1))

/-- Involution replacing selected eligible signs on path edges `0, 1` by the outgoing line `Y_{t+1}`
in a good period, and leaving bad periods unchanged. -/
noncomputable def replaceStep (Y_in : ℤ → Sign) (s : D.RecSym) : D.RecSym :=
  if D.isGoodSym s then
    (s.1,
     fun b z =>
       let n := z - D.delay b.1
       if D.selEdge s.1 n = b then D.axisStep Y_in s n else s.2.1 b z,
     s.2.2)
  else s

lemma measurable_replaceStep_uncurry :
    Measurable (fun p : (ℤ → Sign) × D.RecSym => D.replaceStep p.1 p.2) := by
  unfold replaceStep
  refine Measurable.ite (measurable_snd D.measurableSet_isGoodSym) ?_ measurable_snd
  refine (measurable_fst.comp measurable_snd).prodMk (Measurable.prodMk ?_
    (measurable_snd.comp (measurable_snd.comp measurable_snd)))
  refine Measurable.of_eval fun b => Measurable.of_eval fun z => ?_
  let n : ℤ := z - D.delay b.1
  have hsel_meas : Measurable (fun p : (ℤ → Sign) × D.RecSym => D.selEdge p.2.1 n) :=
    (D.measurable_selEdge n).comp (measurable_fst.comp measurable_snd)
  refine Measurable.ite (hsel_meas (MeasurableSet.singleton b))
    ((measurable_pi_apply n).comp D.measurable_axisStep_uncurry)
    ((measurable_pi_apply z).comp ((measurable_pi_apply b).comp (measurable_fst.comp (measurable_snd.comp measurable_snd))))

/-- `replaceStep Y_in` is a pointwise involution on `D.RecSym`. -/
lemma replaceStep_invol (Y_in : ℤ → Sign) (s : D.RecSym) :
    D.replaceStep Y_in (D.replaceStep Y_in s) = s := by
  by_cases hg : D.isGoodSym s
  · set s' := D.replaceStep Y_in s
    have hs'_flags : s'.1 = s.1 := by simp [s', replaceStep, hg]
    have hg' : D.isGoodSym s' := by unfold isGoodSym; rwa [hs'_flags]
    have hs'_rest : s'.2.2 = s.2.2 := by simp [s', replaceStep, hg]
    apply Prod.ext
    · simp [replaceStep, hg', hs'_flags]
    apply Prod.ext
    · funext b z
      set n := z - D.delay b.1
      have hsub : n + D.delay b.1 = z := by ring
      by_cases hsel : D.selEdge s.1 n = b
      · have hs'_eval : s'.2.1 b z = D.axisStep Y_in s n := by
          simp [s', replaceStep, hg, n, hsel]
        have hother_ne : D.selEdge s.1 n ≠ otherColor b := by
          rw [hsel]; exact (otherColor_ne b).symm
        have hs'_other : s'.2.1 (otherColor b) (n + D.delay (otherColor b).1) =
            s.2.1 (otherColor b) (n + D.delay (otherColor b).1) := by
          simp only [s', replaceStep, hg, ↓reduceIte, add_sub_cancel_right, hother_ne]
        have hsum_01 : ∀ (f : Fin 2 → ℤ → Sign),
            f ⟨0, by omega⟩ (n + D.delay 0) + f ⟨1, by omega⟩ (n + D.delay 1) =
            f b (n + D.delay b.1) + f (otherColor b) (n + D.delay (otherColor b).1) := by
          intro f; fin_cases b <;> simp [otherColor, add_comm]
        have hax_eq : D.axisStep Y_in s' n = s.2.1 b z := by
          unfold axisStep
          rw [show s'.2.2.2.1 = s.2.2.2.1 from congrArg (fun t => t.2.1) hs'_rest]
          have h1 : Y_in (n + D.delay 0) + s'.2.1 ⟨0, by omega⟩ (n + D.delay 0) +
              s'.2.1 ⟨1, by omega⟩ (n + D.delay 1) +
              ∑ r : {r : Fin D.m // 2 ≤ r.1}, s.2.2.2.1 r (n + D.delay r.1.1) =
              s'.2.1 b z + (s'.2.1 (otherColor b) (n + D.delay (otherColor b).1) +
                Y_in (n + D.delay 0) + ∑ r : {r : Fin D.m // 2 ≤ r.1}, s.2.2.2.1 r (n + D.delay r.1.1)) := by
            have := hsum_01 s'.2.1; rw [hsub] at this; linear_combination this
          have h2 : D.axisStep Y_in s n =
              s.2.1 b z + (s.2.1 (otherColor b) (n + D.delay (otherColor b).1) +
                Y_in (n + D.delay 0) + ∑ r : {r : Fin D.m // 2 ≤ r.1}, s.2.2.2.1 r (n + D.delay r.1.1)) := by
            unfold axisStep; have := hsum_01 s.2.1; rw [hsub] at this; linear_combination this
          rw [h1, hs'_eval, hs'_other, h2, add_assoc, sign_add_self, add_zero]
        simp only [replaceStep, hg', ↓reduceIte, hs'_flags, n, hsel, hax_eq]
      · dsimp only [replaceStep]
        simp only [hg', ↓reduceIte, hs'_flags, n, hsel]
        dsimp only [s', replaceStep]
        simp only [hg, ↓reduceIte, n, hsel]
    · simp [replaceStep, hg', hs'_rest]
  · simp [replaceStep, hg]

/-- Reading the outgoing line `Y_{t+1}` from a GOOD replaced symbol `s'` (independent of `Y_in`). -/
def readOutgoing (s' : D.RecSym) (n : ℤ) : Sign :=
  let b := D.selEdge s'.1 n
  s'.2.1 b (n + D.delay b.1)

lemma readOutgoing_replaceStep (Y_in : ℤ → Sign) {s : D.RecSym} (hg : D.isGoodSym s) (n : ℤ) :
    D.readOutgoing (D.replaceStep Y_in s) n = D.axisStep Y_in s n := by
  simp [readOutgoing, replaceStep, hg]

/-- For EVERY fixed incoming line `Y_in`, `D.replaceStep Y_in` preserves `D.recLaw`. -/
lemma replaceStep_mp (Y_in : ℤ → Sign) :
    MeasurePreserving (D.replaceStep Y_in) D.recLaw D.recLaw := by
  have hmeas_rep : Measurable (D.replaceStep Y_in) :=
    D.measurable_replaceStep_uncurry.comp (measurable_const.prodMk measurable_id)
  refine ⟨hmeas_rep, ?_⟩
  rw [← D.periodRecode_spec.2, Measure.map_map hmeas_rep D.measurable_assembleIndep]
  let RestIndep := (Fin 2 → ℕ+ → Bool) ×
    (Fin 2 → (j : ℕ+) → BlockIdx j → Sign) ×
    (Fin 2 × ℕ+ → ℝ) ×
    ({r : Fin D.m // 2 ≤ r.1} → ℤ → Sign) ×
    (ℕ+ → Sign) ×
    ({o : D.OffOrbit // o ≠ D.o0} → ℤ → Sign)
  let shiftU01 (Y_in : ℤ → Sign) (u : Fin 2 × ℤ → Sign) (rest : RestIndep) : Fin 2 × ℤ → Sign :=
    let F := rest.1
    let W_trig := rest.2.1
    let pRest := rest.2.2.2.1
    if isGoodFlags (D.delay 0) (D.delay 1) F then
      fun bz =>
        let n := bz.2 - D.delay bz.1.1
        if D.selEdge F n = bz.1 then
          let b' := otherColor bz.1
          let z' := n + D.delay b'.1
          let otherVal :=
            if hz' : 0 < z' then
              let n' : ℕ+ := ⟨z'.toNat, by omega⟩
              if F b' (blockOf n') then W_trig b' (blockOf n') ⟨n', blockEnd_pred_lt n', blockOf_le n'⟩
              else u (b', z')
            else u (b', z')
          u bz + (Y_in (n + D.delay 0) + otherVal +
            ∑ r : {r : Fin D.m // 2 ≤ r.1}, pRest r (n + D.delay r.1.1))
        else u bz
    else u
  have hshift_meas : Measurable (fun p : (Fin 2 × ℤ → Sign) × RestIndep => shiftU01 Y_in p.1 p.2) := by
    refine Measurable.ite (measurable_snd (measurable_fst (measurableSet_isGoodFlags (D.delay 0) (D.delay 1))))
      ?_ measurable_fst
    refine Measurable.of_eval fun bz => ?_
    let n := bz.2 - D.delay bz.1.1
    let b' := otherColor bz.1
    let z' := n + D.delay b'.1
    have hsel_m : Measurable (fun p : (Fin 2 × ℤ → Sign) × RestIndep => D.selEdge p.2.1 n) :=
      (D.measurable_selEdge n).comp (measurable_fst.comp measurable_snd)
    refine Measurable.ite (hsel_m (MeasurableSet.singleton bz.1)) ?_ ((measurable_pi_apply bz).comp measurable_fst)
    have hother_m : Measurable (fun p : (Fin 2 × ℤ → Sign) × RestIndep =>
        if hz' : 0 < z' then
          let n' : ℕ+ := ⟨z'.toNat, by omega⟩
          if p.2.1 b' (blockOf n') then p.2.2.1 b' (blockOf n') ⟨n', blockEnd_pred_lt n', blockOf_le n'⟩
          else p.1 (b', z')
        else p.1 (b', z')) := by
      by_cases hz' : 0 < z'
      · simp only [hz', ↓reduceDIte]
        refine Measurable.ite ?_ ?_ ((measurable_pi_apply (b', z')).comp measurable_fst)
        · change MeasurableSet ((fun p : (Fin 2 × ℤ → Sign) × RestIndep =>
              p.2.1 b' (blockOf ⟨z'.toNat, by omega⟩)) ⁻¹' {true})
          exact ((measurable_pi_apply (blockOf ⟨z'.toNat, by omega⟩)).comp
            ((measurable_pi_apply b').comp (measurable_fst.comp measurable_snd))) (MeasurableSet.singleton true)
        · exact (measurable_pi_apply (⟨⟨z'.toNat, by omega⟩, blockEnd_pred_lt _, blockOf_le _⟩ : BlockIdx (blockOf ⟨z'.toNat, by omega⟩))).comp
            ((measurable_pi_apply (blockOf ⟨z'.toNat, by omega⟩)).comp
              ((measurable_pi_apply b').comp (measurable_fst.comp (measurable_snd.comp measurable_snd))))
      · simp only [hz', ↓reduceDIte]
        exact (measurable_pi_apply (b', z')).comp measurable_fst
    exact measurable_sign_add ((measurable_pi_apply bz).comp measurable_fst)
      (measurable_sign_add (measurable_sign_add measurable_const hother_m)
        (measurable_sign_finset_sum Finset.univ _ fun r _ =>
          (measurable_pi_apply (n + D.delay r.1.1)).comp ((measurable_pi_apply r).comp
            (measurable_fst.comp (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp measurable_snd)))))))
  have hshift_fiber_mp : ∀ rest : RestIndep,
      MeasurePreserving (fun u => shiftU01 Y_in u rest) (fairProd (Fin 2 × ℤ)) (fairProd (Fin 2 × ℤ)) := by
    intro rest
    by_cases hg : isGoodFlags (D.delay 0) (D.delay 1) rest.1
    · let P : Fin 2 × ℤ → Prop := fun bz => D.selEdge rest.1 (bz.2 - D.delay bz.1.1) = bz.1
      let offset : ({x : Fin 2 × ℤ // ¬ P x} → Sign) → {x : Fin 2 × ℤ // P x} → Sign := fun u_out a =>
        let n := a.1.2 - D.delay a.1.1.1
        let b' := otherColor a.1.1
        let z' := n + D.delay b'.1
        have hnotP : ¬ P (b', z') := by
          dsimp [P, z']
          rw [add_sub_cancel_right]
          have ha : D.selEdge rest.1 n = a.1.1 := a.2
          rw [ha]; exact (otherColor_ne a.1.1).symm
        let otherVal :=
          if hz' : 0 < z' then
            let n' : ℕ+ := ⟨z'.toNat, by omega⟩
            if rest.1 b' (blockOf n') then rest.2.1 b' (blockOf n') ⟨n', blockEnd_pred_lt n', blockOf_le n'⟩
            else u_out ⟨(b', z'), hnotP⟩
          else u_out ⟨(b', z'), hnotP⟩
        Y_in (n + D.delay 0) + otherVal +
          ∑ r : {r : Fin D.m // 2 ≤ r.1}, rest.2.2.2.1 r (n + D.delay r.1.1)
      have hoff_meas : Measurable offset := by
        refine Measurable.of_eval fun a => ?_
        dsimp only [offset]
        refine measurable_sign_add (measurable_sign_add measurable_const ?_) measurable_const
        split_ifs
        · exact measurable_const
        · exact measurable_pi_apply _
        · exact measurable_pi_apply _
      have hmp := fairProd_fiber_shift_mp P offset hoff_meas
      have heq_f : (fun u => shiftU01 Y_in u rest) =
          fun u bz => if h : P bz then u bz + offset (fun j => u j.1) ⟨bz, h⟩ else u bz := by
        funext u bz
        dsimp only [shiftU01, offset, P]
        simp only [hg, ↓reduceIte]
        by_cases hP : D.selEdge rest.1 (bz.2 - D.delay bz.1.1) = bz.1
        · simp only [hP, ↓reduceIte, ↓reduceDIte]
        · simp only [hP, ↓reduceIte, ↓reduceDIte]
      rw [heq_f]
      convert hmp using 1
      funext u bz
      by_cases h : P bz <;> simp [h]
    · have heq_id : (fun u => shiftU01 Y_in u rest) = id := by funext u; simp [shiftU01, hg]
      rw [heq_id]; exact MeasurePreserving.id _
  let μF := flagLaw
  let μWt := Measure.infinitePi fun _ : Fin 2 => Measure.infinitePi fun j : ℕ+ => constSignLaw (BlockIdx j)
  let μU := fairProd (Fin 2 × ℤ)
  let μTail := (Measure.infinitePi fun _ : Fin 2 × ℕ+ => unitMeasure).prod
    ((Measure.infinitePi fun _ : {r : Fin D.m // 2 ≤ r.1} => rawSingleLaw).prod
      (singleCenterLaw.prod (Measure.infinitePi fun _ : {o : D.OffOrbit // o ≠ D.o0} => rawSingleLaw)))
  let toFront : D.IndepRaw → (Fin 2 × ℤ → Sign) × RestIndep :=
    fun r => (r.2.2.1, (r.1, r.2.1, r.2.2.2))
  let fromFront : (Fin 2 × ℤ → Sign) × RestIndep → D.IndepRaw :=
    fun p => (p.2.1, p.2.2.1, p.1, p.2.2.2)
  let μRestIndep : Measure RestIndep := μF.prod (μWt.prod μTail)
  have htoFront_mp : MeasurePreserving toFront D.indepRawLaw (μU.prod μRestIndep) := by
    have a1 := (MeasurePreserving.id μF).prod (mp_prod_assoc_symm μWt μU μTail)
    have a2 := (MeasurePreserving.id μF).prod ((mp_prod_swap μWt μU).prod (MeasurePreserving.id μTail))
    have a3 := (MeasurePreserving.id μF).prod (mp_prod_assoc μU μWt μTail)
    have a4 := mp_prod_assoc_symm μF μU (μWt.prod μTail)
    have a5 := (mp_prod_swap μF μU).prod (MeasurePreserving.id (μWt.prod μTail))
    have a6 := mp_prod_assoc μU μF (μWt.prod μTail)
    have hcomp := a6.comp (a5.comp (a4.comp (a3.comp (a2.comp a1))))
    have hfun : toFront =
        (fun p => (p.1.1, (p.1.2, p.2))) ∘
        (Prod.map Prod.swap id) ∘
        (fun p => ((p.1, p.2.1), p.2.2)) ∘
        (Prod.map id (fun p => (p.1.1, (p.1.2, p.2)))) ∘
        (Prod.map id (Prod.map Prod.swap id)) ∘
        (Prod.map id (fun p => ((p.1, p.2.1), p.2.2))) := by
      funext ⟨f, wt, u, tail⟩; rfl
    rw [hfun]; exact hcomp
  have hfromFront_mp : MeasurePreserving fromFront (μU.prod μRestIndep) D.indepRawLaw := by
    have hmeas : Measurable fromFront :=
      (measurable_fst.comp measurable_snd).prodMk
        ((measurable_fst.comp (measurable_snd.comp measurable_snd)).prodMk
          (measurable_fst.prodMk (measurable_snd.comp (measurable_snd.comp measurable_snd))))
    refine ⟨hmeas, ?_⟩
    rw [← htoFront_mp.map_eq, Measure.map_map hmeas htoFront_mp.measurable]
    have hid : fromFront ∘ toFront = id := by funext ⟨f, wt, u, tail⟩; rfl
    rw [hid, Measure.map_id]
  have hrepIndep_mp : MeasurePreserving (fromFront ∘ (fun p => (shiftU01 Y_in p.1 p.2, p.2)) ∘ toFront)
      D.indepRawLaw D.indepRawLaw :=
    hfromFront_mp.comp ((measurePreserving_prod_fiber_left hshift_meas hshift_fiber_mp).comp htoFront_mp)
  have hcomm : D.replaceStep Y_in ∘ D.assembleIndep =
      D.assembleIndep ∘ (fromFront ∘ (fun p => (shiftU01 Y_in p.1 p.2, p.2)) ∘ toFront) := by
    funext r
    by_cases hg : isGoodFlags (D.delay 0) (D.delay 1) r.1
    · have hgs : D.isGoodSym (D.assembleIndep r) := hg
      apply Prod.ext
      · simp only [Function.comp_apply, replaceStep, hgs, ↓reduceIte]; rfl
      apply Prod.ext
      · funext b z
        set n := z - D.delay b.1
        have hsub : n + D.delay b.1 = z := by ring
        by_cases hsel : D.selEdge r.1 n = b
        · have helig : isEligible r.1 b z = true := by
            have hgn := hg n
            rw [← hsub]
            unfold selEdge at hsel
            split_ifs at hsel with h0
            · rw [← hsel]; exact h0
            · rw [← hsel]
              rcases hgn with h0' | h1'
              · exact absurd h0' h0
              · exact h1'
          have hP01_b : (D.assembleIndep r).2.1 b z = r.2.2.1 (b, z) := by
            unfold assembleIndep
            by_cases hz : 0 < z
            · simp only [hz, ↓reduceDIte]
              unfold isEligible at helig
              simp only [hz, ↓reduceDIte, Bool.not_eq_true'] at helig
              simp only [helig, Bool.false_eq_true, ↓reduceIte]
            · simp only [hz, ↓reduceDIte]
          have hP01_rhs : (D.assembleIndep (fromFront (shiftU01 Y_in r.2.2.1 (r.1, r.2.1, r.2.2.2), (r.1, r.2.1, r.2.2.2)))).2.1 b z =
              shiftU01 Y_in r.2.2.1 (r.1, r.2.1, r.2.2.2) (b, z) := by
            unfold assembleIndep fromFront
            by_cases hz : 0 < z
            · simp only [hz, ↓reduceDIte]
              unfold isEligible at helig
              simp only [hz, ↓reduceDIte, Bool.not_eq_true'] at helig
              simp only [helig, Bool.false_eq_true, ↓reduceIte]
            · simp only [hz, ↓reduceDIte]
          change (D.replaceStep Y_in (D.assembleIndep r)).2.1 b z =
            (D.assembleIndep (fromFront (shiftU01 Y_in r.2.2.1 (r.1, r.2.1, r.2.2.2), (r.1, r.2.1, r.2.2.2)))).2.1 b z
          rw [hP01_rhs]
          have hfl_eq : (D.assembleIndep r).1 = r.1 := rfl
          have hrest_eq : (D.assembleIndep r).2.2.2.1 = r.2.2.2.2.1 := rfl
          dsimp only [replaceStep, shiftU01]
          simp only [hgs, hg, ↓reduceIte, hfl_eq, n, hsel]
          unfold axisStep
          rw [hrest_eq]
          have hsum_01 : (D.assembleIndep r).2.1 ⟨0, by omega⟩ (n + D.delay 0) +
              (D.assembleIndep r).2.1 ⟨1, by omega⟩ (n + D.delay 1) =
              (D.assembleIndep r).2.1 b z +
              (D.assembleIndep r).2.1 (otherColor b) (n + D.delay (otherColor b).1) := by
            fin_cases b <;> simp [otherColor, hsub, add_comm]
          have h2 : Y_in (n + D.delay 0) + (D.assembleIndep r).2.1 ⟨0, by omega⟩ (n + D.delay 0) +
              (D.assembleIndep r).2.1 ⟨1, by omega⟩ (n + D.delay 1) +
              ∑ x : {r : Fin D.m // 2 ≤ r.1}, r.2.2.2.2.1 x (n + D.delay x.1.1) =
              r.2.2.1 (b, z) + (Y_in (n + D.delay 0) +
                (D.assembleIndep r).2.1 (otherColor b) (n + D.delay (otherColor b).1) +
                ∑ x : {r : Fin D.m // 2 ≤ r.1}, r.2.2.2.2.1 x (n + D.delay x.1.1)) := by
            rw [← hP01_b]; linear_combination hsum_01
          rw [h2]; rfl
        · change (D.replaceStep Y_in (D.assembleIndep r)).2.1 b z =
            (D.assembleIndep (fromFront (shiftU01 Y_in r.2.2.1 (r.1, r.2.1, r.2.2.2), (r.1, r.2.1, r.2.2.2)))).2.1 b z
          have hfl_eq : (D.assembleIndep r).1 = r.1 := rfl
          dsimp only [replaceStep]
          simp only [hgs, ↓reduceIte, hfl_eq, n, hsel]
          unfold assembleIndep fromFront shiftU01
          simp only [hg, ↓reduceIte, n, hsel]
      · simp only [Function.comp_apply, replaceStep, hgs, ↓reduceIte]; rfl
    · have hgs : ¬ D.isGoodSym (D.assembleIndep r) := hg
      simp [Function.comp_apply, replaceStep, hgs, shiftU01, hg, fromFront, toFront]
  rw [hcomm, ← Measure.map_map D.measurable_assembleIndep hrepIndep_mp.measurable, hrepIndep_mp.map_eq]

/-- Positive good-period probability under `D.recLaw`. -/
lemma recLaw_isGoodSym_pos : 0 < D.recLaw {s | D.isGoodSym s} := by
  rw [← D.periodRecode_spec.2, Measure.map_apply D.measurable_assembleIndep D.measurableSet_isGoodSym]
  have hpre : D.assembleIndep ⁻¹' {s | D.isGoodSym s} =
      {F | isGoodFlags (D.delay 0) (D.delay 1) F} ×ˢ Set.univ := by
    ext r; simp [assembleIndep, isGoodSym]
  rw [hpre, indepRawLaw, Measure.prod_prod, measure_univ, mul_one]
  exact flagLaw_isGoodFlags_pos (D.delay 0) (D.delay 1)

/-- Finite-interval forward replacement map `forwardL D L Y_0 : (Fin L → D.RecSym) → (Fin L → D.RecSym)`. -/
noncomputable def forwardL : (L : ℕ) → (ℤ → Sign) → (Fin L → D.RecSym) → (Fin L → D.RecSym)
  | 0, _, _ => Fin.elim0
  | L + 1, Y_0, s =>
    Fin.cons (D.replaceStep Y_0 (s 0))
      (forwardL L (D.axisStep Y_0 (s 0)) (fun j => s j.succ))

lemma measurable_forwardL (L : ℕ) :
    Measurable (fun p : (ℤ → Sign) × (Fin L → D.RecSym) => D.forwardL L p.1 p.2) := by
  induction L with
  | zero =>
    refine Measurable.of_eval fun j => j.elim0
  | succ L ih =>
    refine Measurable.of_eval fun j => ?_
    refine Fin.cases ?_ ?_ j
    · simp only [forwardL, Fin.cons_zero]
      exact D.measurable_replaceStep_uncurry.comp
        (measurable_fst.prodMk ((measurable_pi_apply (0 : Fin (L + 1))).comp measurable_snd))
    · intro i
      simp only [forwardL, Fin.cons_succ]
      have hY1 : Measurable (fun p : (ℤ → Sign) × (Fin (L + 1) → D.RecSym) => D.axisStep p.1 (p.2 0)) :=
        D.measurable_axisStep_uncurry.comp
          (measurable_fst.prodMk ((measurable_pi_apply (0 : Fin (L + 1))).comp measurable_snd))
      have hrest : Measurable (fun p : (ℤ → Sign) × (Fin (L + 1) → D.RecSym) => fun j : Fin L => p.2 j.succ) :=
        Measurable.of_eval fun k => (measurable_pi_apply k.succ).comp measurable_snd
      exact ((measurable_pi_apply i).comp ih).comp (hY1.prodMk hrest)

/-- For EVERY `L : ℕ` and EVERY fixed `Y_0`, `forwardL L Y_0` preserves `Measure.infinitePi (fun _ : Fin L => D.recLaw)`. -/
lemma forwardL_mp (L : ℕ) (Y_0 : ℤ → Sign) :
    MeasurePreserving (D.forwardL L Y_0)
      (Measure.infinitePi fun _ : Fin L => D.recLaw)
      (Measure.infinitePi fun _ : Fin L => D.recLaw) := by
  induction L generalizing Y_0 with
  | zero =>
    have hm0 : Measurable (D.forwardL 0 Y_0) :=
      (D.measurable_forwardL 0).comp ((measurable_const (a := Y_0)).prodMk measurable_id)
    refine ⟨hm0, ?_⟩
    have : IsProbabilityMeasure (Measure.map (D.forwardL 0 Y_0) (Measure.infinitePi fun _ : Fin 0 => D.recLaw)) := by
      constructor
      rw [Measure.map_apply hm0 MeasurableSet.univ, Set.preimage_univ, measure_univ]
    refine Measure.eq_infinitePi (μ := fun _ : Fin 0 => D.recLaw) fun s t _ => ?_
    have hs : s = ∅ := Finset.eq_empty_of_isEmpty s
    subst hs; simp
  | succ L ih =>
    let splitHead : (Fin (L + 1) → D.RecSym) → D.RecSym × (Fin L → D.RecSym) :=
      fun s => (s 0, fun j => s j.succ)
    let consHead : D.RecSym × (Fin L → D.RecSym) → (Fin (L + 1) → D.RecSym) :=
      fun p => Fin.cons p.1 p.2
    have hcons_meas : Measurable consHead :=
      Measurable.of_eval fun j => Fin.cases measurable_fst (fun i => (measurable_pi_apply i).comp measurable_snd) j
    have hsplit_meas : Measurable splitHead :=
      (measurable_pi_apply (0 : Fin (L + 1))).prodMk
        (Measurable.of_eval fun j => measurable_pi_apply j.succ)
    have hcons_mp : MeasurePreserving consHead
        (D.recLaw.prod (Measure.infinitePi fun _ : Fin L => D.recLaw))
        (Measure.infinitePi fun _ : Fin (L + 1) => D.recLaw) := by
      refine ⟨hcons_meas, ?_⟩
      have : IsProbabilityMeasure (Measure.map consHead (D.recLaw.prod (Measure.infinitePi fun _ : Fin L => D.recLaw))) := by
        constructor
        rw [Measure.map_apply hcons_meas MeasurableSet.univ, Set.preimage_univ, measure_univ]
      refine Measure.eq_infinitePi (μ := fun _ : Fin (L + 1) => D.recLaw) fun s t ht => ?_
      rw [Measure.map_apply hcons_meas (MeasurableSet.pi s.countable_toSet ht)]
      let sTail : Finset (Fin L) := Finset.univ.filter fun j => j.succ ∈ s
      let t0 : Set D.RecSym := if (0 : Fin (L + 1)) ∈ s then t 0 else Set.univ
      have hpre : consHead ⁻¹' Set.pi (s : Set (Fin (L + 1))) t =
          t0 ×ˢ Set.pi (sTail : Set (Fin L)) (fun j => t j.succ) := by
        ext ⟨s0, srest⟩
        simp only [Set.mem_preimage, Set.mem_pi, Finset.mem_coe, Set.mem_prod, consHead, t0, sTail,
          Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · intro h
          refine ⟨?_, fun j hj => h j.succ hj⟩
          split_ifs with h0
          · exact h 0 h0
          · trivial
        · rintro ⟨h0, hrest⟩ j hj
          revert hj
          refine Fin.cases ?_ ?_ j
          · intro hj; simp only [Fin.cons_zero]; simpa [hj] using h0
          · intro k hj; exact hrest k hj
      rw [hpre, Measure.prod_prod,
        Measure.infinitePi_pi (μ := fun _ : Fin L => D.recLaw) (fun j hj => ht j.succ (Finset.mem_filter.mp hj).2)]
      have hprod_tail : (∏ j ∈ sTail, D.recLaw (t j.succ)) = ∏ j ∈ s.erase 0, D.recLaw (t j) :=
        Finset.prod_bij (fun j _ => j.succ)
          (fun j hj => Finset.mem_erase.mpr ⟨Fin.succ_ne_zero j, (Finset.mem_filter.mp hj).2⟩)
          (fun _ _ _ _ h => Fin.succ_injective _ h)
          (fun j hj => by
            rcases Finset.mem_erase.mp hj with ⟨hne, hjs⟩
            exact ⟨j.pred hne, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using hjs⟩, by simp⟩)
          (fun _ _ => rfl)
      rw [hprod_tail]
      by_cases h0 : (0 : Fin (L + 1)) ∈ s
      · simp only [t0, h0, ↓reduceIte]
        exact Finset.mul_prod_erase s (fun j => D.recLaw (t j)) h0
      · simp only [t0, h0, ↓reduceIte, measure_univ, one_mul, Finset.erase_eq_of_notMem h0]
    have hsplit_mp : MeasurePreserving splitHead
        (Measure.infinitePi fun _ : Fin (L + 1) => D.recLaw)
        (D.recLaw.prod (Measure.infinitePi fun _ : Fin L => D.recLaw)) := by
      refine ⟨hsplit_meas, ?_⟩
      rw [← hcons_mp.map_eq, Measure.map_map hsplit_meas hcons_meas]
      have hid : splitHead ∘ consHead = id := by funext ⟨a, b⟩; rfl
      rw [hid, Measure.map_id]
    have hstep1 : MeasurePreserving
        (fun p : D.RecSym × (Fin L → D.RecSym) => (p.1, D.forwardL L (D.axisStep Y_0 p.1) p.2))
        (D.recLaw.prod (Measure.infinitePi fun _ : Fin L => D.recLaw))
        (D.recLaw.prod (Measure.infinitePi fun _ : Fin L => D.recLaw)) :=
      measurePreserving_prod_fiber_right
        (G := fun (s0 : D.RecSym) (srest : Fin L → D.RecSym) => D.forwardL L (D.axisStep Y_0 s0) srest)
        ((D.measurable_forwardL L).comp
          ((D.measurable_axisStep_uncurry.comp ((measurable_const (a := Y_0)).prodMk measurable_fst)).prodMk measurable_snd))
        (fun s0 => ih (D.axisStep Y_0 s0))
    have hstep2 := (D.replaceStep_mp Y_0).prod (MeasurePreserving.id (Measure.infinitePi fun _ : Fin L => D.recLaw))
    have hall := hcons_mp.comp (hstep2.comp (hstep1.comp hsplit_mp))
    have heq_f : D.forwardL (L + 1) Y_0 =
        consHead ∘ (Prod.map (D.replaceStep Y_0) id) ∘
          (fun p : D.RecSym × (Fin L → D.RecSym) => (p.1, D.forwardL L (D.axisStep Y_0 p.1) p.2)) ∘
          splitHead := by
      funext s; rfl
    rw [heq_f]; exact hall

/-- The Bernoulli encoding map `φ : SignSpace 2 → ℤ → D.RecSym`. -/
noncomputable def phi (x : SignSpace 2) (t : ℤ) : D.RecSym :=
  D.replaceStep (D.YAt t x) (D.periodRecode (fun u z => parity (D.centerEquiv.symm (t, u)) z x))

lemma measurable_phi : Measurable D.phi := by
  refine Measurable.of_eval fun t => ?_
  have hY : Measurable (fun x : SignSpace 2 => D.YAt t x) :=
    Measurable.of_eval fun n => measurable_pi_apply (D.iLast, D.w ^ t * (gen D.iLast) ^ n)
  have hraw : Measurable (fun x : SignSpace 2 => fun u z => parity (D.centerEquiv.symm (t, u)) z x) :=
    Measurable.of_eval fun u => Measurable.of_eval fun z => measurable_parity (D.centerEquiv.symm (t, u)) z
  exact D.measurable_replaceStep_uncurry.comp (hY.prodMk (D.measurable_periodRecode.comp hraw))

/-- Exact equivariance: `D.phi (shiftAct D.w x) = fun t => D.phi x (t - 1)`. -/
lemma phi_shiftAct (x : SignSpace 2) :
    D.phi (shiftAct D.w x) = fun t => D.phi x (t - 1) := by
  funext t
  unfold phi
  have hY : D.YAt t (shiftAct D.w x) = D.YAt (t - 1) x := by
    funext n
    unfold YAt shiftAct
    congr 2
    rw [← mul_assoc, show D.w⁻¹ = D.w ^ (-1 : ℤ) from (zpow_neg_one D.w).symm, ← zpow_add]
    congr 2; ring
  have hP : (fun u z => parity (D.centerEquiv.symm (t, u)) z (shiftAct D.w x)) =
      (fun u z => parity (D.centerEquiv.symm (t - 1, u)) z x) := by
    funext u z
    unfold parity shiftAct
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← mul_assoc, D.centerEquiv_symm_shift]
  rw [hY, hP]

/-- `D.phi` pushes `mu (k := 2)` to `Measure.infinitePi (fun _ : ℤ => D.recLaw)`. -/
lemma phi_mp : MeasurePreserving D.phi (mu (k := 2) (by omega)) (Measure.infinitePi fun _ : ℤ => D.recLaw) := by
  refine ⟨D.measurable_phi, ?_⟩
  have : IsProbabilityMeasure (Measure.map D.phi (mu (k := 2) (by omega))) := by
    constructor
    rw [Measure.map_apply D.measurable_phi MeasurableSet.univ, Set.preimage_univ, measure_univ]
  refine Measure.eq_infinitePi (μ := fun _ : ℤ => D.recLaw) fun s t ht => ?_
  by_cases hs : s = ∅
  · subst hs; simp
  · rcases Finset.ne_empty_iff_nonempty.mp hs with hne
    let a : ℤ := s.min' hne
    let b : ℤ := s.max' hne
    let L : ℕ := (b - a).toNat + 1
    have hmem_range : ∀ z ∈ s, a ≤ z ∧ z < a + (L : ℤ) := fun z hz => by
      have h1 : a ≤ z := Finset.min'_le s z hz
      have h2 : z ≤ b := Finset.le_max' s z hz
      have h3 : a ≤ b := le_trans h1 h2
      dsimp [L]; omega
    let slicePhi (x : SignSpace 2) (j : Fin L) : D.RecSym := D.phi x (a + (j.1 : ℤ))
    have hslice_mp : MeasurePreserving slicePhi (mu (k := 2) (by omega))
        (Measure.infinitePi fun _ : Fin L => D.recLaw) := by
      have hline := measurePreserving_lineSplitAt D.iLast (D.w ^ a)
      let extractRaw (P : FreeGen 2 → ℤ → Sign) (j : Fin L) : D.PeriodRaw :=
        fun u z => P (D.centerEquiv.symm (a + (j.1 : ℤ), u)) z
      have hextract_mp : MeasurePreserving extractRaw allParityLaw
          (Measure.infinitePi fun _ : Fin L => D.rawPeriodLaw) := by
        rw [allParityLaw_eq_infinitePi]
        have hreidx : MeasurePreserving (MeasurableEquiv.piCongrLeft (fun _ => ℤ → Sign) D.centerEquiv)
            (Measure.infinitePi fun _ : FreeGen 2 => rawSingleLaw)
            (Measure.infinitePi fun _ : ℤ × (Fin D.m ⊕ D.OffOrbit) => rawSingleLaw) :=
          ⟨(MeasurableEquiv.piCongrLeft _ D.centerEquiv).measurable,
            Measure.infinitePi_map_piCongrLeft (μ := fun _ => rawSingleLaw) D.centerEquiv⟩
        have hcurry : MeasurePreserving (fun (f : ℤ × (Fin D.m ⊕ D.OffOrbit) → ℤ → Sign) (t : ℤ) u => f (t, u))
            (Measure.infinitePi fun _ : ℤ × (Fin D.m ⊕ D.OffOrbit) => rawSingleLaw)
            (Measure.infinitePi fun _ : ℤ => D.rawPeriodLaw) :=
          ⟨Measurable.of_eval fun t => Measurable.of_eval fun u => measurable_pi_apply (t, u),
            infinitePi_map_curry rawSingleLaw⟩
        have hres : MeasurePreserving (fun (f : ℤ → D.PeriodRaw) (j : Fin L) => f (a + (j.1 : ℤ)))
            (Measure.infinitePi fun _ : ℤ => D.rawPeriodLaw)
            (Measure.infinitePi fun _ : Fin L => D.rawPeriodLaw) := by
          have hm : Measurable (fun (f : ℤ → D.PeriodRaw) (j : Fin L) => f (a + (j.1 : ℤ))) :=
            Measurable.of_eval fun j => measurable_pi_apply (a + (j.1 : ℤ))
          refine ⟨hm, ?_⟩
          have : IsProbabilityMeasure (Measure.map (fun (f : ℤ → D.PeriodRaw) (j : Fin L) => f (a + (j.1 : ℤ)))
              (Measure.infinitePi fun _ : ℤ => D.rawPeriodLaw)) := by
            constructor
            rw [Measure.map_apply hm MeasurableSet.univ, Set.preimage_univ, measure_univ]
          refine Measure.eq_infinitePi (μ := fun _ : Fin L => D.rawPeriodLaw) fun s' t' ht' => ?_
          rw [Measure.map_apply hm (MeasurableSet.pi s'.countable_toSet ht')]
          let sZ : Finset ℤ := s'.image (fun j : Fin L => a + (j.1 : ℤ))
          have hinj : Function.Injective (fun j : Fin L => a + (j.1 : ℤ)) := fun j₁ j₂ h =>
            Fin.ext (by dsimp only at h; omega)
          let tZ (z : ℤ) : Set D.PeriodRaw :=
            if h : ∃ j : Fin L, a + (j.1 : ℤ) = z then t' (Classical.choose h) else Set.univ
          have hpre : (fun (f : ℤ → D.PeriodRaw) (j : Fin L) => f (a + (j.1 : ℤ))) ⁻¹'
              Set.pi (s' : Set (Fin L)) t' = Set.pi (sZ : Set ℤ) tZ := by
            ext f
            simp only [Set.mem_preimage, Set.mem_pi, Finset.mem_coe, sZ, Finset.mem_image, tZ]
            constructor
            · rintro hf z ⟨j, hj, rfl⟩
              have hex : ∃ j' : Fin L, a + (j'.1 : ℤ) = a + (j.1 : ℤ) := ⟨j, rfl⟩
              simp only [hex, ↓reduceDIte]
              have hch : Classical.choose hex = j := hinj (Classical.choose_spec hex)
              rw [hch]; exact hf j hj
            · intro hf j hj
              have h1 := hf (a + (j.1 : ℤ)) ⟨j, hj, rfl⟩
              have hex : ∃ j' : Fin L, a + (j'.1 : ℤ) = a + (j.1 : ℤ) := ⟨j, rfl⟩
              simp only [hex, ↓reduceDIte] at h1
              have hch : Classical.choose hex = j := hinj (Classical.choose_spec hex)
              rwa [hch] at h1
          rw [hpre, Measure.infinitePi_pi (μ := fun _ : ℤ => D.rawPeriodLaw) (fun z hz => by
            rcases Finset.mem_image.mp hz with ⟨j, hj, rfl⟩
            have hex : ∃ j' : Fin L, a + (j'.1 : ℤ) = a + (j.1 : ℤ) := ⟨j, rfl⟩
            dsimp [tZ]; simp only [hex, ↓reduceDIte]
            rw [hinj (Classical.choose_spec hex)]; exact ht' j hj)]
          rw [Finset.prod_image (fun j₁ _ j₂ _ h => hinj h)]
          refine Finset.prod_congr rfl fun j _ => ?_
          have hex : ∃ j' : Fin L, a + (j'.1 : ℤ) = a + (j.1 : ℤ) := ⟨j, rfl⟩
          dsimp [tZ]; simp only [hex, ↓reduceDIte, hinj (Classical.choose_spec hex)]
        have hall := hres.comp (hcurry.comp hreidx)
        have hfun : extractRaw =
            (fun (f : ℤ → D.PeriodRaw) (j : Fin L) => f (a + (j.1 : ℤ))) ∘
            (fun (f : ℤ × (Fin D.m ⊕ D.OffOrbit) → ℤ → Sign) (t : ℤ) u => f (t, u)) ∘
            (MeasurableEquiv.piCongrLeft (fun _ => ℤ → Sign) D.centerEquiv) := by
          funext P j u z
          simp [extractRaw, MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft]
        rw [hfun]; exact hall
      have hrec_L := infinitePi_map_pi_fun (I := Fin L) (fun _ => D.rawPeriodLaw) (fun _ => D.recLaw)
        (fun _ => D.periodRecode) (fun _ => ⟨D.measurable_periodRecode, rfl⟩)
      have hpair_mp := ((MeasurePreserving.id (fairProd ℤ)).prod (hrec_L.comp hextract_mp)).comp hline
      have hfwd_mp : MeasurePreserving (fun p : (ℤ → Sign) × (Fin L → D.RecSym) => D.forwardL L p.1 p.2)
          ((fairProd ℤ).prod (Measure.infinitePi fun _ : Fin L => D.recLaw))
          (Measure.infinitePi fun _ : Fin L => D.recLaw) :=
        measurePreserving_snd.comp
          (measurePreserving_prod_fiber_right (D.measurable_forwardL L) (fun Y0 => D.forwardL_mp L Y0))
      have hslice_eq : ∀ (x : SignSpace 2) (k : ℕ) (a0 : ℤ),
          (fun j : Fin k => D.phi x (a0 + (j.1 : ℤ))) =
          D.forwardL k (D.YAt a0 x) (fun j : Fin k =>
            D.periodRecode (fun u z => parity (D.centerEquiv.symm (a0 + (j.1 : ℤ), u)) z x)) := by
        intro x k
        induction k with
        | zero => intro a0; funext j; exact j.elim0
        | succ k ih =>
          intro a0
          funext j
          refine Fin.cases ?_ ?_ j
          · simp [forwardL, phi]
          · intro i
            simp only [forwardL, Fin.cons_succ]
            have hstep_Y : D.axisStep (D.YAt a0 x)
                (D.periodRecode (fun u z => parity (D.centerEquiv.symm (a0 + 0, u)) z x)) =
                D.YAt (a0 + 1) x := by
              funext n
              rw [D.axis_propagation x a0 n]
              unfold axisStep periodRecode
              have hsplit_m : (∑ r : Fin D.m, parity (D.axCenter a0 r) (n + D.delay r.1) x) =
                  parity (D.axCenter a0 ⟨0, by have := D.hm2; omega⟩) (n + D.delay 0) x +
                  parity (D.axCenter a0 ⟨1, by have := D.hm2; omega⟩) (n + D.delay 1) x +
                  ∑ r : {r : Fin D.m // 2 ≤ r.1}, parity (D.axCenter a0 r.1) (n + D.delay r.1.1) x := by
                have hm2 := D.hm2
                let r0 : Fin D.m := ⟨0, by omega⟩
                let r1 : Fin D.m := ⟨1, by omega⟩
                have hne01 : r1 ≠ r0 := fun h => by have := congrArg Fin.val h; simp [r0, r1] at this
                rw [← Finset.add_sum_erase _ _ (Finset.mem_univ r0),
                  ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hne01, Finset.mem_univ r1⟩),
                  ← add_assoc]
                congr 1
                refine (Finset.sum_bij (fun (r : {r : Fin D.m // 2 ≤ r.1}) _ => r.1)
                  (fun r _ => Finset.mem_erase.mpr ⟨fun h => by
                    have hval : r.1.1 = 1 := congrArg Fin.val h
                    have hr2 := r.2; omega,
                    Finset.mem_erase.mpr ⟨fun h => by
                      have hval : r.1.1 = 0 := congrArg Fin.val h
                      have hr2 := r.2; omega, Finset.mem_univ _⟩⟩)
                  (fun _ _ _ _ h => Subtype.ext h)
                  (fun r hr => by
                    have h1 := (Finset.mem_erase.mp hr).1
                    have h0 := (Finset.mem_erase.mp (Finset.mem_erase.mp hr).2).1
                    have hge2 : 2 ≤ r.1 := by
                      have hne1 : r.1 ≠ 1 := fun h => h1 (Fin.ext h)
                      have hne0 : r.1 ≠ 0 := fun h => h0 (Fin.ext h)
                      omega
                    exact ⟨⟨r, hge2⟩, Finset.mem_univ _, rfl⟩)
                  (fun _ _ => rfl)).symm
              rw [hsplit_m, ← add_assoc, ← add_assoc]
              congr 1
              · congr 1
                · congr 1
                  change parity (D.centerEquiv.symm (a0 + 0, Sum.inl (D.fin2ToM ⟨0, by omega⟩))) (n + D.delay 0) x =
                    parity (D.axCenter a0 ⟨0, by have := D.hm2; omega⟩) (n + D.delay 0) x
                  rw [add_zero]; rfl
                · change parity (D.centerEquiv.symm (a0 + 0, Sum.inl (D.fin2ToM ⟨1, by omega⟩))) (n + D.delay 1) x =
                    parity (D.axCenter a0 ⟨1, by have := D.hm2; omega⟩) (n + D.delay 1) x
                  rw [add_zero]; rfl
              · refine Finset.sum_congr rfl fun r _ => by
                  change parity (D.centerEquiv.symm (a0 + 0, Sum.inl r.1)) (n + D.delay r.1.1) x =
                    parity (D.axCenter a0 r.1) (n + D.delay r.1.1) x
                  rw [add_zero, D.centerEquiv_symm_inl]
            simp only [Fin.val_zero, Nat.cast_zero]
            rw [hstep_Y]
            have hih := congrFun (ih (a0 + 1)) i
            have hadd_i : a0 + ((i.succ.1 : ℤ)) = (a0 + 1) + (i.1 : ℤ) := by
              simp only [Fin.val_succ]; push_cast; ring
            rw [hadd_i, hih]
            congr 1; funext j'
            have hadd_j : (a0 + 1) + (j'.1 : ℤ) = a0 + ((j'.succ.1 : ℤ)) := by
              simp only [Fin.val_succ]; push_cast; ring
            simp only [hadd_j]
      have hcomp_slice : slicePhi =
          (fun p : (ℤ → Sign) × (Fin L → D.RecSym) => D.forwardL L p.1 p.2) ∘
          (Prod.map id ((fun (f : Fin L → D.PeriodRaw) j => D.periodRecode (f j)) ∘ extractRaw)) ∘
          lineSplitAt D.iLast (D.w ^ a) := by
        funext x; exact hslice_eq x L a
      rw [hcomp_slice]
      exact hfwd_mp.comp hpair_mp
    rw [Measure.map_apply D.measurable_phi (MeasurableSet.pi s.countable_toSet ht)]
    let sL : Finset (Fin L) := Finset.univ.filter (fun j : Fin L => a + (j.1 : ℤ) ∈ s)
    have hpre : D.phi ⁻¹' Set.pi (s : Set ℤ) t =
        slicePhi ⁻¹' Set.pi (sL : Set (Fin L)) (fun j => t (a + (j.1 : ℤ))) := by
      ext x
      simp only [Set.mem_preimage, Set.mem_pi, Finset.mem_coe, sL, Finset.mem_filter,
        Finset.mem_univ, true_and, slicePhi]
      constructor
      · intro hx j hj; exact hx (a + (j.1 : ℤ)) hj
      · intro hx z hz
        rcases hmem_range z hz with ⟨h1, h2⟩
        let j : Fin L := ⟨(z - a).toNat, by omega⟩
        have hjz : a + (j.1 : ℤ) = z := by dsimp [j]; omega
        rw [← hjz]; exact hx j (by rwa [hjz])
    rw [hpre, hslice_mp.measure_preimage
      (MeasurableSet.pi sL.countable_toSet fun j hj => ht _ (Finset.mem_filter.mp hj).2).nullMeasurableSet,
      Measure.infinitePi_pi (μ := fun _ : Fin L => D.recLaw) (fun j hj => ht _ (Finset.mem_filter.mp hj).2)]
    refine Finset.prod_bij (fun j _ => a + (j.1 : ℤ))
      (fun j hj => (Finset.mem_filter.mp hj).2)
      (fun j₁ _ j₂ _ h => Fin.ext (by omega))
      (fun z hz => by
        rcases hmem_range z hz with ⟨h1, h2⟩
        refine ⟨⟨(z - a).toNat, by omega⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
            change a + ((z - a).toNat : ℤ) ∈ s
            rwa [Int.toNat_of_nonneg (by omega), add_sub_cancel]⟩,
          by change a + ((z - a).toNat : ℤ) = z; omega⟩)
      (fun _ _ => rfl)

/-- Propagate an incoming line forward across `k` bad periods. -/
noncomputable def propagateBad : (k : ℕ) → (ℤ → Sign) → (ℤ → D.RecSym) → ℤ → (ℤ → Sign)
  | 0, Y, _, _ => Y
  | k + 1, Y, ω, s => propagateBad k (D.axisStep Y (ω s)) ω (s + 1)

lemma measurable_propagateBad (k : ℕ) (s : ℤ) :
    Measurable (fun p : (ℤ → Sign) × (ℤ → D.RecSym) => D.propagateBad k p.1 p.2 s) := by
  induction k generalizing s with
  | zero => exact measurable_fst
  | succ k ih =>
    have hstep : Measurable (fun p : (ℤ → Sign) × (ℤ → D.RecSym) =>
        (D.axisStep p.1 (p.2 s), p.2)) :=
      (D.measurable_axisStep_uncurry.comp (measurable_fst.prodMk ((measurable_pi_apply s).comp measurable_snd))).prodMk
        measurable_snd
    exact (ih (s + 1)).comp hstep

noncomputable def recoverY (ω : ℤ → D.RecSym) (t : ℤ) : ℤ → Sign :=
  if h : ∃ k : ℕ, D.isGoodSym (ω (t - 1 - (k : ℤ))) then
    let k := Nat.find h
    D.propagateBad k (D.readOutgoing (ω (t - 1 - (k : ℤ)))) ω (t - (k : ℤ))
  else fun _ => 0

lemma measurable_recoverY (t : ℤ) : Measurable (fun ω : ℤ → D.RecSym => D.recoverY ω t) := by
  let E (k : ℕ) : Set (ℤ → D.RecSym) :=
    {ω | D.isGoodSym (ω (t - 1 - (k : ℤ))) ∧ ∀ j < k, ¬ D.isGoodSym (ω (t - 1 - (j : ℤ)))}
  have hE_meas : ∀ k : ℕ, MeasurableSet (E k) := fun k => by
    have h1 : MeasurableSet {ω : ℤ → D.RecSym | D.isGoodSym (ω (t - 1 - (k : ℤ)))} :=
      (measurable_pi_apply (t - 1 - (k : ℤ)) : Measurable (fun ω : ℤ → D.RecSym => ω _)) D.measurableSet_isGoodSym
    have h2 : MeasurableSet {ω : ℤ → D.RecSym | ∀ j < k, ¬ D.isGoodSym (ω (t - 1 - (j : ℤ)))} := by
      have : {ω : ℤ → D.RecSym | ∀ j < k, ¬ D.isGoodSym (ω (t - 1 - (j : ℤ)))} =
          ⋂ j : Fin k, {ω : ℤ → D.RecSym | ¬ D.isGoodSym (ω (t - 1 - (j.1 : ℤ)))} := by
        ext ω; simp only [Set.mem_ofPred_eq, Set.mem_iInter]
        exact ⟨fun h j => h j.1 j.isLt, fun h j hj => h ⟨j, hj⟩⟩
      rw [this]
      exact MeasurableSet.iInter fun j =>
        ((measurable_pi_apply (t - 1 - (j.1 : ℤ)) : Measurable (fun ω : ℤ → D.RecSym => ω _)) D.measurableSet_isGoodSym).compl
    exact h1.inter h2
  let f (k : ℕ) (ω : ℤ → D.RecSym) : ℤ → Sign :=
    D.propagateBad k (D.readOutgoing (ω (t - 1 - (k : ℤ)))) ω (t - (k : ℤ))
  have hf_meas : ∀ k : ℕ, Measurable (f k) := fun k => by
    have hread : Measurable (fun ω : ℤ → D.RecSym => D.readOutgoing (ω (t - 1 - (k : ℤ)))) := by
      refine Measurable.of_eval fun n => ?_
      have hsel_m : Measurable (fun ω : ℤ → D.RecSym => D.selEdge (ω (t - 1 - (k : ℤ))).1 n) :=
        (D.measurable_selEdge n).comp (measurable_fst.comp (measurable_pi_apply (t - 1 - (k : ℤ))))
      have heq_r : (fun ω : ℤ → D.RecSym => D.readOutgoing (ω (t - 1 - (k : ℤ))) n) =
          fun ω => if D.selEdge (ω (t - 1 - (k : ℤ))).1 n = ⟨0, by omega⟩ then
            (ω (t - 1 - (k : ℤ))).2.1 ⟨0, by omega⟩ (n + D.delay 0)
          else (ω (t - 1 - (k : ℤ))).2.1 ⟨1, by omega⟩ (n + D.delay 1) := by
        funext ω; unfold readOutgoing
        generalize D.selEdge (ω (t - 1 - (k : ℤ))).1 n = b0
        fin_cases b0 <;> simp
      rw [heq_r]
      refine Measurable.ite (hsel_m (MeasurableSet.singleton (⟨0, by omega⟩ : Fin 2))) ?_ ?_
      · exact (measurable_pi_apply (n + D.delay 0)).comp ((measurable_pi_apply (⟨0, by omega⟩ : Fin 2)).comp
          (measurable_fst.comp (measurable_snd.comp (measurable_pi_apply (t - 1 - (k : ℤ))))))
      · exact (measurable_pi_apply (n + D.delay 1)).comp ((measurable_pi_apply (⟨1, by omega⟩ : Fin 2)).comp
          (measurable_fst.comp (measurable_snd.comp (measurable_pi_apply (t - 1 - (k : ℤ))))))
    exact (D.measurable_propagateBad k (t - (k : ℤ))).comp (hread.prodMk measurable_id)
  intro S hS
  have hpre : (fun ω : ℤ → D.RecSym => D.recoverY ω t) ⁻¹' S =
      (⋃ k : ℕ, E k ∩ f k ⁻¹' S) ∪ ((⋃ k : ℕ, E k)ᶜ ∩ (fun _ => (fun _ : ℤ => (0 : Sign))) ⁻¹' S) := by
    ext ω
    simp only [Set.mem_preimage, Set.mem_union, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_compl_iff]
    by_cases h : ∃ k : ℕ, D.isGoodSym (ω (t - 1 - (k : ℤ)))
    · set k := Nat.find h
      have hkE : ω ∈ E k := ⟨Nat.find_spec h, fun j hj => Nat.find_min h hj⟩
      have huniq : ∀ k', ω ∈ E k' → k' = k := fun k' hk' => by
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · exact hkE.2 k' hlt hk'.1
        · exact hk'.2 k hgt hkE.1
      have hrec_eq : D.recoverY ω t = f k ω := by simp [recoverY, h, k, f]
      rw [hrec_eq]
      constructor
      · intro hS'; exact Or.inl ⟨k, hkE, hS'⟩
      · rintro (⟨k', hk', hS'⟩ | ⟨hnot, _⟩)
        · rwa [← huniq k' hk']
        · exact absurd ⟨k, hkE⟩ hnot
    · have hrec_eq : D.recoverY ω t = fun _ => 0 := by simp [recoverY, h]
      rw [hrec_eq]
      have hnotE : ¬ ∃ k, ω ∈ E k := fun ⟨k, hk⟩ => h ⟨k, hk.1⟩
      constructor
      · intro hS'; exact Or.inr ⟨hnotE, hS'⟩
      · rintro (⟨k, hk, _⟩ | ⟨_, hS'⟩)
        · exact absurd ⟨k, hk⟩ hnotE
        · exact hS'
  rw [hpre]
  exact (MeasurableSet.iUnion fun k => (hE_meas k).inter (hf_meas k hS)).union
    ((MeasurableSet.iUnion hE_meas).compl.inter (measurable_const hS))

/-- The inverse decoding map `ψ : (ℤ → D.RecSym) → SignSpace 2`. -/
noncomputable def psi (ω : ℤ → D.RecSym) : SignSpace 2 :=
  let Y0 : ℤ → Sign := D.recoverY ω 0
  let P_all : FreeGen 2 → ℤ → Sign := fun g =>
    let tu := D.centerEquiv g
    D.periodUnrecode (D.replaceStep (D.recoverY ω tu.1) (ω tu.1)) tu.2
  lineRecover D.iLast Y0 P_all

lemma measurable_psi : Measurable D.psi := by
  have hY0 : Measurable (fun ω : ℤ → D.RecSym => D.recoverY ω 0) := D.measurable_recoverY 0
  have hP : Measurable (fun ω : ℤ → D.RecSym => fun g : FreeGen 2 =>
      D.periodUnrecode (D.replaceStep (D.recoverY ω (D.centerEquiv g).1) (ω (D.centerEquiv g).1))
        (D.centerEquiv g).2) := by
    refine Measurable.of_eval fun g => ?_
    set tu := D.centerEquiv g
    exact (measurable_pi_apply tu.2).comp (D.measurable_periodUnrecode.comp
      (D.measurable_replaceStep_uncurry.comp ((D.measurable_recoverY tu.1).prodMk (measurable_pi_apply tu.1))))
  exact (measurable_lineRecover D.iLast).comp (hY0.prodMk hP)

/-- Almost-sure inversion `ψ (φ x) = x` and full Bernoulli isomorphism for `shiftAct D.w`. -/
theorem isBernoulliTransform_shiftAct_w :
    IsBernoulliTransform (shiftAct D.w) (mu (k := 2) (by omega)) := by
  have hk2 : 2 ≤ 2 := le_rfl
  let _ : StandardBorelSpace D.RecSym := D.standardBorel_recSym
  have hpsi_phi : ∀ᵐ x ∂(mu hk2), D.psi (D.phi x) = x := by
    have hev1 : ∀ᵐ x ∂(mu hk2), ∀ t : ℤ, ∃ k : ℕ, D.isGoodSym (D.phi x (t - 1 - (k : ℤ))) :=
      D.phi_mp.quasiMeasurePreserving.ae
        (ae_exists_good_past D.recLaw D.measurableSet_isGoodSym D.recLaw_isGoodSym_pos)
    have hev2 : ∀ᵐ x ∂(mu hk2), ∀ t : ℤ,
        D.periodUnrecode (D.periodRecode (fun u z => parity (D.centerEquiv.symm (t, u)) z x)) =
          fun u z => parity (D.centerEquiv.symm (t, u)) z x := by
      rw [ae_all_iff]
      intro t
      have hraw_mp : MeasurePreserving (fun x : SignSpace 2 => fun u z => parity (D.centerEquiv.symm (t, u)) z x)
          (mu hk2) D.rawPeriodLaw := by
        have hline := measurePreserving_lineSplitAt D.iLast 1
        have hpar : MeasurePreserving (fun x : SignSpace 2 => fun g n => parity g n x) (mu hk2) allParityLaw :=
          measurePreserving_snd.comp hline
        rw [allParityLaw_eq_infinitePi] at hpar
        have hreidx : MeasurePreserving (MeasurableEquiv.piCongrLeft (fun _ => ℤ → Sign) D.centerEquiv)
            (Measure.infinitePi fun _ : FreeGen 2 => rawSingleLaw)
            (Measure.infinitePi fun _ : ℤ × (Fin D.m ⊕ D.OffOrbit) => rawSingleLaw) :=
          ⟨(MeasurableEquiv.piCongrLeft _ D.centerEquiv).measurable,
            Measure.infinitePi_map_piCongrLeft (μ := fun _ => rawSingleLaw) D.centerEquiv⟩
        have hcurry : MeasurePreserving (fun (f : ℤ × (Fin D.m ⊕ D.OffOrbit) → ℤ → Sign) (t' : ℤ) u => f (t', u))
            (Measure.infinitePi fun _ : ℤ × (Fin D.m ⊕ D.OffOrbit) => rawSingleLaw)
            (Measure.infinitePi fun _ : ℤ => D.rawPeriodLaw) :=
          ⟨Measurable.of_eval fun t' => Measurable.of_eval fun u => measurable_pi_apply (t', u),
            infinitePi_map_curry rawSingleLaw⟩
        have heval := measurePreserving_infinitePi_eval (fun _ : ℤ => D.rawPeriodLaw) t
        have hall := heval.comp (hcurry.comp (hreidx.comp hpar))
        have hfun : (fun x : SignSpace 2 => fun u z => parity (D.centerEquiv.symm (t, u)) z x) =
            (fun (f : ℤ → D.PeriodRaw) => f t) ∘
            (fun (f : ℤ × (Fin D.m ⊕ D.OffOrbit) → ℤ → Sign) (t' : ℤ) u => f (t', u)) ∘
            (MeasurableEquiv.piCongrLeft (fun _ => ℤ → Sign) D.centerEquiv) ∘
            (fun x : SignSpace 2 => fun g n => parity g n x) := by
          funext x u z
          simp [MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft]
        rw [hfun]; exact hall
      exact hraw_mp.quasiMeasurePreserving.ae D.periodRecode_spec.1
    filter_upwards [hev1, hev2] with x hx1 hx2
    have hstep_Y : ∀ s : ℤ,
        D.axisStep (D.YAt s x) (D.periodRecode (fun u z => parity (D.centerEquiv.symm (s, u)) z x)) =
          D.YAt (s + 1) x := by
      intro s; funext n
      rw [D.axis_propagation x s n]
      unfold axisStep periodRecode
      have hsplit_m : (∑ r : Fin D.m, parity (D.axCenter s r) (n + D.delay r.1) x) =
          parity (D.axCenter s ⟨0, by have := D.hm2; omega⟩) (n + D.delay 0) x +
          parity (D.axCenter s ⟨1, by have := D.hm2; omega⟩) (n + D.delay 1) x +
          ∑ r : {r : Fin D.m // 2 ≤ r.1}, parity (D.axCenter s r.1) (n + D.delay r.1.1) x := by
        have hm2 := D.hm2
        let r0 : Fin D.m := ⟨0, by omega⟩
        let r1 : Fin D.m := ⟨1, by omega⟩
        have hne01 : r1 ≠ r0 := fun h => by have := congrArg Fin.val h; simp [r0, r1] at this
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ r0),
          ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hne01, Finset.mem_univ r1⟩),
          ← add_assoc]
        congr 1
        refine (Finset.sum_bij (fun (r : {r : Fin D.m // 2 ≤ r.1}) _ => r.1)
          (fun r _ => Finset.mem_erase.mpr ⟨fun h => by
            have hval : r.1.1 = 1 := congrArg Fin.val h
            have hr2 := r.2; omega,
            Finset.mem_erase.mpr ⟨fun h => by
              have hval : r.1.1 = 0 := congrArg Fin.val h
              have hr2 := r.2; omega, Finset.mem_univ _⟩⟩)
          (fun _ _ _ _ h => Subtype.ext h)
          (fun r hr => by
            have h1 := (Finset.mem_erase.mp hr).1
            have h0 := (Finset.mem_erase.mp (Finset.mem_erase.mp hr).2).1
            have hge2 : 2 ≤ r.1 := by
              have hne1 : r.1 ≠ 1 := fun h => h1 (Fin.ext h)
              have hne0 : r.1 ≠ 0 := fun h => h0 (Fin.ext h)
              omega
            exact ⟨⟨r, hge2⟩, Finset.mem_univ _, rfl⟩)
          (fun _ _ => rfl)).symm
      rw [hsplit_m, ← add_assoc, ← add_assoc]
      rfl
    have hrecY : ∀ t : ℤ, D.recoverY (D.phi x) t = D.YAt t x := by
      intro t
      have ht := hx1 t
      unfold recoverY
      simp only [ht, ↓reduceDIte]
      set k := Nat.find ht
      have hk_good : D.isGoodSym (D.phi x (t - 1 - (k : ℤ))) := Nat.find_spec ht
      have hk_bad : ∀ j < k, ¬ D.isGoodSym (D.phi x (t - 1 - (j : ℤ))) := fun j hj => Nat.find_min ht hj
      have hread_eq : D.readOutgoing (D.phi x (t - 1 - (k : ℤ))) = D.YAt (t - (k : ℤ)) x := by
        funext n
        have hg_orig : D.isGoodSym (D.periodRecode (fun u z => parity (D.centerEquiv.symm (t - 1 - (k : ℤ), u)) z x)) := by
          unfold isGoodSym at hk_good ⊢
          have : (D.phi x (t - 1 - (k : ℤ))).1 =
              (D.periodRecode (fun u z => parity (D.centerEquiv.symm (t - 1 - (k : ℤ), u)) z x)).1 := by
            unfold phi replaceStep; split_ifs <;> rfl
          rwa [← this]
        unfold phi
        rw [D.readOutgoing_replaceStep _ hg_orig, hstep_Y]
        have harg : t - 1 - (k : ℤ) + 1 = t - (k : ℤ) := by ring
        rw [harg]
      rw [hread_eq]
      have hprop : ∀ (r : ℕ) (s : ℤ), (∀ j < r, ¬ D.isGoodSym (D.phi x (s + (j : ℤ)))) →
          D.propagateBad r (D.YAt s x) (D.phi x) s = D.YAt (s + (r : ℤ)) x := by
        intro r
        induction r with
        | zero => intro s _; simp [propagateBad]
        | succ r ihr =>
          intro s hbad
          have hbad0 : ¬ D.isGoodSym (D.phi x s) := by simpa using hbad 0 (Nat.zero_lt_succ r)
          have hbad_orig : ¬ D.isGoodSym (D.periodRecode (fun u z => parity (D.centerEquiv.symm (s, u)) z x)) := by
            intro hg; apply hbad0
            unfold isGoodSym phi replaceStep; simp only [hg, ↓reduceIte]; exact hg
          have hphi_s : D.phi x s = D.periodRecode (fun u z => parity (D.centerEquiv.symm (s, u)) z x) := by
            unfold phi replaceStep; simp [hbad_orig]
          change D.propagateBad r (D.axisStep (D.YAt s x) (D.phi x s)) (D.phi x) (s + 1) = _
          rw [hphi_s, hstep_Y]
          rw [ihr (s + 1) (fun j hj => by
            have := hbad (j + 1) (by omega)
            rw [show s + ((j + 1 : ℕ) : ℤ) = s + 1 + (j : ℤ) by push_cast; ring] at this
            exact this)]
          have harg : s + 1 + (r : ℤ) = s + ((r + 1 : ℕ) : ℤ) := by push_cast; ring
          rw [harg]
      have hbad_fwd : ∀ j < k, ¬ D.isGoodSym (D.phi x (t - (k : ℤ) + (j : ℤ))) := fun j hj => by
        have := hk_bad (k - 1 - j) (by omega)
        have heq : t - 1 - ((k - 1 - j : ℕ) : ℤ) = t - (k : ℤ) + (j : ℤ) := by omega
        rwa [heq] at this
      rw [hprop k (t - (k : ℤ)) hbad_fwd]
      have harg : t - (k : ℤ) + (k : ℤ) = t := by ring
      rw [harg]
    unfold psi
    rw [hrecY 0]
    have hP_eq : (fun g : FreeGen 2 =>
        D.periodUnrecode (D.replaceStep (D.recoverY (D.phi x) (D.centerEquiv g).1) (D.phi x (D.centerEquiv g).1))
          (D.centerEquiv g).2) = (fun g n => parity g n x) := by
      funext g n
      set tu := D.centerEquiv g
      rw [hrecY tu.1]
      unfold phi
      rw [D.replaceStep_invol, hx2 tu.1]
      dsimp only
      have hsymm : D.centerEquiv.symm (tu.1, tu.2) = g := Equiv.symm_apply_apply D.centerEquiv g
      rw [hsymm]
    rw [hP_eq]
    have hY0_eq : D.YAt 0 x = (lineSplit D.iLast x).1 := by
      funext n; simp [YAt, lineSplit]
    rw [hY0_eq]
    exact lineRecover_lineSplit D.iLast x
  have hmeas_eq : MeasurableSet {ω : ℤ → D.RecSym | D.phi (D.psi ω) = ω} := by
    have heq : {ω : ℤ → D.RecSym | D.phi (D.psi ω) = ω} =
        ⋂ t : ℤ,
          (⋂ (b : Fin 2) (j : ℕ+), {ω | (D.phi (D.psi ω) t).1 b j = (ω t).1 b j}) ∩
          (⋂ (b : Fin 2) (z : ℤ), {ω | (D.phi (D.psi ω) t).2.1 b z = (ω t).2.1 b z}) ∩
          (⋂ p : Fin 2 × ℕ+, {ω | (D.phi (D.psi ω) t).2.2.1 p = (ω t).2.2.1 p}) ∩
          (⋂ (r : {r : Fin D.m // 2 ≤ r.1}) (z : ℤ), {ω | (D.phi (D.psi ω) t).2.2.2.1 r z = (ω t).2.2.2.1 r z}) ∩
          (⋂ n : ℕ+, {ω | (D.phi (D.psi ω) t).2.2.2.2.1 n = (ω t).2.2.2.2.1 n}) ∩
          (⋂ (o : {o : D.OffOrbit // o ≠ D.o0}) (z : ℤ), {ω | (D.phi (D.psi ω) t).2.2.2.2.2 o z = (ω t).2.2.2.2.2 o z}) := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_inter_iff, funext_iff, Prod.ext_iff]
      constructor
      · intro h t
        have ht := h t
        exact ⟨⟨⟨⟨⟨fun b j => ht.1 b j, fun b z => ht.2.1 b z⟩, fun p => ht.2.2.1 p⟩,
          fun r z => ht.2.2.2.1 r z⟩, fun n => ht.2.2.2.2.1 n⟩, fun o z => ht.2.2.2.2.2 o z⟩
      · intro h t
        rcases h t with ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩
        exact ⟨h1, h2, h3, h4, h5, h6⟩
    rw [heq]
    have hcomp_m : Measurable (D.phi ∘ D.psi) := D.measurable_phi.comp D.measurable_psi
    refine MeasurableSet.iInter fun t =>
      MeasurableSet.inter (MeasurableSet.inter (MeasurableSet.inter (MeasurableSet.inter
        (MeasurableSet.inter ?_ ?_) ?_) ?_) ?_) ?_
    · refine MeasurableSet.iInter fun b => MeasurableSet.iInter fun j =>
        measurableSet_eq_fun
          ((measurable_pi_apply j).comp ((measurable_pi_apply b).comp (measurable_fst.comp ((measurable_pi_apply t).comp hcomp_m))))
          ((measurable_pi_apply j).comp ((measurable_pi_apply b).comp (measurable_fst.comp (measurable_pi_apply t))))
    · refine MeasurableSet.iInter fun b => MeasurableSet.iInter fun z =>
        measurableSet_eq_fun
          ((measurable_pi_apply z).comp ((measurable_pi_apply b).comp (measurable_fst.comp (measurable_snd.comp ((measurable_pi_apply t).comp hcomp_m)))))
          ((measurable_pi_apply z).comp ((measurable_pi_apply b).comp (measurable_fst.comp (measurable_snd.comp (measurable_pi_apply t)))))
    · refine MeasurableSet.iInter fun p =>
        measurableSet_eq_fun
          ((measurable_pi_apply p).comp (measurable_fst.comp (measurable_snd.comp (measurable_snd.comp ((measurable_pi_apply t).comp hcomp_m)))))
          ((measurable_pi_apply p).comp (measurable_fst.comp (measurable_snd.comp (measurable_snd.comp (measurable_pi_apply t)))))
    · refine MeasurableSet.iInter fun r => MeasurableSet.iInter fun z =>
        measurableSet_eq_fun
          ((measurable_pi_apply z).comp ((measurable_pi_apply r).comp (measurable_fst.comp (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp ((measurable_pi_apply t).comp hcomp_m)))))))
          ((measurable_pi_apply z).comp ((measurable_pi_apply r).comp (measurable_fst.comp (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp (measurable_pi_apply t)))))))
    · refine MeasurableSet.iInter fun n =>
        measurableSet_eq_fun
          ((measurable_pi_apply n).comp (measurable_fst.comp (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp ((measurable_pi_apply t).comp hcomp_m)))))))
          ((measurable_pi_apply n).comp (measurable_fst.comp (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp (measurable_pi_apply t)))))))
    · refine MeasurableSet.iInter fun o => MeasurableSet.iInter fun z =>
        measurableSet_eq_fun
          ((measurable_pi_apply z).comp ((measurable_pi_apply o).comp (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp ((measurable_pi_apply t).comp hcomp_m))))))))
          ((measurable_pi_apply z).comp ((measurable_pi_apply o).comp (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp (measurable_pi_apply t))))))))
  have ⟨hpsi_map, hphi_psi⟩ := ae_right_inv_of_map_eq D.measurable_phi D.measurable_psi
    D.phi_mp.map_eq hpsi_phi hmeas_eq
  exact ⟨D.RecSym, inferInstance, D.standardBorel_recSym, D.recLaw, inferInstance, D.phi, D.psi,
    D.phi_mp, ⟨D.measurable_psi, hpsi_map⟩, hpsi_phi, hphi_psi, Filter.Eventually.of_forall D.phi_shiftAct⟩

end AltWordData

/-- **Proposition 7**: For `k = 2`, every nonidentity element `g ∈ F_2` acts as a
Bernoulli transformation on `(SignSpace 2, mu hk2)`. -/
theorem prop7_two_gen_bernoulli (g : FreeGen 2) (hg : g ≠ 1) :
    IsBernoulliTransform (shiftAct g) (mu (k := 2) (by omega)) := by
  have hk2 : 2 ≤ 2 := le_rfl
  rcases exists_conj_alternating_ends hg with
    ⟨u, i, d, hd, hconj⟩ | ⟨u, w, hconj, hw_ne, hw_alt⟩
  · -- Case 1: `g = u * (gen i)^d * u⁻¹` with `d ≠ 0`.
    let J : Finset (Fin 2) := {i}
    have hJ_ne : J.Nonempty := ⟨i, Finset.mem_singleton_self i⟩
    have hJ_proper : J ≠ Finset.univ := by
      intro h
      have hcard := congrArg Finset.card h
      simp [J] at hcard
    have hB_J := prop6_proper_subgroup_bernoulli hk2 J hJ_proper
    have hi_ne1 : (gen i : FreeGen 2) ≠ 1 := fun h => by
      have := congrArg FreeGroup.toWord h
      simp [gen, FreeGroup.toWord_of, FreeGroup.toWord_one] at this
    have hBi : IsBernoulliTransform (shiftAct (gen i)) (mu hk2) := by
      have hsub_eq : Subgroup.closure ({gen i} : Set (FreeGen 2)) = Subgroup.closure ((J : Set (Fin 2)).image gen) := by
        simp [J]
      rw [← hsub_eq] at hB_J
      exact isBernoulliTransform_of_subgroup_closure hk2 hi_ne1 hB_J
    have hBid := isBernoulliTransform_zpow hBi
      (measurePreserving_shiftAct hk2 (gen i)) (measurePreserving_shiftAct hk2 (gen i)⁻¹)
      (fun x => by rw [← shiftAct_mul, mul_inv_cancel, shiftAct_one])
      (fun x => by rw [← shiftAct_mul, inv_mul_cancel, shiftAct_one]) d hd
    have hpow_eq : (fun x => if 0 ≤ d then (shiftAct (gen i))^[d.natAbs] x else (shiftAct (gen i)⁻¹)^[d.natAbs] x) =
        shiftAct ((gen i) ^ d) := by
      funext x
      have hiter : ∀ (a : FreeGen 2) (n : ℕ), (shiftAct a)^[n] x = shiftAct (a ^ n) x := by
        intro a n; induction n generalizing x with
        | zero => simp [shiftAct_one]
        | succ n ih => rw [Function.iterate_succ_apply, ih, ← shiftAct_mul, pow_succ]
      split_ifs with hd0
      · rw [hiter, ← zpow_natCast, Int.natAbs_of_nonneg hd0]
      · rw [hiter, inv_pow, ← zpow_natCast, ← zpow_neg, show -(d.natAbs : ℤ) = d by omega]
    rw [hpow_eq] at hBid
    have hBg := isBernoulliTransform_conj hBid
      (measurePreserving_shiftAct hk2 u) (measurePreserving_shiftAct hk2 u⁻¹)
      (fun x => by rw [← shiftAct_mul, mul_inv_cancel, shiftAct_one])
      (fun x => by rw [← shiftAct_mul, inv_mul_cancel, shiftAct_one])
    have hact_conj : (fun x => shiftAct u (shiftAct ((gen i) ^ d) (shiftAct u⁻¹ x))) = shiftAct g := by
      funext x; rw [← shiftAct_mul, ← shiftAct_mul, hconj]
    rwa [hact_conj] at hBg
  · -- Case 2: `g = u * w * u⁻¹` where `w` has nonempty reduced word with alternating ends!
    rcases exists_altWordData hw_ne hw_alt with ⟨D, rfl⟩
    have hBw : IsBernoulliTransform (shiftAct D.w) (mu hk2) := D.isBernoulliTransform_shiftAct_w
    have hBg := isBernoulliTransform_conj hBw
      (measurePreserving_shiftAct hk2 u) (measurePreserving_shiftAct hk2 u⁻¹)
      (fun x => by rw [← shiftAct_mul, mul_inv_cancel, shiftAct_one])
      (fun x => by rw [← shiftAct_mul, inv_mul_cancel, shiftAct_one])
    have hact_conj : (fun x => shiftAct u (shiftAct D.w (shiftAct u⁻¹ x))) = shiftAct g := by
      funext x; rw [← shiftAct_mul, ← shiftAct_mul, hconj]
    rwa [hact_conj] at hBg

end FreeGroupErgodic
