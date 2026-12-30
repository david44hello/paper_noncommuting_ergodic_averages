-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FreeGroupErgodic.FourierHaar
public import Mathlib.Analysis.Complex.Basic

/-!
# Proposition 3 (All-Order Mixing) and Corollary 4 (Weighted `L^2` Convergence)

Proves:
1. Uniform moment finiteness bound from Equation (1): `|∫ signChar A ∂mu| ≥ ε` implies
   `A = parityBoundary D` with `n ≤ M` and `D.card ≤ L`.
2. Connected-component diameter bound and all-order mixing on `signChar` monomials.
3. Cylinder function approximation in `L^1(mu)` (reusable in Section 4 as well!).
4. **Proposition 3**: `IsMixingAllOrders shiftAct (mu hk)`.
5. **Corollary 4**: weighted `L^2` convergence for all bounded complex `k`-tuples and
   deterministic probability weights with vanishing max atom, plus ordinary `L^2` convergence.
-/

@[expose] public section

open MeasureTheory Filter Topology
open scoped ENNReal BigOperators Classical

namespace FreeGroupErgodic

/-! ### Part 1: Uniform Moment Finiteness Bound -/

lemma real_prod_le_one {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (h0 : ∀ i ∈ s, 0 ≤ f i) (h1 : ∀ i ∈ s, f i ≤ 1) : ∏ i ∈ s, f i ≤ 1 := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    have ha0 := h0 a (Finset.mem_insert_self a s)
    have ha1 := h1 a (Finset.mem_insert_self a s)
    have hs0 : 0 ≤ ∏ i ∈ s, f i := Finset.prod_nonneg fun i hi => h0 i (Finset.mem_insert_of_mem hi)
    have hs1 : ∏ i ∈ s, f i ≤ 1 := ih (fun i hi => h0 i (Finset.mem_insert_of_mem hi))
      (fun i hi => h1 i (Finset.mem_insert_of_mem hi))
    calc f a * ∏ i ∈ s, f i ≤ 1 * 1 := mul_le_mul ha1 hs1 hs0 zero_le_one
      _ = 1 := one_mul 1

lemma real_prod_le_prod {ι : Type*} (s : Finset ι) (f g : ι → ℝ)
    (h0 : ∀ i ∈ s, 0 ≤ f i) (hle : ∀ i ∈ s, f i ≤ g i) : ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have ha0 := h0 a (Finset.mem_insert_self a s)
    have hale := hle a (Finset.mem_insert_self a s)
    have hs0 : 0 ≤ ∏ i ∈ s, f i := Finset.prod_nonneg fun i hi => h0 i (Finset.mem_insert_of_mem hi)
    have hsle := ih (fun i hi => h0 i (Finset.mem_insert_of_mem hi))
      (fun i hi => hle i (Finset.mem_insert_of_mem hi))
    exact mul_le_mul hale hsle hs0 (le_trans ha0 hale)

lemma ennreal_sum_lt_sum_of_nonempty {ι : Type*} {s : Finset ι} (hs : s.Nonempty)
    {f g : ι → ℝ≥0∞} (hfg : ∀ i ∈ s, f i < g i) :
    ∑ i ∈ s, f i < ∑ i ∈ s, g i := by
  induction s using Finset.induction_on with
  | empty => exact absurd hs Finset.not_nonempty_empty
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    by_cases hs' : s.Nonempty
    · exact ENNReal.add_lt_add (hfg a (Finset.mem_insert_self a s))
        (ih hs' fun i hi => hfg i (Finset.mem_insert_of_mem hi))
    · have hemp : s = ∅ := Finset.not_nonempty_iff_eq_empty.mp hs'
      subst hemp
      simp [hfg a (Finset.mem_insert_self a ∅)]

lemma integrable_finset_sum_complex {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) (f : ι → α → ℂ) (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun x => ∑ i ∈ s, f i x) μ := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

lemma integral_finset_sum_complex {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) (f : ι → α → ℂ) (hf : ∀ i ∈ s, Integrable (f i) μ) :
    ∫ x, (∑ i ∈ s, f i x) ∂μ = ∑ i ∈ s, ∫ x, f i x ∂μ := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    rw [integral_add (hf a (Finset.mem_insert_self a s))
        (integrable_finset_sum_complex s f fun i hi => hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi => hf i (Finset.mem_insert_of_mem hi)]

lemma nat_add_one_le_two_pow (m : ℕ) : m + 1 ≤ 2 ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ]
    omega

lemma abs_integral_singleCenterLaw_le_one (S : Finset ℕ+) :
    |∫ s : ℕ+ → Sign, (∏ n ∈ S, signVal (s n)) ∂singleCenterLaw| ≤ 1 := by
  rw [integral_singleCenterLaw_prod, Finset.abs_prod]
  refine real_prod_le_one _ _ (fun _ _ => abs_nonneg _) (fun j _ => ?_)
  dsimp only
  split_ifs
  · rw [abs_of_nonneg (by positivity)]
    have hpos : (0 : ℝ) < (j : ℝ) := by positivity
    exact inv_le_one_of_one_le₀ (by linarith)
  · simp

lemma abs_integral_singleCenterLaw_le_half {S : Finset ℕ+} (hS : S.Nonempty) :
    |∫ s : ℕ+ → Sign, (∏ n ∈ S, signVal (s n)) ∂singleCenterLaw| ≤ (2 : ℝ)⁻¹ := by
  rcases hS with ⟨n0, hn0⟩
  set j0 := blockOf n0
  have hj0 : j0 ∈ S.image blockOf := Finset.mem_image_of_mem _ hn0
  rw [integral_singleCenterLaw_prod, Finset.abs_prod, ← Finset.mul_prod_erase _ _ hj0]
  have h1 : ∀ (P : Prop) [Decidable P], |if P then ((j0 : ℝ) + 1)⁻¹ else 0| ≤ (2 : ℝ)⁻¹ := by
    intro P _; split_ifs
    · rw [abs_of_nonneg (by positivity)]
      have h2 : (2 : ℝ) ≤ (j0 : ℝ) + 1 := by
        have : (1 : ℝ) ≤ (j0 : ℝ) := by exact_mod_cast j0.pos
        linarith
      exact inv_anti₀ (by norm_num) h2
    · norm_num
  have h2 : ∏ j ∈ (S.image blockOf).erase j0,
      |let Sj : Finset (BlockIdx j) :=
          (S.filter (fun n => blockOf n = j)).attach.image
            (fun ⟨n, hn⟩ => ⟨n, by
              have hmem := (Finset.mem_filter.mp hn).2
              rw [← hmem]; exact ⟨blockEnd_pred_lt n, blockOf_le n⟩⟩)
        if Even Sj.card then ((j : ℝ) + 1)⁻¹ else 0| ≤ 1 := by
    refine real_prod_le_one _ _ (fun _ _ => abs_nonneg _) (fun j _ => ?_)
    dsimp only
    split_ifs
    · rw [abs_of_nonneg (by positivity)]
      have hpos : (0 : ℝ) < (j : ℝ) := by positivity
      exact inv_le_one_of_one_le₀ (by linarith)
    · simp
  dsimp only
  refine le_trans (mul_le_mul (h1 _) h2 (Finset.prod_nonneg fun _ _ => abs_nonneg _) (by norm_num)) ?_
  rw [mul_one]

lemma abs_integral_singleCenterLaw_le_block_inv {S : Finset ℕ+} {n0 : ℕ+} (hn0 : n0 ∈ S) :
    |∫ s : ℕ+ → Sign, (∏ n ∈ S, signVal (s n)) ∂singleCenterLaw| ≤ ((blockOf n0 : ℝ) + 1)⁻¹ := by
  set j0 := blockOf n0
  have hj0 : j0 ∈ S.image blockOf := Finset.mem_image_of_mem _ hn0
  rw [integral_singleCenterLaw_prod, Finset.abs_prod, ← Finset.mul_prod_erase _ _ hj0]
  have h1 : ∀ (P : Prop) [Decidable P], |if P then ((j0 : ℝ) + 1)⁻¹ else 0| ≤ ((j0 : ℝ) + 1)⁻¹ := by
    intro P _; split_ifs
    · rw [abs_of_nonneg (by positivity)]
    · rw [abs_zero]; positivity
  have h2 : ∏ j ∈ (S.image blockOf).erase j0,
      |let Sj : Finset (BlockIdx j) :=
          (S.filter (fun n => blockOf n = j)).attach.image
            (fun ⟨n, hn⟩ => ⟨n, by
              have hmem := (Finset.mem_filter.mp hn).2
              rw [← hmem]; exact ⟨blockEnd_pred_lt n, blockOf_le n⟩⟩)
        if Even Sj.card then ((j : ℝ) + 1)⁻¹ else 0| ≤ 1 := by
    refine real_prod_le_one _ _ (fun _ _ => abs_nonneg _) (fun j _ => ?_)
    dsimp only
    split_ifs
    · rw [abs_of_nonneg (by positivity)]
      have hpos : (0 : ℝ) < (j : ℝ) := by positivity
      exact inv_le_one_of_one_le₀ (by linarith)
    · simp
  dsimp only
  refine le_trans (mul_le_mul (h1 _) h2 (Finset.prod_nonneg fun _ _ => abs_nonneg _) (by positivity)) ?_
  rw [mul_one]

/-- Uniform finiteness consequence of Eq. (1): for every `ε > 0`, there exist `M, L : ℕ`
such that every `D ⊂ F_k × ℕ_+` with `|E_ν[∏_D P]| ≥ ε` has `n ≤ M` for all `(g, n) ∈ D`
and `D.card ≤ L`. -/
theorem uniform_moment_finiteness {k : ℕ} {ε : ℝ} (hε : 0 < ε) :
    ∃ (M L : ℕ), ∀ D : Finset (FreeGen k × ℕ+),
      ε ≤ |∫ p, (∏ q ∈ D, signVal (p q.1 q.2)) ∂(parityLaw k)| →
      (∀ q ∈ D, (q.2 : ℕ) ≤ M) ∧ D.card ≤ L := by
  obtain ⟨B, hB⟩ := exists_nat_gt (1 / ε)
  refine ⟨blockEnd B, B * blockEnd B, fun D hD => ?_⟩
  rw [integral_parityLaw_prod, Finset.abs_prod] at hD
  have hmax_n : ∀ q ∈ D, (q.2 : ℕ) ≤ blockEnd B := by
    intro q hq
    have hq_fst : q.1 ∈ D.image Prod.fst := Finset.mem_image_of_mem _ hq
    have hq_snd : q.2 ∈ (D.filter (fun p => p.1 = q.1)).image Prod.snd :=
      Finset.mem_image.mpr ⟨q, Finset.mem_filter.mpr ⟨hq, rfl⟩, rfl⟩
    have hfac : |∫ s, (∏ n ∈ (D.filter (fun p => p.1 = q.1)).image Prod.snd, signVal (s n)) ∂singleCenterLaw| ≤
        ((blockOf q.2 : ℝ) + 1)⁻¹ :=
      abs_integral_singleCenterLaw_le_block_inv hq_snd
    have hprod_le : ∏ g ∈ D.image Prod.fst,
        |∫ s, (∏ n ∈ (D.filter (fun p => p.1 = g)).image Prod.snd, signVal (s n)) ∂singleCenterLaw| ≤
        ((blockOf q.2 : ℝ) + 1)⁻¹ := by
      rw [← Finset.mul_prod_erase _ _ hq_fst]
      have hrest : ∏ g ∈ (D.image Prod.fst).erase q.1,
          |∫ s, (∏ n ∈ (D.filter (fun p => p.1 = g)).image Prod.snd, signVal (s n)) ∂singleCenterLaw| ≤ 1 :=
        real_prod_le_one _ _ (fun _ _ => abs_nonneg _) (fun _ _ => abs_integral_singleCenterLaw_le_one _)
      calc _ ≤ ((blockOf q.2 : ℝ) + 1)⁻¹ * 1 :=
            mul_le_mul hfac hrest (Finset.prod_nonneg fun _ _ => abs_nonneg _) (by positivity)
        _ = ((blockOf q.2 : ℝ) + 1)⁻¹ := mul_one _
    have hε_le : ε ≤ ((blockOf q.2 : ℝ) + 1)⁻¹ := le_trans hD hprod_le
    have hj_lt : (blockOf q.2 : ℕ) ≤ B := by
      have h1 : (blockOf q.2 : ℝ) + 1 ≤ 1 / ε := by
        rw [le_div_iff₀ hε]
        have hpos : (0 : ℝ) < (blockOf q.2 : ℝ) + 1 := by positivity
        have hmul := mul_le_mul_of_nonneg_right hε_le hpos.le
        rw [inv_mul_cancel₀ hpos.ne'] at hmul
        linarith
      have h2 : (blockOf q.2 : ℝ) < (B : ℝ) := by linarith
      exact Nat.le_of_lt (Nat.cast_lt.mp h2)
    exact le_trans (blockOf_le q.2) (blockEnd_strictMono.monotone hj_lt)
  have hcenters : (D.image Prod.fst).card ≤ B := by
    have hprod_le : ∏ g ∈ D.image Prod.fst,
        |∫ s, (∏ n ∈ (D.filter (fun p => p.1 = g)).image Prod.snd, signVal (s n)) ∂singleCenterLaw| ≤
        ((2 : ℝ)⁻¹) ^ (D.image Prod.fst).card := by
      calc _ ≤ ∏ _g ∈ D.image Prod.fst, (2 : ℝ)⁻¹ := by
            refine real_prod_le_prod _ _ _ (fun _ _ => abs_nonneg _) fun g hg => ?_
            rcases Finset.mem_image.mp hg with ⟨q, hq, rfl⟩
            exact abs_integral_singleCenterLaw_le_half
              ⟨q.2, Finset.mem_image.mpr ⟨q, Finset.mem_filter.mpr ⟨hq, rfl⟩, rfl⟩⟩
        _ = ((2 : ℝ)⁻¹) ^ (D.image Prod.fst).card := Finset.prod_const _
    have hε_le : ε ≤ ((2 : ℝ)⁻¹) ^ (D.image Prod.fst).card := le_trans hD hprod_le
    have hpow_le : (2 : ℝ) ^ (D.image Prod.fst).card ≤ 1 / ε := by
      rw [inv_pow] at hε_le
      rw [le_div_iff₀ hε]
      have hpos : (0 : ℝ) < (2 : ℝ) ^ (D.image Prod.fst).card := by positivity
      have hmul := mul_le_mul_of_nonneg_right hε_le hpos.le
      rw [inv_mul_cancel₀ hpos.ne'] at hmul
      linarith
    have hlin : ((D.image Prod.fst).card : ℝ) + 1 ≤ (2 : ℝ) ^ (D.image Prod.fst).card := by
      exact_mod_cast nat_add_one_le_two_pow (D.image Prod.fst).card
    have hlt : ((D.image Prod.fst).card : ℝ) < (B : ℝ) := by linarith
    exact Nat.le_of_lt (Nat.cast_lt.mp hlt)
  refine ⟨hmax_n, ?_⟩
  -- Each center `g ∈ D.image Prod.fst` has at most `blockEnd B` indices `n ∈ ℕ+` with `n ≤ blockEnd B`.
  let Nset : Finset ℕ+ := (Finset.Icc 1 (blockEnd B)).attach.image
    (fun ⟨n, hn⟩ => ⟨n, (Finset.mem_Icc.mp hn).1⟩)
  have hsub : D ⊆ (D.image Prod.fst) ×ˢ Nset := by
    intro q hq
    rw [Finset.mem_product]
    refine ⟨Finset.mem_image_of_mem _ hq, Finset.mem_image.mpr ?_⟩
    refine ⟨⟨(q.2 : ℕ), Finset.mem_Icc.mpr ⟨q.2.pos, hmax_n q hq⟩⟩, Finset.mem_attach _ _, PNat.eq rfl⟩
  have hNcard : Nset.card ≤ blockEnd B := by
    calc Nset.card ≤ (Finset.Icc 1 (blockEnd B)).attach.card := Finset.card_image_le
      _ = (Finset.Icc 1 (blockEnd B)).card := Finset.card_attach
      _ = blockEnd B := by simp
  calc D.card ≤ ((D.image Prod.fst) ×ˢ Nset).card := Finset.card_le_card hsub
    _ = (D.image Prod.fst).card * Nset.card := Finset.card_product _ _
    _ ≤ B * blockEnd B := Nat.mul_le_mul hcenters hNcard

/-! ### Part 2: Word-Length Metric and Finite Balls in `FreeGen k` -/

/-- Word length of `g ∈ F_k`. -/
def wordLen {k : ℕ} (g : FreeGen k) : ℕ := g.toWord.length

lemma wordLen_one {k : ℕ} : wordLen (1 : FreeGen k) = 0 := by
  simp [wordLen, FreeGroup.toWord_one]

lemma wordLen_inv {k : ℕ} (g : FreeGen k) : wordLen g⁻¹ = wordLen g := by
  unfold wordLen
  rw [FreeGroup.toWord_inv, FreeGroup.invRev_length]

lemma wordLen_mul_le {k : ℕ} (a b : FreeGen k) : wordLen (a * b) ≤ wordLen a + wordLen b := by
  unfold wordLen
  have heq : a * b = FreeGroup.mk (a.toWord ++ b.toWord) := by
    conv_lhs => rw [← FreeGroup.mk_toWord (x := a), ← FreeGroup.mk_toWord (x := b)]
    rfl
  rw [heq, FreeGroup.toWord_mk]
  have hred := FreeGroup.reduce.red (L := a.toWord ++ b.toWord)
  have hstep : ∀ {L₁ L₂ : List (Fin k × Bool)}, FreeGroup.Red.Step L₁ L₂ → L₂.length ≤ L₁.length := by
    rintro L₁ L₂ ⟨A, B, x, b⟩; simp; omega
  have hle : ∀ {L₁ L₂ : List (Fin k × Bool)}, FreeGroup.Red L₁ L₂ → L₂.length ≤ L₁.length := by
    intro L₁ L₂ h
    induction h with
    | refl => exact le_rfl
    | tail _ hs ih => exact le_trans (hstep hs) ih
  calc (FreeGroup.reduce (a.toWord ++ b.toWord)).length
      ≤ (a.toWord ++ b.toWord).length := hle hred
    _ = a.toWord.length + b.toWord.length := List.length_append

lemma wordLen_gen_zpow {k : ℕ} (i : Fin k) (d : ℤ) : wordLen ((gen i) ^ d) = d.natAbs := by
  unfold wordLen
  cases d with
  | ofNat m =>
    have heq : (gen i) ^ (Int.ofNat m) = FreeGroup.mk (List.replicate m (i, true)) :=
      (mk_replicate_true i m).symm
    rw [heq, FreeGroup.toWord_mk,
      FreeGroup.IsReduced.reduce_eq (List.isChain_replicate_of_rel _ (by simp)),
      List.length_replicate]
    simp
  | negSucc m =>
    have heq : (gen i) ^ (Int.negSucc m) = FreeGroup.mk (List.replicate (m + 1) (i, false)) :=
      (mk_replicate_false i m).symm
    rw [heq, FreeGroup.toWord_mk,
      FreeGroup.IsReduced.reduce_eq (List.isChain_replicate_of_rel _ (by simp)),
      List.length_replicate]
    simp

/-- Finite set of all elements of `FreeGen k` of word length at most `R`. -/
def wordBall (k : ℕ) : ℕ → Finset (FreeGen k)
  | 0 => {1}
  | R + 1 =>
    let prev := wordBall k R
    prev ∪ (Finset.univ : Finset (Fin k × Bool)).biUnion fun p =>
      prev.image fun g => FreeGroup.mk [p] * g

lemma mem_wordBall_of_wordLen_le {k : ℕ} :
    ∀ (R : ℕ) (g : FreeGen k), wordLen g ≤ R → g ∈ wordBall k R := by
  intro R
  induction R with
  | zero =>
    intro g hg
    unfold wordLen at hg
    have hnil : g.toWord = [] := List.eq_nil_of_length_eq_zero (Nat.le_zero.mp hg)
    have h1 : g = 1 := by rw [← FreeGroup.mk_toWord (x := g), hnil]; rfl
    simp [wordBall, h1]
  | succ R ih =>
    intro g hg
    unfold wordBall
    rw [Finset.mem_union]
    cases hw : g.toWord with
    | nil =>
      left
      exact ih g (by unfold wordLen; rw [hw]; simp)
    | cons p ps =>
      right
      have hlen : ps.length ≤ R := by
        unfold wordLen at hg; rw [hw, List.length_cons] at hg; omega
      have hred_ps : FreeGroup.IsReduced ps := by
        have hred := FreeGroup.isReduced_toWord (x := g)
        rw [hw] at hred
        exact List.IsChain.tail hred
      let g' : FreeGen k := FreeGroup.mk ps
      have hg'_len : wordLen g' ≤ R := by
        unfold wordLen g'
        rw [FreeGroup.toWord_mk, FreeGroup.IsReduced.reduce_eq hred_ps]
        exact hlen
      have hmem' : g' ∈ wordBall k R := ih g' hg'_len
      refine Finset.mem_biUnion.mpr ⟨p, Finset.mem_univ p, Finset.mem_image.mpr ⟨g', hmem', ?_⟩⟩
      change FreeGroup.mk [p] * FreeGroup.mk ps = g
      have hcat : FreeGroup.mk [p] * FreeGroup.mk ps = FreeGroup.mk (p :: ps) := rfl
      rw [hcat, ← hw, FreeGroup.mk_toWord]

/-! ### Part 3: Connected-Component Localization & Mixing on `signChar` Monomials -/

/-- Adjacency relation on `D ⊂ F_k × ℕ_+`: same center or sharing a sign coordinate. -/
def pairAdj {k : ℕ} (D : Finset (FreeGen k × ℕ+)) (p q : FreeGen k × ℕ+) : Prop :=
  p ∈ D ∧ q ∈ D ∧ (p.1 = q.1 ∨ ∃ c : Coord k,
    c ∈ pairCoords (p.1, (p.2 : ℤ)) ∧ c ∈ pairCoords (q.1, (q.2 : ℤ)))

lemma pairAdj_symm {k : ℕ} {D : Finset (FreeGen k × ℕ+)} {p q : FreeGen k × ℕ+}
    (h : pairAdj D p q) : pairAdj D q p := by
  rcases h with ⟨hp, hq, heq | ⟨c, hc1, hc2⟩⟩
  · exact ⟨hq, hp, Or.inl heq.symm⟩
  · exact ⟨hq, hp, Or.inr ⟨c, hc2, hc1⟩⟩

lemma wordLen_pairAdj {k : ℕ} {D : Finset (FreeGen k × ℕ+)} {M : ℕ}
    (hM : ∀ q ∈ D, (q.2 : ℕ) ≤ M) {p q : FreeGen k × ℕ+} (hadj : pairAdj D p q) :
    wordLen (p.1⁻¹ * q.1) ≤ 2 * M := by
  rcases hadj with ⟨hp, hq, heq | ⟨c, hc1, hc2⟩⟩
  · rw [heq, inv_mul_cancel, wordLen_one]; omega
  · rcases Finset.mem_image.mp hc1 with ⟨i, _, hi⟩
    rcases Finset.mem_image.mp hc2 with ⟨j, _, hj⟩
    have hij : i = j := (congrArg Prod.fst hi).trans (congrArg Prod.fst hj).symm
    subst hij
    have hmul : p.1 * (gen i) ^ (p.2 : ℤ) = q.1 * (gen i) ^ (q.2 : ℤ) :=
      (congrArg Prod.snd hi).trans (congrArg Prod.snd hj).symm
    have hdiff : p.1⁻¹ * q.1 = (gen i) ^ ((p.2 : ℤ) - (q.2 : ℤ)) := by
      rw [sub_eq_add_neg, zpow_add]
      calc p.1⁻¹ * q.1 = p.1⁻¹ * (q.1 * (gen i) ^ (q.2 : ℤ)) * (gen i) ^ (-(q.2 : ℤ)) := by
            rw [mul_assoc, mul_assoc, ← zpow_add, add_neg_cancel, zpow_zero, mul_one]
        _ = p.1⁻¹ * (p.1 * (gen i) ^ (p.2 : ℤ)) * (gen i) ^ (-(q.2 : ℤ)) := by rw [hmul]
        _ = (gen i) ^ (p.2 : ℤ) * (gen i) ^ (-(q.2 : ℤ)) := by rw [← mul_assoc, inv_mul_cancel, one_mul]
    rw [hdiff, wordLen_gen_zpow]
    have hpM : (p.2 : ℕ) ≤ M := hM p hp
    have hqM : (q.2 : ℕ) ≤ M := hM q hq
    omega

/-- Any two pairs in the same `pairAdj`-component have centers at word distance `≤ 2 * M * D.card`. -/
lemma wordLen_component_le {k : ℕ} {D : Finset (FreeGen k × ℕ+)} {M : ℕ}
    (hM : ∀ q ∈ D, (q.2 : ℕ) ≤ M) {p q : FreeGen k × ℕ+}
    (hrel : Relation.ReflTransGen (pairAdj D) p q) :
    wordLen (p.1⁻¹ * q.1) ≤ 2 * M * D.card := by
  -- Any path in a finite set `D` can be shortened to a simple path of length `≤ D.card`!
  have hshort : ∀ (n : ℕ) (a b : FreeGen k × ℕ+),
      Relation.ReflTransGen (pairAdj D) a b →
      ∃ L : List (FreeGen k × ℕ+), L.Nodup ∧ L.head? = some a ∧ L.getLast? = some b ∧
        (∀ x ∈ L, x = a ∨ x ∈ D) ∧
        L.IsChain (pairAdj D) := by
    intro _ a b h
    -- By induction on `h`, maintaining a nodup chain!
    induction h with
    | refl =>
      exact ⟨[a], List.nodup_singleton a, rfl, rfl, fun x hx => Or.inl (List.mem_singleton.mp hx),
        List.isChain_singleton a⟩
    | @tail b c _ hbc ih =>
      rcases ih with ⟨L, hnodup, hhead, hlast, hmem, hchain⟩
      by_cases hcL : c ∈ L
      · -- Truncate `L` at the first occurrence of `c`!
        have hsplit : ∃ L₁ L₂ : List (FreeGen k × ℕ+), L = L₁ ++ c :: L₂ := List.append_of_mem hcL
        rcases hsplit with ⟨L₁, L₂, rfl⟩
        refine ⟨L₁ ++ [c], ?_, ?_, ?_, ?_, ?_⟩
        · have hsub : (L₁ ++ [c]) <+: (L₁ ++ c :: L₂) := ⟨L₂, by simp⟩
          exact hnodup.sublist hsub.sublist
        · cases L₁ with
          | nil =>
            simp only [List.nil_append, List.head?_cons] at hhead ⊢
            exact hhead
          | cons x xs =>
            simp only [List.cons_append, List.head?_cons] at hhead ⊢
            exact hhead
        · simp
        · intro x hx
          exact hmem x (by simp at hx ⊢; rcases hx with h1 | rfl <;> tauto)
        · have hsub : (L₁ ++ [c]) <+: (L₁ ++ c :: L₂) := ⟨L₂, by simp⟩
          rcases hsub with ⟨t, ht⟩
          rw [← ht] at hchain
          exact List.IsChain.left_of_append hchain
      · refine ⟨L ++ [c], ?_, ?_, ?_, ?_, ?_⟩
        · rw [List.nodup_append]
          refine ⟨hnodup, List.nodup_singleton c, fun x hx y hy => ?_⟩
          rw [List.mem_singleton.mp hy]
          intro heq; exact hcL (heq ▸ hx)
        · cases L with
          | nil => simp at hhead
          | cons x xs => simpa using hhead
        · simp
        · intro x hx
          rcases List.mem_append.mp hx with hxL | hxc
          · exact hmem x hxL
          · rw [List.mem_singleton.mp hxc]; exact Or.inr hbc.2.1
        · rw [List.isChain_append]
          refine ⟨hchain, List.isChain_singleton c, fun x hx y hy => ?_⟩
          rw [hlast] at hx; simp only [Option.mem_def, Option.some.injEq] at hx; subst hx
          simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hy; subst hy
          exact hbc
  rcases hshort 0 p q hrel with ⟨L, hnodup, hhead, hlast, hmem, hchain⟩
  -- Now bound `wordLen (p.1⁻¹ * q.1)` by `2 * M * (L.length - 1)`!
  have hlen_bound : ∀ (l : List (FreeGen k × ℕ+)) (a b : FreeGen k × ℕ+),
      l.head? = some a → l.getLast? = some b → l.IsChain (pairAdj D) →
      wordLen (a.1⁻¹ * b.1) ≤ 2 * M * (l.length - 1) := by
    intro l
    induction l with
    | nil => intro _ _ hh; simp at hh
    | cons x xs ih =>
      intro a b hh hl hc
      simp only [List.head?_cons, Option.some.injEq] at hh
      subst hh
      cases xs with
      | nil =>
        simp only [List.getLast?_singleton, Option.some.injEq] at hl
        subst hl
        simp [wordLen_one]
      | cons y ys =>
        have hadj : pairAdj D x y := List.IsChain.rel_head hc
        have htail : (y :: ys).IsChain (pairAdj D) := List.IsChain.tail hc
        have hlast_y : (y :: ys).getLast? = some b := by simpa using hl
        have hih := ih y b rfl hlast_y htail
        have hmul : x.1⁻¹ * b.1 = (x.1⁻¹ * y.1) * (y.1⁻¹ * b.1) := by group
        calc wordLen (x.1⁻¹ * b.1)
            ≤ wordLen (x.1⁻¹ * y.1) + wordLen (y.1⁻¹ * b.1) := by rw [hmul]; exact wordLen_mul_le _ _
          _ ≤ 2 * M + 2 * M * ((y :: ys).length - 1) := Nat.add_le_add (wordLen_pairAdj hM hadj) hih
          _ = 2 * M * ((x :: y :: ys).length - 1) := by simp; ring
  have hstep1 := hlen_bound L p q hhead hlast hchain
  -- Also `L.length - 1 ≤ D.card` because every element of `L.tail` is in `D` and `L.tail` is nodup!
  have hLlen : L.length - 1 ≤ D.card := by
    cases L with
    | nil => simp
    | cons x xs =>
      simp only [List.length_cons, Nat.add_sub_cancel]
      have hsub : xs.toFinset ⊆ D := by
        intro y hy
        have hyxs : y ∈ xs := List.mem_toFinset.mp hy
        cases xs with
        | nil => simp at hyxs
        | cons z zs =>
          -- Every element of `z :: zs` is the target of a `pairAdj D` edge in `x :: z :: zs`, hence in `D`!
          have hmemD : ∀ (u : FreeGen k × ℕ+) (vs : List (FreeGen k × ℕ+)),
              (u :: vs).IsChain (pairAdj D) → ∀ v ∈ vs, v ∈ D := by
            intro u vs
            induction vs generalizing u with
            | nil => intro _ _ hv; simp at hv
            | cons w ws ihvs =>
              intro hch v hv
              rcases List.mem_cons.mp hv with rfl | hvw
              · exact (List.IsChain.rel_head hch).2.1
              · exact ihvs w (List.IsChain.tail hch) v hvw
          exact hmemD x (z :: zs) hchain y hyxs
      calc xs.length = xs.toFinset.card := (List.toFinset_card_of_nodup (List.nodup_cons.mp hnodup).2).symm
        _ ≤ D.card := Finset.card_le_card hsub
  exact le_trans hstep1 (Nat.mul_le_mul_left (2 * M) hLlen)

/-- **Mixing of all orders on `signChar` monomials** (core of Proposition 3). -/
theorem mixing_signChar {k : ℕ} (hk : 2 ≤ k) (r : ℕ) (A : Fin r → Finset (Coord k))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ K : Finset (FreeGen k), ∀ a : Fin r → FreeGen k,
      (∀ l₁ l₂ : Fin r, l₁ ≠ l₂ → (a l₁)⁻¹ * a l₂ ∉ K) →
      |(∫ x, (∏ l : Fin r, signChar (A l) (shiftAct (a l)⁻¹ x)) ∂(mu hk)) -
        ∏ l : Fin r, ∫ x, signChar (A l) x ∂(mu hk)| < ε := by
  -- Helper: coordinates of `A l` translated on the left by `a l`.
  let transA (a : Fin r → FreeGen k) (l : Fin r) : Finset (Coord k) :=
    (A l).image (translateCoord (a l))
  -- Collect all group elements appearing in `⋃ l, A l`.
  let U : Finset (FreeGen k) := Finset.univ.biUnion fun l => (A l).image Prod.snd
  -- Case 1: every `A l` has nonzero integral under `mu hk`.
  by_cases hall : ∀ l : Fin r, ∫ x, signChar (A l) x ∂(mu hk) ≠ 0
  · -- Each `A l` has a representation `D l : Finset (FreeGen k × ℕ+)` by Eq. (1)!
    have hexD : ∀ l : Fin r, ∃ D : Finset (FreeGen k × ℕ+),
        A l = parityBoundary (D.image (fun q => (q.1, (q.2 : ℤ)))) := by
      intro l
      by_contra hnot
      exact hall l (eq1_integral_signChar_other hk (A l) hnot)
    choose Dl hDl using hexD
    let C : Finset (FreeGen k) := Finset.univ.biUnion fun l => (Dl l).image Prod.fst
    let K : Finset (FreeGen k) :=
      (U ×ˢ U).image (fun p => p.1 * p.2⁻¹) ∪ (C ×ˢ C).image (fun p => p.1 * p.2⁻¹)
    refine ⟨K, fun a hsep => ?_⟩
    -- 1. Translated supports `transA a l` are pairwise disjoint.
    have hdisjA : ∀ l₁ l₂ : Fin r, l₁ ≠ l₂ → Disjoint (transA a l₁) (transA a l₂) := by
      intro l₁ l₂ hne
      rw [Finset.disjoint_left]
      intro c hc1 hc2
      rcases Finset.mem_image.mp hc1 with ⟨⟨i₁, u₁⟩, hu1, h1⟩
      rcases Finset.mem_image.mp hc2 with ⟨⟨i₂, u₂⟩, hu2, h2⟩
      have heq : a l₁ * u₁ = a l₂ * u₂ :=
        (congrArg Prod.snd h1).trans (congrArg Prod.snd h2).symm
      have hrat : (a l₁)⁻¹ * a l₂ = u₁ * u₂⁻¹ := by
        calc (a l₁)⁻¹ * a l₂ = (a l₁)⁻¹ * (a l₂ * u₂) * u₂⁻¹ := by group
          _ = (a l₁)⁻¹ * (a l₁ * u₁) * u₂⁻¹ := by rw [heq]
          _ = u₁ * u₂⁻¹ := by group
      have hmemK : (a l₁)⁻¹ * a l₂ ∈ K := by
        rw [hrat]
        refine Finset.mem_union_left _ (Finset.mem_image.mpr ⟨(u₁, u₂), Finset.mem_product.mpr
          ⟨Finset.mem_biUnion.mpr ⟨l₁, Finset.mem_univ _, Finset.mem_image.mpr ⟨(i₁, u₁), hu1, rfl⟩⟩,
           Finset.mem_biUnion.mpr ⟨l₂, Finset.mem_univ _, Finset.mem_image.mpr ⟨(i₂, u₂), hu2, rfl⟩⟩⟩, rfl⟩)
      exact hsep l₁ l₂ hne hmemK
    -- 2. Translated representations `transD l := (Dl l).image (fun q => (a l * q.1, q.2))` have pairwise disjoint centers.
    let transD (l : Fin r) : Finset (FreeGen k × ℕ+) :=
      (Dl l).image (fun q => (a l * q.1, q.2))
    have hdisjC : ∀ l₁ l₂ : Fin r, l₁ ≠ l₂ →
        Disjoint ((transD l₁).image Prod.fst) ((transD l₂).image Prod.fst) := by
      intro l₁ l₂ hne
      rw [Finset.disjoint_left]
      intro g hg1 hg2
      rcases Finset.mem_image.mp hg1 with ⟨q₁, hq1, rfl⟩
      rcases Finset.mem_image.mp hq1 with ⟨p₁, hp1, rfl⟩
      rcases Finset.mem_image.mp hg2 with ⟨q₂, hq2, hgeq⟩
      rcases Finset.mem_image.mp hq2 with ⟨p₂, hp2, rfl⟩
      dsimp only at hgeq
      have hrat : (a l₁)⁻¹ * a l₂ = p₁.1 * p₂.1⁻¹ := by
        calc (a l₁)⁻¹ * a l₂ = (a l₁)⁻¹ * (a l₂ * p₂.1) * p₂.1⁻¹ := by group
          _ = (a l₁)⁻¹ * (a l₁ * p₁.1) * p₂.1⁻¹ := by rw [hgeq]
          _ = p₁.1 * p₂.1⁻¹ := by group
      have hmemK : (a l₁)⁻¹ * a l₂ ∈ K := by
        rw [hrat]
        refine Finset.mem_union_right _ (Finset.mem_image.mpr ⟨(p₁.1, p₂.1), Finset.mem_product.mpr
          ⟨Finset.mem_biUnion.mpr ⟨l₁, Finset.mem_univ _, Finset.mem_image.mpr ⟨p₁, hp1, rfl⟩⟩,
           Finset.mem_biUnion.mpr ⟨l₂, Finset.mem_univ _, Finset.mem_image.mpr ⟨p₂, hp2, rfl⟩⟩⟩, rfl⟩)
      exact hsep l₁ l₂ hne hmemK
    -- 3. Product of translated characters = `signChar (⋃ l, transA a l)`.
    have hprod_char : ∀ x : SignSpace k,
        (∏ l : Fin r, signChar (A l) (shiftAct (a l)⁻¹ x)) =
          signChar (Finset.univ.biUnion (transA a)) x := by
      intro x
      have h1 : ∀ l : Fin r, signChar (A l) (shiftAct (a l)⁻¹ x) = signChar (transA a l) x := by
        intro l; rw [signChar_shiftAct, inv_inv]
      simp_rw [h1]
      unfold signChar
      rw [Finset.prod_biUnion (fun l₁ _ l₂ _ hne => hdisjA l₁ l₂ hne)]
    -- 4. And `⋃ l, transA a l = parityBoundary (⋃ l, transD l)`.
    have hbdry_l : ∀ l : Fin r,
        transA a l = parityBoundary ((transD l).image (fun q => (q.1, (q.2 : ℤ)))) := by
      intro l
      dsimp [transA]
      rw [hDl l, parityBoundary_translate]
      congr 1
      ext p
      simp only [Finset.mem_image, transD, Prod.exists]
      exact ⟨fun ⟨_, _, ⟨g, n, hgn, h1⟩, h2⟩ => ⟨a l * g, n, ⟨g, n, hgn, rfl⟩, by
          rcases Prod.mk.inj h1 with ⟨rfl, rfl⟩; exact h2⟩,
        fun ⟨_, _, ⟨g, n, hgn, h1⟩, h2⟩ => ⟨g, (n : ℤ), ⟨g, n, hgn, rfl⟩, by
          rcases Prod.mk.inj h1 with ⟨rfl, rfl⟩; exact h2⟩⟩
    have hbdry_all : Finset.univ.biUnion (transA a) =
        parityBoundary ((Finset.univ.biUnion transD).image (fun q => (q.1, (q.2 : ℤ)))) := by
      -- Prove via pointwise `signChar` equality!
      have hchar_eq : ∀ x : SignSpace k,
          signChar (Finset.univ.biUnion (transA a)) x =
          signChar (parityBoundary ((Finset.univ.biUnion transD).image (fun q => (q.1, (q.2 : ℤ))))) x := by
        intro x
        rw [← prod_signVal_parity_eq_signChar]
        have hdisjD : ∀ l₁ l₂ : Fin r, l₁ ≠ l₂ → Disjoint (transD l₁) (transD l₂) := by
          intro l₁ l₂ hne
          rw [Finset.disjoint_left]
          intro q hq1 hq2
          exact Finset.disjoint_left.mp (hdisjC l₁ l₂ hne)
            (Finset.mem_image_of_mem _ hq1) (Finset.mem_image_of_mem _ hq2)
        have hinj_z : Function.Injective (fun q : FreeGen k × ℕ+ => (q.1, (q.2 : ℤ))) := by
          rintro ⟨g₁, n₁⟩ ⟨g₂, n₂⟩ h
          simp only [Prod.mk.injEq] at h
          exact Prod.ext h.1 (PNat.eq (Int.ofNat.inj h.2))
        rw [Finset.prod_image (fun x _ y _ h => hinj_z h),
          Finset.prod_biUnion (fun l₁ _ l₂ _ hne => hdisjD l₁ l₂ hne)]
        unfold signChar
        rw [Finset.prod_biUnion (fun l₁ _ l₂ _ hne => hdisjA l₁ l₂ hne)]
        refine Finset.prod_congr rfl fun l _ => ?_
        change signChar (transA a l) x = _
        rw [hbdry_l l, ← prod_signVal_parity_eq_signChar,
          Finset.prod_image (fun x _ y _ h => hinj_z h)]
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
          dsimp [xc]
          have hdc : d ≠ c := fun h => hc (h ▸ hd)
          rw [if_neg hdc, signVal_zero]
      have hceq := hchar_eq xc
      rw [hval, hval] at hceq
      by_cases h1 : c ∈ Finset.univ.biUnion (transA a) <;>
        by_cases h2 : c ∈ parityBoundary ((Finset.univ.biUnion transD).image (fun q => (q.1, (q.2 : ℤ))))
      · exact hiff ⟨fun _ => h2, fun _ => h1⟩
      · rw [if_pos h1, if_neg h2] at hceq; norm_num at hceq
      · rw [if_neg h1, if_pos h2] at hceq; norm_num at hceq
      · exact hiff ⟨fun h => absurd h h1, fun h => absurd h h2⟩
    -- 5. Compute the integral: exact equality!
    have hexact : ∫ x, (∏ l : Fin r, signChar (A l) (shiftAct (a l)⁻¹ x)) ∂(mu hk) =
        ∏ l : Fin r, ∫ x, signChar (A l) x ∂(mu hk) := by
      simp_rw [hprod_char]
      rw [hbdry_all, eq1_integral_signChar_boundary hk, integral_parityLaw_prod]
      have hC_eq : (Finset.univ.biUnion transD).image Prod.fst =
          Finset.univ.biUnion (fun l => (transD l).image Prod.fst) := by
        ext g
        simp only [Finset.mem_image, Finset.mem_biUnion, Finset.mem_univ, true_and]
        exact ⟨fun ⟨q, ⟨l, hql⟩, hqg⟩ => ⟨l, q, hql, hqg⟩, fun ⟨l, q, hql, hqg⟩ => ⟨q, ⟨l, hql⟩, hqg⟩⟩
      rw [hC_eq, Finset.prod_biUnion (fun l₁ _ l₂ _ hne => hdisjC l₁ l₂ hne)]
      refine Finset.prod_congr rfl fun l _ => ?_
      have hfil : ∀ g ∈ (transD l).image Prod.fst,
          (Finset.univ.biUnion transD).filter (fun q => q.1 = g) =
          (transD l).filter (fun q => q.1 = g) := by
        intro g hg
        ext q
        simp only [Finset.mem_filter, Finset.mem_biUnion, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨⟨l', hql'⟩, hqg⟩
          by_cases hll : l' = l
          · subst hll; exact ⟨hql', hqg⟩
          · exfalso
            exact Finset.disjoint_left.mp (hdisjC l l' (Ne.symm hll)) hg
              (hqg ▸ Finset.mem_image_of_mem _ hql')
        · rintro ⟨hql, hqg⟩; exact ⟨⟨l, hql⟩, hqg⟩
      rw [Finset.prod_congr rfl fun g hg => by rw [hfil g hg]]
      rw [← integral_parityLaw_prod, ← eq1_integral_signChar_boundary hk, ← hbdry_l l]
      -- Now `∫ signChar (transA a l) ∂mu = ∫ signChar (A l) ∂mu` by G-invariance!
      have hmp := measurePreserving_shiftAct hk (a l)⁻¹
      have hmeas_char : Measurable (signChar (A l)) :=
        Finset.measurable_prod (A l) fun c _ => (measurable_of_countable signVal).comp (measurable_pi_apply c)
      have him := integral_map (μ := mu hk) (φ := shiftAct (a l)⁻¹) (f := signChar (A l))
        hmp.measurable.aemeasurable hmeas_char.aestronglyMeasurable
      rw [hmp.map_eq] at him
      rw [him]
      congr 1; funext x
      rw [signChar_shiftAct, inv_inv]
    rw [hexact, sub_self, abs_zero]
    exact hε
  · -- Case 2: some `l₀` has `∫ signChar (A l₀) ∂mu = 0`, so target product is `0`!
    push Not at hall
    rcases hall with ⟨l₀, hl₀⟩
    have hprod_zero : (∏ l : Fin r, ∫ x, signChar (A l) x ∂(mu hk)) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ l₀) hl₀
    rcases uniform_moment_finiteness (k := k) hε with ⟨M, L, hML⟩
    let B : ℕ := 2 * M * (L + 1)
    let K : Finset (FreeGen k) :=
      ((U ×ˢ wordBall k B) ×ˢ U).image (fun p => p.1.1 * p.1.2 * p.2⁻¹)
    refine ⟨K, fun a hsep => ?_⟩
    rw [hprod_zero, sub_zero]
    by_contra hge
    push Not at hge
    -- First, translated supports `transA a l` are pairwise disjoint (since `1 ∈ wordBall k B`).
    have hdisjA : ∀ l₁ l₂ : Fin r, l₁ ≠ l₂ → Disjoint (transA a l₁) (transA a l₂) := by
      intro l₁ l₂ hne
      rw [Finset.disjoint_left]
      intro c hc1 hc2
      rcases Finset.mem_image.mp hc1 with ⟨⟨i₁, u₁⟩, hu1, h1⟩
      rcases Finset.mem_image.mp hc2 with ⟨⟨i₂, u₂⟩, hu2, h2⟩
      have heq : a l₁ * u₁ = a l₂ * u₂ :=
        (congrArg Prod.snd h1).trans (congrArg Prod.snd h2).symm
      have hrat : (a l₁)⁻¹ * a l₂ = u₁ * 1 * u₂⁻¹ := by
        calc (a l₁)⁻¹ * a l₂ = (a l₁)⁻¹ * (a l₂ * u₂) * u₂⁻¹ := by group
          _ = (a l₁)⁻¹ * (a l₁ * u₁) * u₂⁻¹ := by rw [heq]
          _ = u₁ * 1 * u₂⁻¹ := by group
      have h1B : (1 : FreeGen k) ∈ wordBall k B :=
        mem_wordBall_of_wordLen_le B 1 (by simp [wordLen_one])
      have hmemK : (a l₁)⁻¹ * a l₂ ∈ K := by
        rw [hrat]
        exact Finset.mem_image.mpr ⟨((u₁, 1), u₂), Finset.mem_product.mpr ⟨Finset.mem_product.mpr
          ⟨Finset.mem_biUnion.mpr ⟨l₁, Finset.mem_univ _, Finset.mem_image.mpr ⟨(i₁, u₁), hu1, rfl⟩⟩,
           h1B⟩,
           Finset.mem_biUnion.mpr ⟨l₂, Finset.mem_univ _, Finset.mem_image.mpr ⟨(i₂, u₂), hu2, rfl⟩⟩⟩, rfl⟩
      exact hsep l₁ l₂ hne hmemK
    have hprod_char : ∀ x : SignSpace k,
        (∏ l : Fin r, signChar (A l) (shiftAct (a l)⁻¹ x)) =
          signChar (Finset.univ.biUnion (transA a)) x := by
      intro x
      have h1 : ∀ l : Fin r, signChar (A l) (shiftAct (a l)⁻¹ x) = signChar (transA a l) x := by
        intro l; rw [signChar_shiftAct, inv_inv]
      simp_rw [h1]
      unfold signChar
      rw [Finset.prod_biUnion (fun l₁ _ l₂ _ hne => hdisjA l₁ l₂ hne)]
    simp_rw [hprod_char] at hge
    -- Since `|∫ signChar (⋃ transA) ∂mu| ≥ ε > 0`, Eq. (1) produces `D` with `n ≤ M` and `D.card ≤ L`.
    have hne0 : ∫ x, signChar (Finset.univ.biUnion (transA a)) x ∂(mu hk) ≠ 0 := by
      intro h0; rw [h0, abs_zero] at hge; linarith
    have hexD : ∃ D : Finset (FreeGen k × ℕ+),
        Finset.univ.biUnion (transA a) = parityBoundary (D.image (fun q => (q.1, (q.2 : ℤ)))) := by
      by_contra hnot
      exact hne0 (eq1_integral_signChar_other hk _ hnot)
    rcases hexD with ⟨D, hD_bdry⟩
    rw [hD_bdry, eq1_integral_signChar_boundary hk D] at hge
    rcases hML D hge with ⟨hM, hL⟩
    -- Key localization claim: if two pairs `p, q ∈ D` are in the same `pairAdj D` component,
    -- and `c₁ ∈ pairCoords p ∩ transA a l₁`, `c₂ ∈ pairCoords q ∩ transA a l₂`, then `l₁ = l₂`!
    have hloc : ∀ {p q : FreeGen k × ℕ+}, Relation.ReflTransGen (pairAdj D) p q →
        p ∈ D → q ∈ D →
        ∀ {l₁ l₂ : Fin r} {c₁ c₂ : Coord k},
          c₁ ∈ pairCoords (p.1, (p.2 : ℤ)) → c₁ ∈ transA a l₁ →
          c₂ ∈ pairCoords (q.1, (q.2 : ℤ)) → c₂ ∈ transA a l₂ → l₁ = l₂ := by
      intro p q hrel hp hq l₁ l₂ c₁ c₂ hc1p hc1A hc2q hc2A
      by_contra hne
      rcases Finset.mem_image.mp hc1p with ⟨i₁, _, hi1⟩
      rcases Finset.mem_image.mp hc2q with ⟨i₂, _, hi2⟩
      rcases Finset.mem_image.mp hc1A with ⟨⟨j₁, u₁⟩, hu1, hA1⟩
      rcases Finset.mem_image.mp hc2A with ⟨⟨j₂, u₂⟩, hu2, hA2⟩
      have heq1 : a l₁ * u₁ = p.1 * (gen i₁) ^ (p.2 : ℤ) :=
        (congrArg Prod.snd hA1).trans (congrArg Prod.snd hi1).symm
      have heq2 : a l₂ * u₂ = q.1 * (gen i₂) ^ (q.2 : ℤ) :=
        (congrArg Prod.snd hA2).trans (congrArg Prod.snd hi2).symm
      set w : FreeGen k := (gen i₁) ^ (-(p.2 : ℤ)) * (p.1⁻¹ * q.1) * (gen i₂) ^ (q.2 : ℤ)
      have hw_len : wordLen w ≤ B := by
        have hcomp_len : wordLen (p.1⁻¹ * q.1) ≤ 2 * M * L :=
          le_trans (wordLen_component_le hM hrel) (Nat.mul_le_mul_left (2 * M) hL)
        have h1 : wordLen ((gen i₁) ^ (-(p.2 : ℤ))) ≤ M := by
          rw [wordLen_gen_zpow]; simp [hM p hp]
        have h2 : wordLen ((gen i₂) ^ (q.2 : ℤ)) ≤ M := by
          rw [wordLen_gen_zpow]; simp [hM q hq]
        calc wordLen w
            ≤ wordLen ((gen i₁) ^ (-(p.2 : ℤ)) * (p.1⁻¹ * q.1)) + wordLen ((gen i₂) ^ (q.2 : ℤ)) :=
              wordLen_mul_le _ _
          _ ≤ wordLen ((gen i₁) ^ (-(p.2 : ℤ))) + wordLen (p.1⁻¹ * q.1) + wordLen ((gen i₂) ^ (q.2 : ℤ)) :=
              Nat.add_le_add_right (wordLen_mul_le _ _) _
          _ ≤ M + 2 * M * L + M := by omega
          _ = B := by dsimp [B]; ring
      have hrat : (a l₁)⁻¹ * a l₂ = u₁ * w * u₂⁻¹ := by
        dsimp [w]
        calc (a l₁)⁻¹ * a l₂ = u₁ * (a l₁ * u₁)⁻¹ * (a l₂ * u₂) * u₂⁻¹ := by group
          _ = u₁ * (p.1 * (gen i₁) ^ (p.2 : ℤ))⁻¹ * (q.1 * (gen i₂) ^ (q.2 : ℤ)) * u₂⁻¹ := by
              rw [heq1, heq2]
          _ = u₁ * ((gen i₁) ^ (-(p.2 : ℤ)) * (p.1⁻¹ * q.1) * (gen i₂) ^ (q.2 : ℤ)) * u₂⁻¹ := by
              rw [mul_inv_rev, zpow_neg]; group
      have hmemK : (a l₁)⁻¹ * a l₂ ∈ K := by
        rw [hrat]
        exact Finset.mem_image.mpr ⟨((u₁, w), u₂), Finset.mem_product.mpr ⟨Finset.mem_product.mpr
          ⟨Finset.mem_biUnion.mpr ⟨l₁, Finset.mem_univ _, Finset.mem_image.mpr ⟨(j₁, u₁), hu1, rfl⟩⟩,
           mem_wordBall_of_wordLen_le B w hw_len⟩,
           Finset.mem_biUnion.mpr ⟨l₂, Finset.mem_univ _, Finset.mem_image.mpr ⟨(j₂, u₂), hu2, rfl⟩⟩⟩, rfl⟩
      exact hsep l₁ l₂ hne hmemK
    -- Define `D₀`: all `p ∈ D` whose component meets `transA a l₀` in a boundary coordinate!
    let D₀ : Finset (FreeGen k × ℕ+) := D.filter fun p =>
      ∃ q ∈ D, Relation.ReflTransGen (pairAdj D) p q ∧
        ∃ c ∈ transA a l₀, c ∈ pairCoords (q.1, (q.2 : ℤ))
    let D₁ : Finset (FreeGen k × ℕ+) := D \ D₀
    -- `D₀` and `D₁` have disjoint centers AND disjoint `pairCoords`!
    have hD_rel_symm : ∀ {p q}, Relation.ReflTransGen (pairAdj D) p q →
        Relation.ReflTransGen (pairAdj D) q p := by
      intro p q h
      induction h with
      | refl => exact Relation.ReflTransGen.refl
      | tail _ hstep ih => exact Relation.ReflTransGen.head (pairAdj_symm hstep) ih
    have hD_closed : ∀ {p q}, p ∈ D₀ → pairAdj D p q → q ∈ D₀ := by
      intro p q hp hadj
      rcases Finset.mem_filter.mp hp with ⟨_, r, hr, hpr, c, hcA, hcr⟩
      exact Finset.mem_filter.mpr ⟨hadj.2.1, r, hr,
        Relation.ReflTransGen.head (pairAdj_symm hadj) hpr, c, hcA, hcr⟩
    have hdisj_centers : Disjoint (D₀.image Prod.fst) (D₁.image Prod.fst) := by
      rw [Finset.disjoint_left]
      intro g hg0 hg1
      rcases Finset.mem_image.mp hg0 with ⟨p, hp0, rfl⟩
      rcases Finset.mem_image.mp hg1 with ⟨q, hq1, hgeq⟩
      have hpD : p ∈ D := (Finset.mem_filter.mp hp0).1
      have hqD : q ∈ D := (Finset.mem_sdiff.mp hq1).1
      have hqnot : q ∉ D₀ := (Finset.mem_sdiff.mp hq1).2
      exact hqnot (hD_closed hp0 ⟨hpD, hqD, Or.inl hgeq.symm⟩)
    -- Show `parityBoundary (D₀.image ...) = transA a l₀`!
    have hbdry0 : parityBoundary (D₀.image (fun q => (q.1, (q.2 : ℤ)))) = transA a l₀ := by
      have hinj_z : Function.Injective (fun q : FreeGen k × ℕ+ => (q.1, (q.2 : ℤ))) := by
        rintro ⟨g₁, n₁⟩ ⟨g₂, n₂⟩ h; simp only [Prod.mk.injEq] at h
        exact Prod.ext h.1 (PNat.eq (Int.ofNat.inj h.2))
      have hno_cross : ∀ p ∈ D₀, ∀ q ∈ D₁, ∀ c : Coord k,
          c ∈ pairCoords (p.1, (p.2 : ℤ)) → c ∉ pairCoords (q.1, (q.2 : ℤ)) := by
        intro p hp0 q hq1 c hcp hcq
        have hpD : p ∈ D := (Finset.mem_filter.mp hp0).1
        have hqD : q ∈ D := (Finset.mem_sdiff.mp hq1).1
        exact (Finset.mem_sdiff.mp hq1).2 (hD_closed hp0 ⟨hpD, hqD, Or.inr ⟨c, hcp, hcq⟩⟩)
      ext c
      constructor
      · intro hc
        -- `c ∈ parityBoundary D₀'` implies `c ∈ parityBoundary D'` (since `D₁` has no pair containing `c`!),
        -- hence `c ∈ transA a l` for some `l`; by `hloc` we must have `l = l₀`!
        unfold parityBoundary at hc
        rcases Finset.mem_filter.mp hc with ⟨hcU, hodd⟩
        rcases Finset.mem_biUnion.mp hcU with ⟨p', hp', hcp'⟩
        rcases Finset.mem_image.mp hp' with ⟨p, hp0, rfl⟩
        have hfil_eq : (D.image (fun q => (q.1, (q.2 : ℤ)))).filter (fun q => c ∈ pairCoords q) =
            (D₀.image (fun q => (q.1, (q.2 : ℤ)))).filter (fun q => c ∈ pairCoords q) := by
          ext q'
          simp only [Finset.mem_filter, Finset.mem_image]
          constructor
          · rintro ⟨⟨q, hqD, rfl⟩, hcq⟩
            by_cases hq0 : q ∈ D₀
            · exact ⟨⟨q, hq0, rfl⟩, hcq⟩
            · exact absurd hcq (hno_cross p hp0 q (Finset.mem_sdiff.mpr ⟨hqD, hq0⟩) c hcp')
          · rintro ⟨⟨q, hq0, rfl⟩, hcq⟩
            exact ⟨⟨q, (Finset.mem_filter.mp hq0).1, rfl⟩, hcq⟩
        have hcD : c ∈ parityBoundary (D.image (fun q => (q.1, (q.2 : ℤ)))) := by
          unfold parityBoundary
          rw [Finset.mem_filter, hfil_eq]
          exact ⟨Finset.mem_biUnion.mpr ⟨(p.1, (p.2 : ℤ)),
            Finset.mem_image.mpr ⟨p, (Finset.mem_filter.mp hp0).1, rfl⟩, hcp'⟩, hodd⟩
        rw [← hD_bdry] at hcD
        rcases Finset.mem_biUnion.mp hcD with ⟨l, _, hcl⟩
        rcases Finset.mem_filter.mp hp0 with ⟨hpD, r, hrD, hpr, c', hc'A, hc'r⟩
        have hl_eq : l = l₀ := hloc hpr hpD hrD hcp' hcl hc'r hc'A
        rwa [← hl_eq]
      · intro hc
        -- `c ∈ transA a l₀ ⊆ parityBoundary D'`; every pair `p ∈ D` containing `c` automatically lies in `D₀`!
        have hcD : c ∈ parityBoundary (D.image (fun q => (q.1, (q.2 : ℤ)))) := by
          rw [← hD_bdry]; exact Finset.mem_biUnion.mpr ⟨l₀, Finset.mem_univ _, hc⟩
        unfold parityBoundary at hcD ⊢
        rcases Finset.mem_filter.mp hcD with ⟨hcU, hodd⟩
        have hfil_eq : (D₀.image (fun q => (q.1, (q.2 : ℤ)))).filter (fun q => c ∈ pairCoords q) =
            (D.image (fun q => (q.1, (q.2 : ℤ)))).filter (fun q => c ∈ pairCoords q) := by
          ext q'
          simp only [Finset.mem_filter, Finset.mem_image]
          constructor
          · rintro ⟨⟨q, hq0, rfl⟩, hcq⟩
            exact ⟨⟨q, (Finset.mem_filter.mp hq0).1, rfl⟩, hcq⟩
          · rintro ⟨⟨q, hqD, rfl⟩, hcq⟩
            exact ⟨⟨q, Finset.mem_filter.mpr ⟨hqD, q, hqD, Relation.ReflTransGen.refl, c, hc, hcq⟩, rfl⟩, hcq⟩
        rw [Finset.mem_filter, hfil_eq]
        refine ⟨?_, hodd⟩
        rcases Finset.mem_biUnion.mp hcU with ⟨q', hq', hcq'⟩
        rcases Finset.mem_image.mp hq' with ⟨q, hqD, rfl⟩
        exact Finset.mem_biUnion.mpr ⟨(q.1, (q.2 : ℤ)),
          Finset.mem_image.mpr ⟨q, Finset.mem_filter.mpr ⟨hqD, q, hqD, Relation.ReflTransGen.refl, c, hc, hcq'⟩, rfl⟩,
          hcq'⟩
    -- Now factor `∫ ∏_D ∂parityLaw = (∫ ∏_{D₀}) * (∫ ∏_{D₁})`!
    have hsplit_int : ∫ p, (∏ q ∈ D, signVal (p q.1 q.2)) ∂(parityLaw k) =
        (∫ p, (∏ q ∈ D₀, signVal (p q.1 q.2)) ∂(parityLaw k)) *
        (∫ p, (∏ q ∈ D₁, signVal (p q.1 q.2)) ∂(parityLaw k)) := by
      rw [integral_parityLaw_prod D, integral_parityLaw_prod D₀, integral_parityLaw_prod D₁]
      have hU : D.image Prod.fst = D₀.image Prod.fst ∪ D₁.image Prod.fst := by
        rw [← Finset.image_union, show D₀ ∪ D₁ = D from Finset.union_sdiff_of_subset (Finset.filter_subset _ D)]
      rw [hU, Finset.prod_union hdisj_centers]
      congr 1
      · refine Finset.prod_congr rfl fun g hg => ?_
        have hfeq : D.filter (fun q => q.1 = g) = D₀.filter (fun q => q.1 = g) := by
          ext q; simp only [Finset.mem_filter]
          constructor
          · rintro ⟨hqD, rfl⟩
            by_cases hq0 : q ∈ D₀
            · exact ⟨hq0, rfl⟩
            · exfalso
              exact Finset.disjoint_left.mp hdisj_centers hg
                (Finset.mem_image_of_mem _ (Finset.mem_sdiff.mpr ⟨hqD, hq0⟩))
          · rintro ⟨hq0, rfl⟩; exact ⟨(Finset.mem_filter.mp hq0).1, rfl⟩
        rw [hfeq]
      · refine Finset.prod_congr rfl fun g hg => ?_
        have hfeq : D.filter (fun q => q.1 = g) = D₁.filter (fun q => q.1 = g) := by
          ext q; simp only [Finset.mem_filter]
          constructor
          · rintro ⟨hqD, rfl⟩
            by_cases hq0 : q ∈ D₀
            · exfalso
              exact Finset.disjoint_left.mp hdisj_centers (Finset.mem_image_of_mem _ hq0) hg
            · exact ⟨Finset.mem_sdiff.mpr ⟨hqD, hq0⟩, rfl⟩
          · rintro ⟨hq1, rfl⟩; exact ⟨(Finset.mem_sdiff.mp hq1).1, rfl⟩
        rw [hfeq]
    -- But `∫ ∏_{D₀} = ∫ signChar (transA a l₀) ∂mu = ∫ signChar (A l₀) ∂mu = 0`!
    have hD0_zero : ∫ p, (∏ q ∈ D₀, signVal (p q.1 q.2)) ∂(parityLaw k) = 0 := by
      rw [← eq1_integral_signChar_boundary hk D₀, hbdry0]
      have hmp := measurePreserving_shiftAct hk (a l₀)⁻¹
      have hmeas_char : Measurable (signChar (A l₀)) :=
        Finset.measurable_prod (A l₀) fun c _ => (measurable_of_countable signVal).comp (measurable_pi_apply c)
      have him := integral_map (μ := mu hk) (φ := shiftAct (a l₀)⁻¹) (f := signChar (A l₀))
        hmp.measurable.aemeasurable hmeas_char.aestronglyMeasurable
      rw [hmp.map_eq] at him
      have heq : ∫ x, signChar (transA a l₀) x ∂(mu hk) = ∫ x, signChar (A l₀) x ∂(mu hk) := by
        rw [him]; congr 1; funext x; rw [signChar_shiftAct, inv_inv]
      rw [heq, hl₀]
    rw [hsplit_int, hD0_zero, zero_mul, abs_zero] at hge
    linarith

/-! ### Part 4: Cylinder Approximation in `L^1` (Reusable for Sections 3 & 4) -/

/-- A function `g : (I → Sign) → ℂ` depends only on coordinates in a finite set `F`. -/
def IsCylinderFn {I : Type*} (F : Finset I) (g : (I → Sign) → ℂ) : Prop :=
  ∀ x y : I → Sign, (∀ i ∈ F, x i = y i) → g x = g y

lemma measurable_of_isCylinderFn {I : Type*} {F : Finset I} {g : (I → Sign) → ℂ}
    (hg : IsCylinderFn F g) : Measurable g := by
  let g_fin : ((i : F) → Sign) → ℂ := fun v => g (fun i => if hi : i ∈ F then v ⟨i, hi⟩ else 0)
  have hfact : g = g_fin ∘ Finset.restrict F := by
    funext x
    apply hg
    intro i hi
    simp [Finset.restrict_def, hi]
  rw [hfact]
  exact (measurable_of_countable g_fin).comp (Finset.measurable_restrict F)

/-- Every cylinder function `g` on `SignSpace k` is a finite `ℂ`-linear combination of `signChar A` (`A ⊆ F`). -/
lemma cylinderFn_fourier_expansion {k : ℕ} {F : Finset (Coord k)} {g : SignSpace k → ℂ}
    (hg : IsCylinderFn F g) :
    ∃ coeff : Finset (Coord k) → ℂ, ∀ x : SignSpace k,
      g x = ∑ A ∈ F.powerset, coeff A * (signChar A x : ℂ) := by
  let extV (v : (c : F) → Sign) : SignSpace k := fun c => if hc : c ∈ F then v ⟨c, hc⟩ else 0
  let coeff (A : Finset (Coord k)) : ℂ :=
    (((2 : ℝ) ^ F.card)⁻¹ : ℂ) * ∑ v : (c : F) → Sign, g (extV v) * ((∏ c ∈ A, signVal (extV v c) : ℝ) : ℂ)
  refine ⟨coeff, fun x => ?_⟩
  have hpt : g x = ∑ v : (c : F) → Sign, g (extV v) *
      ((if ∀ c ∈ F, x c = extV v c then (1 : ℝ) else 0) : ℂ) := by
    let vx : (c : F) → Sign := fun c => x c.1
    rw [Finset.sum_eq_single vx
      (fun v _ hv => by
        have hnot : ¬ ∀ c ∈ F, x c = extV v c := by
          intro hall
          apply hv
          funext ⟨c, hc⟩
          have := hall c hc
          simp only [extV, hc, ↓reduceDIte] at this
          exact this.symm
        rw [if_neg hnot]; simp only [Complex.ofReal_zero, mul_zero])
      (fun hno => absurd (Finset.mem_univ vx) hno)]
    have hall : ∀ c ∈ F, x c = extV vx c := fun c hc => by simp [extV, vx, hc]
    rw [if_pos hall, Complex.ofReal_one, mul_one]
    exact hg x (extV vx) hall
  rw [hpt]
  have hfour : ∀ v : (c : F) → Sign,
      (if ∀ c ∈ F, x c = extV v c then ((1 : ℝ) : ℂ) else 0) =
      ((((2 : ℝ) ^ F.card)⁻¹ : ℝ) : ℂ) *
        ∑ A ∈ F.powerset, ((∏ i ∈ A, signVal (extV v i) : ℝ) : ℂ) * ((∏ i ∈ A, signVal (x i) : ℝ) : ℂ) := by
    intro v
    have h := congrArg Complex.ofReal (fourier_indicator_eq F (extV v) x).symm
    rw [Complex.ofReal_mul, Complex.ofReal_sum] at h
    have hite : ((if ∀ i ∈ F, x i = extV v i then (1 : ℝ) else 0 : ℝ) : ℂ) =
        if ∀ c ∈ F, x c = extV v c then ((1 : ℝ) : ℂ) else 0 := by split_ifs <;> simp
    rw [hite] at h
    rw [h]
    congr 1
    refine Finset.sum_congr rfl fun A _ => Complex.ofReal_mul _ _
  simp_rw [hfour]
  have hpush : ∀ v : (c : F) → Sign,
      g (extV v) * (((((2 : ℝ) ^ F.card)⁻¹ : ℝ) : ℂ) *
        ∑ A ∈ F.powerset, ((∏ i ∈ A, signVal (extV v i) : ℝ) : ℂ) * ((∏ i ∈ A, signVal (x i) : ℝ) : ℂ)) =
      ∑ A ∈ F.powerset,
        ((((2 : ℝ) ^ F.card)⁻¹ : ℝ) : ℂ) * (g (extV v) * ((∏ i ∈ A, signVal (extV v i) : ℝ) : ℂ)) *
          ((∏ i ∈ A, signVal (x i) : ℝ) : ℂ) := by
    intro v
    rw [← mul_assoc, mul_comm (g (extV v)), Finset.mul_sum]
    refine Finset.sum_congr rfl fun A _ => by ring
  simp_rw [hpush]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun A _ => ?_
  dsimp [coeff, signChar]
  rw [Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun v _ => by
    rw [Complex.ofReal_inv, Complex.ofReal_pow, Complex.ofReal_ofNat]

/-- Every measurable set in `I → Sign` (`Countable I`) can be approximated in measure by a finite cylinder set. -/
lemma exists_cylinder_set_approx {I : Type*} [Countable I] {μ : Measure (I → Sign)}
    [IsProbabilityMeasure μ] {E : Set (I → Sign)} (hE : MeasurableSet E)
    {η : ℝ≥0∞} (hη : 0 < η) :
    ∃ (F : Finset I) (S : Set ((i : F) → Sign)),
      μ (symmDiff E (Finset.restrict F ⁻¹' S)) < η := by
  let 𝒜 : Set (Set (I → Sign)) :=
    {E | MeasurableSet E ∧ ∀ ε : ℝ≥0∞, 0 < ε → ε ≠ ⊤ →
      ∃ (F : Finset I) (S : Set ((i : F) → Sign)),
        μ (symmDiff E (Finset.restrict F ⁻¹' S)) < ε}
  let m𝒜 : MeasurableSpace (I → Sign) :=
    { MeasurableSet' := fun E => E ∈ 𝒜
      measurableSet_empty := ⟨MeasurableSet.empty, fun ε hε _ => ⟨∅, ∅, by simpa using hε⟩⟩
      measurableSet_compl := fun E hE =>
        ⟨hE.1.compl, fun ε hε hεtop => by
          rcases hE.2 ε hε hεtop with ⟨F, S, hFS⟩
          refine ⟨F, Sᶜ, ?_⟩
          have heq : symmDiff Eᶜ (Finset.restrict F ⁻¹' Sᶜ) = symmDiff E (Finset.restrict F ⁻¹' S) := by
            ext x; simp [symmDiff]; tauto
          rwa [heq]⟩
      measurableSet_iUnion := fun f hf =>
        ⟨MeasurableSet.iUnion (fun n => (hf n).1), fun ε hε hεtop => by
          have hε2 : 0 < ε / 2 := ENNReal.half_pos hε.ne'
          have hε2top : ε / 2 ≠ ⊤ := ENNReal.div_ne_top hεtop (by norm_num)
          let U (N : ℕ) : Set (I → Sign) := ⋃ n < N, f n
          have hU_meas : ∀ N, MeasurableSet (U N) := fun N =>
            MeasurableSet.iUnion fun n => MeasurableSet.iUnion fun _ => (hf n).1
          have hmono : Monotone U := fun a b hab x hx => by
            rcases Set.mem_iUnion.mp hx with ⟨n, hn⟩
            rcases Set.mem_iUnion.mp hn with ⟨hna, hfx⟩
            exact Set.mem_iUnion.mpr ⟨n, Set.mem_iUnion.mpr ⟨lt_of_lt_of_le hna hab, hfx⟩⟩
          have hunion : (⋃ N, U N) = ⋃ n, f n := by
            ext x; simp only [Set.mem_iUnion, U]
            exact ⟨fun ⟨_, n, _, hx⟩ => ⟨n, hx⟩, fun ⟨n, hx⟩ => ⟨n + 1, n, Nat.lt_succ_self n, hx⟩⟩
          have htail : ∃ N : ℕ, μ ((⋃ n, f n) \ U N) < ε / 2 := by
            have htend := MeasureTheory.tendsto_measure_iUnion_atTop (μ := μ) hmono
            rw [hunion] at htend
            have hfin : μ (⋃ n, f n) ≠ ⊤ := measure_ne_top _ _
            have hsub_eq : ∀ N, μ ((⋃ n, f n) \ U N) = μ (⋃ n, f n) - μ (U N) := fun N =>
              measure_sdiff (fun x hx => hunion ▸ Set.mem_iUnion.mpr ⟨N, hx⟩) (hU_meas N).nullMeasurableSet
                (measure_ne_top _ _)
            by_cases h0 : μ (⋃ n, f n) = 0
            · refine ⟨0, ?_⟩; rw [hsub_eq, h0, zero_tsub]; exact hε2
            · have hlt : μ (⋃ n, f n) - ε / 2 < μ (⋃ n, f n) :=
                ENNReal.sub_lt_self hfin h0 hε2.ne'
              rcases (Filter.eventually_atTop.mp (htend.eventually (Ioi_mem_nhds hlt))) with ⟨N, hN⟩
              refine ⟨N, ?_⟩
              rw [hsub_eq]
              have hN' : μ (⋃ n, f n) - ε / 2 < μ (U N) := hN N le_rfl
              have hle_sum : μ (⋃ n, f n) ≤ (μ (⋃ n, f n) - ε / 2) + ε / 2 := le_tsub_add
              have hlt_add : μ (⋃ n, f n) < μ (U N) + ε / 2 :=
                lt_of_le_of_lt hle_sum (ENNReal.add_lt_add_right hε2top hN')
              exact ENNReal.sub_lt_of_lt_add (measure_mono (fun x hx => hunion ▸ Set.mem_iUnion.mpr ⟨N, hx⟩))
                (by rwa [add_comm])
          rcases htail with ⟨N, hNtail⟩
          by_cases hN0 : N = 0
          · subst hN0
            refine ⟨∅, ∅, ?_⟩
            have hU0 : U 0 = ∅ := by ext x; simp [U]
            rw [hU0, Set.sdiff_empty] at hNtail
            have hsd : symmDiff (⋃ n, f n) (Finset.restrict (∅ : Finset I) ⁻¹' ∅) = ⋃ n, f n := by
              ext x; simp [symmDiff]
            rw [hsd]
            exact lt_of_lt_of_le hNtail ENNReal.half_le_self
          · have hstep_eps : 0 < (ε / 2) / (N : ℝ≥0∞) :=
              ENNReal.div_pos hε2.ne' (by simp)
            have hstep_top : (ε / 2) / (N : ℝ≥0∞) ≠ ⊤ :=
              ENNReal.div_ne_top hε2top (by positivity)
            have happrox : ∀ n : Fin N, ∃ (Fn : Finset I) (Sn : Set ((i : Fn) → Sign)),
                μ (symmDiff (f n.1) (Finset.restrict Fn ⁻¹' Sn)) < (ε / 2) / (N : ℝ≥0∞) :=
              fun n => (hf n.1).2 _ hstep_eps hstep_top
            choose Fn Sn hFnSn using happrox
            let F : Finset I := Finset.univ.biUnion Fn
            let S : Set ((i : F) → Sign) :=
              ⋃ n : Fin N, {v | (fun i : Fn n => v ⟨i.1, Finset.mem_biUnion.mpr ⟨n, Finset.mem_univ _, i.2⟩⟩) ∈ Sn n}
            refine ⟨F, S, ?_⟩
            have hpre : Finset.restrict F ⁻¹' S = ⋃ n : Fin N, Finset.restrict (π := fun _ : I => Sign) (Fn n) ⁻¹' (Sn n) := by
              ext x
              simp only [Set.mem_preimage, Set.mem_iUnion, S, Set.mem_ofPred_eq, Finset.restrict_def]
            have hsub_sd : symmDiff (⋃ n, f n) (Finset.restrict F ⁻¹' S) ⊆
                ((⋃ n, f n) \ U N) ∪ (⋃ n : Fin N, symmDiff (f n.1) (Finset.restrict (Fn n) ⁻¹' (Sn n))) := by
              intro x hx
              rw [hpre] at hx
              rcases hx with ⟨h1, h2⟩ | ⟨h1, h2⟩
              · by_cases hxU : x ∈ U N
                · right
                  rcases Set.mem_iUnion.mp hxU with ⟨n, hn⟩
                  rcases Set.mem_iUnion.mp hn with ⟨hnN, hfn⟩
                  refine Set.mem_iUnion.mpr ⟨⟨n, hnN⟩, Or.inl ⟨hfn, fun hmem => h2 (Set.mem_iUnion.mpr ⟨⟨n, hnN⟩, hmem⟩)⟩⟩
                · left; exact ⟨h1, hxU⟩
              · right
                rcases Set.mem_iUnion.mp h1 with ⟨n, hn⟩
                refine Set.mem_iUnion.mpr ⟨n, Or.inr ⟨hn, fun hfn => h2 (Set.mem_iUnion.mpr ⟨n.1, hfn⟩)⟩⟩
            have hsum_lt : μ (⋃ n : Fin N, symmDiff (f n.1) (Finset.restrict (Fn n) ⁻¹' (Sn n))) < ε / 2 := by
              calc μ (⋃ n : Fin N, symmDiff (f n.1) (Finset.restrict (Fn n) ⁻¹' (Sn n)))
                  ≤ ∑ n : Fin N, μ (symmDiff (f n.1) (Finset.restrict (Fn n) ⁻¹' (Sn n))) :=
                    measure_iUnion_fintype_le _ _
                _ < ∑ _n : Fin N, (ε / 2) / (N : ℝ≥0∞) :=
                    ennreal_sum_lt_sum_of_nonempty ⟨⟨0, Nat.pos_of_ne_zero hN0⟩, Finset.mem_univ _⟩ fun n _ => hFnSn n
                _ = (N : ℝ≥0∞) * ((ε / 2) / (N : ℝ≥0∞)) := by simp
                _ = ε / 2 := ENNReal.mul_div_cancel (by positivity) (by simp)
            calc μ (symmDiff (⋃ n, f n) (Finset.restrict F ⁻¹' S))
                ≤ μ (((⋃ n, f n) \ U N) ∪ (⋃ n : Fin N, symmDiff (f n.1) (Finset.restrict (Fn n) ⁻¹' (Sn n)))) :=
                  measure_mono hsub_sd
              _ ≤ μ ((⋃ n, f n) \ U N) + μ (⋃ n : Fin N, symmDiff (f n.1) (Finset.restrict (Fn n) ⁻¹' (Sn n))) :=
                  measure_union_le _ _
              _ < ε / 2 + ε / 2 := ENNReal.add_lt_add hNtail hsum_lt
              _ = ε := ENNReal.add_halves ε⟩ }
  have hle : MeasurableSpace.pi ≤ m𝒜 := by
    rw [MeasurableSpace.pi_eq_generateFrom_projections]
    refine MeasurableSpace.generateFrom_le ?_
    rintro E ⟨i, s, _, rfl⟩
    refine ⟨(measurable_pi_apply i) MeasurableSet.of_discrete, fun ε hε _ => ?_⟩
    refine ⟨{i}, {v : ({i} : Finset I) → Sign | v ⟨i, Finset.mem_singleton_self i⟩ ∈ s}, ?_⟩
    have heq : (Function.eval i) ⁻¹' s =
        Finset.restrict (π := fun _ : I => Sign) ({i} : Finset I) ⁻¹'
          {v : ({i} : Finset I) → Sign | v ⟨i, Finset.mem_singleton_self i⟩ ∈ s} := by
      ext x; simp [Finset.restrict_def]
    change μ (symmDiff ((Function.eval i) ⁻¹' s) _) < ε
    rw [heq, symmDiff_self]
    simpa using hε
  have hE_𝒜 : E ∈ 𝒜 := hle E hE
  let δ : ℝ≥0∞ := min η 1
  have hδpos : 0 < δ := lt_min hη one_pos
  have hδtop : δ ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (min_le_right _ _)
  rcases hE_𝒜.2 δ hδpos hδtop with ⟨F, S, hFS⟩
  exact ⟨F, S, lt_of_lt_of_le hFS (min_le_left _ _)⟩

/-- **Bounded cylinder `L^1`-approximation**: for any bounded measurable `f : (I → Sign) → ℂ`
(`‖f x‖ ≤ C`) and any `δ > 0`, there is a cylinder function `g` with `‖g x‖ ≤ C` everywhere
and `∫ x, ‖f x - g x‖ ∂μ < δ`. -/
theorem exists_bounded_cylinder_L1_approx {I : Type*} [Countable I] {μ : Measure (I → Sign)}
    [IsProbabilityMeasure μ] {f : (I → Sign) → ℂ} (hf : Measurable f)
    {C : ℝ} (hC : 0 ≤ C) (hbdd : ∀ x, ‖f x‖ ≤ C) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (F : Finset I) (g : (I → Sign) → ℂ),
      IsCylinderFn F g ∧ (∀ x, ‖g x‖ ≤ C) ∧ ∫ x, ‖f x - g x‖ ∂μ < δ := by
  by_cases hC0 : C = 0
  · subst hC0
    refine ⟨∅, fun _ => 0, fun _ _ _ => rfl, fun _ => by simp, ?_⟩
    have hf0 : ∀ x, f x = 0 := fun x => norm_le_zero_iff.mp (hbdd x)
    simp [hf0, hδ]
  have hCpos : 0 < C := lt_of_le_of_ne hC (Ne.symm hC0)
  -- Step 1: partition `[-C, C] × [-C, C]` into `M × M` grid cells of side `2C / M` so diameter `< δ / 2`.
  obtain ⟨M, hM⟩ := exists_nat_gt (8 * C / δ)
  have hMpos : 0 < M := by
    have : (0 : ℝ) < 8 * C / δ := by positivity
    exact Nat.cast_pos.mp (lt_trans this hM)
  let step : ℝ := (2 * C) / (M : ℝ)
  have hstep_pos : 0 < step := by positivity
  -- Grid index `(a, b) ∈ Fin M × Fin M` with representative center clamped to norm `≤ C`!
  let cell (p : Fin M × Fin M) : Set ℂ :=
    {z | -C + (p.1 : ℝ) * step ≤ z.re ∧
         (if p.1.1 + 1 = M then z.re ≤ C else z.re < -C + ((p.1 : ℝ) + 1) * step) ∧
         -C + (p.2 : ℝ) * step ≤ z.im ∧
         (if p.2.1 + 1 = M then z.im ≤ C else z.im < -C + ((p.2 : ℝ) + 1) * step)}
  let centerRaw (p : Fin M × Fin M) : ℂ :=
    ⟨-C + ((p.1 : ℝ) + 1 / 2) * step, -C + ((p.2 : ℝ) + 1 / 2) * step⟩
  -- Clamp `centerRaw p` onto the closed disk `{z | ‖z‖ ≤ C}` (this only reduces distance to any `z` with `‖z‖ ≤ C`!).
  let center (p : Fin M × Fin M) : ℂ :=
    if ‖centerRaw p‖ ≤ C then centerRaw p else (C / ‖centerRaw p‖ : ℂ) * centerRaw p
  have hcenter_norm : ∀ p, ‖center p‖ ≤ C := by
    intro p
    dsimp [center]
    split_ifs with h
    · exact h
    · have hpos : 0 < ‖centerRaw p‖ := lt_trans hCpos (lt_of_not_ge h)
      rw [norm_mul, Complex.norm_div, Complex.norm_real, Complex.norm_real,
        Real.norm_of_nonneg hC, Real.norm_of_nonneg hpos.le, div_mul_cancel₀ _ hpos.ne']
  have hcenter_dist : ∀ p z, ‖z‖ ≤ C → z ∈ cell p → ‖z - center p‖ < δ / 2 := by
    intro p z hz hzc
    -- First show `‖z - centerRaw p‖ ≤ step` (since `|re| ≤ step/2` and `|im| ≤ step/2`).
    have hre_dist : |z.re - (centerRaw p).re| ≤ step / 2 := by
      rcases hzc with ⟨h1, h2, _, _⟩
      dsimp [centerRaw]
      have hhi : z.re ≤ -C + ((p.1 : ℝ) + 1) * step := by
        split_ifs at h2 with hm
        · have hM1 : ((p.1 : ℝ) + 1) * step = 2 * C := by
            have : (p.1 : ℝ) + 1 = (M : ℝ) := by exact_mod_cast hm
            rw [this]; dsimp [step]; field_simp
          linarith
        · exact h2.le
      rw [abs_le]; constructor <;> linarith
    have him_dist : |z.im - (centerRaw p).im| ≤ step / 2 := by
      rcases hzc with ⟨_, _, h3, h4⟩
      dsimp [centerRaw]
      have hhi : z.im ≤ -C + ((p.2 : ℝ) + 1) * step := by
        split_ifs at h4 with hm
        · have hM1 : ((p.2 : ℝ) + 1) * step = 2 * C := by
            have : (p.2 : ℝ) + 1 = (M : ℝ) := by exact_mod_cast hm
            rw [this]; dsimp [step]; field_simp
          linarith
        · exact h4.le
      rw [abs_le]; constructor <;> linarith
    have hraw : ‖z - centerRaw p‖ ≤ step := by
      have h1 : ‖z - centerRaw p‖ ≤ |(z - centerRaw p).re| + |(z - centerRaw p).im| :=
        Complex.norm_le_abs_re_add_abs_im _
      simp only [Complex.sub_re, Complex.sub_im] at h1
      linarith
    have hclamped : ‖z - center p‖ ≤ 2 * step := by
      dsimp [center]
      split_ifs with h
      · linarith
      · have hpos : 0 < ‖centerRaw p‖ := lt_trans hCpos (lt_of_not_ge h)
        have hdiff : ‖centerRaw p - (C / ‖centerRaw p‖ : ℂ) * centerRaw p‖ = ‖centerRaw p‖ - C := by
          have : centerRaw p - (C / ‖centerRaw p‖ : ℂ) * centerRaw p =
              ((1 - C / ‖centerRaw p‖ : ℝ) : ℂ) * centerRaw p := by push_cast; ring
          rw [this, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by
            have : C / ‖centerRaw p‖ ≤ 1 := (div_le_one hpos).mpr (le_of_not_ge h)
            linarith)]
          field_simp
        have hsub_le : ‖centerRaw p‖ - C ≤ ‖z - centerRaw p‖ := by
          have := norm_sub_norm_le (centerRaw p) z
          rw [norm_sub_rev] at this
          linarith
        calc ‖z - (C / ‖centerRaw p‖ : ℂ) * centerRaw p‖
            = ‖(z - centerRaw p) + (centerRaw p - (C / ‖centerRaw p‖ : ℂ) * centerRaw p)‖ := by ring_nf
          _ ≤ ‖z - centerRaw p‖ + ‖centerRaw p - (C / ‖centerRaw p‖ : ℂ) * centerRaw p‖ := norm_add_le _ _
          _ ≤ 2 * ‖z - centerRaw p‖ := by rw [hdiff]; linarith
          _ ≤ 2 * step := by linarith
    have h2step : 2 * step < δ / 2 := by
      dsimp [step]
      have hM' : 8 * C < (M : ℝ) * δ := (div_lt_iff₀ hδ).mp hM
      rw [mul_div_assoc', div_lt_div_iff₀ (by positivity) (by norm_num)]
      linarith
    exact lt_of_le_of_lt hclamped h2step
  -- Every `z` with `‖z‖ ≤ C` belongs to a unique `cell p`!
  have hcover : ∀ z : ℂ, ‖z‖ ≤ C → ∃ p : Fin M × Fin M, z ∈ cell p := by
    intro z hz
    have hre : -C ≤ z.re ∧ z.re ≤ C := abs_le.mp (le_trans (Complex.abs_re_le_norm z) hz)
    have him : -C ≤ z.im ∧ z.im ≤ C := abs_le.mp (le_trans (Complex.abs_im_le_norm z) hz)
    have hidx : ∀ t : ℝ, -C ≤ t → t ≤ C → ∃ i : Fin M,
        -C + (i : ℝ) * step ≤ t ∧
        (if i.1 + 1 = M then t ≤ C else t < -C + ((i : ℝ) + 1) * step) := by
      intro t ht1 ht2
      by_cases htop : t = C
      · refine ⟨⟨M - 1, Nat.sub_lt hMpos (by norm_num)⟩, ?_, ?_⟩
        · rw [htop]
          have hM1 : 1 ≤ M := hMpos
          have hcast : ((M - 1 : ℕ) : ℝ) = (M : ℝ) - 1 := by
            rw [Nat.cast_sub hM1, Nat.cast_one]
          rw [hcast]; dsimp [step]
          have : -C + ((M : ℝ) - 1) * (2 * C / (M : ℝ)) = C - 2 * C / (M : ℝ) := by field_simp; ring
          rw [this]; linarith [hstep_pos]
        · have : M - 1 + 1 = M := Nat.sub_add_cancel hMpos
          rw [if_pos this, htop]
      · have htlt : t < C := lt_of_le_of_ne ht2 htop
        let n : ℕ := Nat.floor ((t + C) / step)
        have hnn : 0 ≤ (t + C) / step := div_nonneg (by linarith) hstep_pos.le
        have hn_lt : n < M := by
          have h1 : (t + C) / step < (M : ℝ) := by
            dsimp [step]; rw [div_lt_iff₀ hstep_pos]
            have : (M : ℝ) * (2 * C / (M : ℝ)) = 2 * C := by field_simp
            linarith
          exact (Nat.floor_lt hnn).mpr h1
        refine ⟨⟨n, hn_lt⟩, ?_, ?_⟩
        · have hfl : (n : ℝ) ≤ (t + C) / step := Nat.floor_le hnn
          have := (le_div_iff₀ hstep_pos).mp hfl
          linarith
        · split_ifs with hm
          · exact ht2
          · have hfl : (t + C) / step < (n : ℝ) + 1 := Nat.lt_floor_add_one _
            have := (div_lt_iff₀ hstep_pos).mp hfl
            linarith
    rcases hidx z.re hre.1 hre.2 with ⟨i, hi1, hi2⟩
    rcases hidx z.im him.1 him.2 with ⟨j, hj1, hj2⟩
    exact ⟨(i, j), hi1, hi2, hj1, hj2⟩
  -- Measurability of `cell p`:
  have hcell_meas : ∀ p : Fin M × Fin M, MeasurableSet (cell p) := by
    intro p
    have hm1 : MeasurableSet {z : ℂ | -C + (p.1 : ℝ) * step ≤ z.re} :=
      measurableSet_le measurable_const Complex.measurable_re
    have hm2 : MeasurableSet {z : ℂ | if p.1.1 + 1 = M then z.re ≤ C else z.re < -C + ((p.1 : ℝ) + 1) * step} := by
      split_ifs
      · exact measurableSet_le Complex.measurable_re measurable_const
      · exact measurableSet_lt Complex.measurable_re measurable_const
    have hm3 : MeasurableSet {z : ℂ | -C + (p.2 : ℝ) * step ≤ z.im} :=
      measurableSet_le measurable_const Complex.measurable_im
    have hm4 : MeasurableSet {z : ℂ | if p.2.1 + 1 = M then z.im ≤ C else z.im < -C + ((p.2 : ℝ) + 1) * step} := by
      split_ifs
      · exact measurableSet_le Complex.measurable_im measurable_const
      · exact measurableSet_lt Complex.measurable_im measurable_const
    exact hm1.inter (hm2.inter (hm3.inter hm4))
  -- Enumerate the `K := M * M` grid cells via `e : Fin (M * M) ≃ Fin M × Fin M`.
  let K := M * M
  have hKpos : 0 < K := Nat.mul_pos hMpos hMpos
  let e : Fin K ≃ Fin M × Fin M := finProdFinEquiv.symm
  let E (j : Fin K) : Set (I → Sign) := f ⁻¹' cell (e j)
  -- Approximate each `E j` by a cylinder set `U j = Finset.restrict (Fj j) ⁻¹' Sj j` within `η`!
  let ηReal : ℝ := δ / (4 * (K : ℝ) * (2 * C))
  have hηpos : 0 < ηReal := by positivity
  have happrox : ∀ j : Fin K, ∃ (Fj : Finset I) (Sj : Set ((i : Fj) → Sign)),
      μ (symmDiff (E j) (Finset.restrict Fj ⁻¹' Sj)) < ENNReal.ofReal ηReal :=
    fun j => exists_cylinder_set_approx (hf (hcell_meas (e j))) (ENNReal.ofReal_pos.mpr hηpos)
  choose Fj Sj hFjSj using happrox
  let F : Finset I := Finset.univ.biUnion Fj
  let U (j : Fin K) : Set (I → Sign) := Finset.restrict (Fj j) ⁻¹' (Sj j)
  -- Disjointify `U j` into `V j := U j \ ⋃ l < j, U l`!
  let V (j : Fin K) : Set (I → Sign) := U j \ ⋃ l : Fin K, ⋃ (_ : l.1 < j.1), U l
  let g (x : I → Sign) : ℂ := ∑ j : Fin K, if x ∈ V j then center (e j) else 0
  have hgx_bound : ∀ x : I → Sign, ‖g x‖ ≤ C := by
    intro x
    by_cases hex : ∃ j : Fin K, x ∈ V j
    · rcases hex with ⟨j₀, hj₀⟩
      have huniq : ∀ j : Fin K, x ∈ V j → j = j₀ := by
        intro j hj
        by_contra hne
        rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
        · exact hj₀.2 (Set.mem_iUnion.mpr ⟨j, Set.mem_iUnion.mpr ⟨hlt, hj.1⟩⟩)
        · exact hj.2 (Set.mem_iUnion.mpr ⟨j₀, Set.mem_iUnion.mpr ⟨hgt, hj₀.1⟩⟩)
      have hg_eq : g x = center (e j₀) := by
        dsimp [g]
        rw [Finset.sum_eq_single j₀ (fun j _ hj => by rw [if_neg (fun h => hj (huniq j h))])
          (fun hno => absurd (Finset.mem_univ j₀) hno)]
        rw [if_pos hj₀]
      rw [hg_eq]
      exact hcenter_norm (e j₀)
    · push Not at hex
      have hg0 : g x = 0 := by
        dsimp [g]; refine Finset.sum_eq_zero fun j _ => by rw [if_neg (hex j)]
      rw [hg0, norm_zero]
      exact hC
  refine ⟨F, g, ?_, hgx_bound, ?_⟩
  · intro x y hxy
    have hUeq : ∀ j : Fin K, x ∈ U j ↔ y ∈ U j := by
      intro j
      have hres : Finset.restrict (Fj j) x = Finset.restrict (Fj j) y := by
        funext ⟨i, hi⟩
        exact hxy i (Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _, hi⟩)
      simp [U, hres]
    have hVeq : ∀ j : Fin K, x ∈ V j ↔ y ∈ V j := by
      intro j; simp [V, hUeq]
    dsimp [g]
    refine Finset.sum_congr rfl fun j _ => by simp [hVeq j]
  · let Bad : Set (I → Sign) := ⋃ j : Fin K, symmDiff (E j) (U j)
    have hU_meas : ∀ j : Fin K, MeasurableSet (U j) := fun j =>
      (Finset.measurable_restrict (Fj j)) MeasurableSet.of_discrete
    have hBad_meas : MeasurableSet Bad :=
      MeasurableSet.iUnion fun j => (hf (hcell_meas (e j))).symmDiff (hU_meas j)
    have hBad_lt : μ Bad < ENNReal.ofReal (δ / (4 * (2 * C))) := by
      calc μ Bad ≤ ∑ j : Fin K, μ (symmDiff (E j) (U j)) := measure_iUnion_fintype_le _ _
        _ < ∑ _j : Fin K, ENNReal.ofReal ηReal :=
            ennreal_sum_lt_sum_of_nonempty ⟨⟨0, hKpos⟩, Finset.mem_univ _⟩ fun j _ => hFjSj j
        _ = (K : ℝ≥0∞) * ENNReal.ofReal ηReal := by simp
        _ = ENNReal.ofReal ((K : ℝ) * ηReal) := by
            rw [← ENNReal.ofReal_natCast K, ← ENNReal.ofReal_mul (Nat.cast_nonneg K)]
        _ = ENNReal.ofReal (δ / (4 * (2 * C))) := by
            congr 1; dsimp [ηReal]; field_simp
    have hpt_bound : ∀ x : I → Sign,
        ‖f x - g x‖ ≤ (δ / 2) + (Bad.indicator (fun _ => 2 * C) x) := by
      intro x
      by_cases hxBad : x ∈ Bad
      · rw [Set.indicator_of_mem hxBad]
        have h1 : ‖f x - g x‖ ≤ ‖f x‖ + ‖g x‖ := norm_sub_le _ _
        linarith [hbdd x, hgx_bound x]
      · rw [Set.indicator_of_notMem hxBad, add_zero]
        have hiff : ∀ j : Fin K, x ∈ E j ↔ x ∈ U j := by
          intro j
          have hnot : x ∉ symmDiff (E j) (U j) := fun h => hxBad (Set.mem_iUnion.mpr ⟨j, h⟩)
          simp only [Set.mem_symmDiff, not_or, not_and, not_not] at hnot
          exact ⟨hnot.1, hnot.2⟩
        rcases hcover (f x) (hbdd x) with ⟨p0, hp0⟩
        have hexU : ∃ n : ℕ, ∃ h : n < K, x ∈ U ⟨n, h⟩ :=
          ⟨(e.symm p0).1, (e.symm p0).2, (hiff (e.symm p0)).mp (by simpa [E] using hp0)⟩
        let n0 : ℕ := Nat.find hexU
        rcases Nat.find_spec hexU with ⟨hn0, hxU0⟩
        let j0 : Fin K := ⟨n0, hn0⟩
        have hxV0 : x ∈ V j0 := by
          refine ⟨hxU0, ?_⟩
          intro hmem
          rcases Set.mem_iUnion.mp hmem with ⟨l, hl⟩
          rcases Set.mem_iUnion.mp hl with ⟨hl_lt, hxl⟩
          exact Nat.find_min hexU hl_lt ⟨l.2, hxl⟩
        have huniq : ∀ j : Fin K, x ∈ V j → j = j0 := by
          intro j hj; by_contra hne
          rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
          · exact hxV0.2 (Set.mem_iUnion.mpr ⟨j, Set.mem_iUnion.mpr ⟨hlt, hj.1⟩⟩)
          · exact hj.2 (Set.mem_iUnion.mpr ⟨j0, Set.mem_iUnion.mpr ⟨hgt, hxV0.1⟩⟩)
        have hg_eq : g x = center (e j0) := by
          dsimp [g]
          rw [Finset.sum_eq_single j0 (fun j _ hj => by rw [if_neg (fun h => hj (huniq j h))])
            (fun hno => absurd (Finset.mem_univ j0) hno)]
          rw [if_pos hxV0]
        rw [hg_eq]
        exact (hcenter_dist (e j0) (f x) (hbdd x) ((hiff j0).mpr hxU0)).le
    have hmeas_g : Measurable g := measurable_of_isCylinderFn (F := F) fun x y hxy => by
      have hUeq : ∀ j : Fin K, x ∈ U j ↔ y ∈ U j := fun j => by
        have hres : Finset.restrict (Fj j) x = Finset.restrict (Fj j) y := by
          funext ⟨i, hi⟩; exact hxy i (Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _, hi⟩)
        simp [U, hres]
      have hVeq : ∀ j : Fin K, x ∈ V j ↔ y ∈ V j := fun j => by simp [V, hUeq]
      dsimp [g]; exact Finset.sum_congr rfl fun j _ => by simp [hVeq j]
    have hint_lhs : Integrable (fun x => ‖f x - g x‖) μ :=
      Integrable.of_bound (hf.sub hmeas_g).norm.aestronglyMeasurable (2 * C) (ae_of_all _ fun x => by
        rw [Real.norm_of_nonneg (norm_nonneg _)]
        linarith [norm_sub_le (f x) (g x), hbdd x, hgx_bound x])
    have hint_rhs : Integrable (fun x => (δ / 2) + Bad.indicator (fun _ => 2 * C) x) μ :=
      (integrable_const _).add ((integrable_const _).indicator hBad_meas)
    have hBad_real : μ.real Bad < δ / (4 * (2 * C)) := by
      rw [measureReal_def]
      exact ENNReal.toReal_lt_of_lt_ofReal hBad_lt
    calc ∫ x, ‖f x - g x‖ ∂μ
        ≤ ∫ x, ((δ / 2) + Bad.indicator (fun _ => 2 * C) x) ∂μ :=
          integral_mono hint_lhs hint_rhs hpt_bound
      _ = (∫ _x, (δ / 2) ∂μ) + (∫ x, Bad.indicator (fun _ => 2 * C) x ∂μ) :=
          integral_add (integrable_const _) ((integrable_const _).indicator hBad_meas)
      _ = δ / 2 + μ.real Bad * (2 * C) := by
          rw [integral_const, show μ.real Set.univ = 1 by simp [measureReal_def], one_smul,
            integral_indicator_const _ hBad_meas, smul_eq_mul]
      _ < δ / 2 + (δ / (4 * (2 * C))) * (2 * C) := by
          have h2C : 0 < 2 * C := by positivity
          linarith [mul_lt_mul_of_pos_right hBad_real h2C]
      _ = δ / 2 + δ / 4 := by
          congr 1; field_simp
      _ < δ := by linarith

/-! ### Part 5: Proposition 3 (All-Order Mixing) and Corollary 4 (Weighted `L^2` Convergence) -/

/-- Telescoping bound for products of `r` complex numbers bounded by `C`. -/
lemma norm_prod_sub_prod_le {r : ℕ} (u v : Fin r → ℂ) {C : ℝ} (hC : 0 ≤ C)
    (hu : ∀ l, ‖u l‖ ≤ C) (hv : ∀ l, ‖v l‖ ≤ C) :
    ‖(∏ l : Fin r, u l) - (∏ l : Fin r, v l)‖ ≤
      (C ^ (r - 1)) * ∑ l : Fin r, ‖u l - v l‖ := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Fin.prod_univ_succ, Fin.prod_univ_succ, Fin.sum_univ_succ]
    have hsplit : u 0 * (∏ i : Fin r, u i.succ) - v 0 * (∏ i : Fin r, v i.succ) =
        (u 0 - v 0) * (∏ i : Fin r, u i.succ) + v 0 * ((∏ i : Fin r, u i.succ) - (∏ i : Fin r, v i.succ)) := by
      ring
    rw [hsplit]
    have hprod_u : ‖∏ i : Fin r, u i.succ‖ ≤ C ^ r := by
      rw [norm_prod]
      calc ∏ i : Fin r, ‖u i.succ‖ ≤ ∏ _i : Fin r, C :=
            real_prod_le_prod _ _ _ (fun _ _ => norm_nonneg _) (fun i _ => hu i.succ)
        _ = C ^ r := by simp
    have hih := ih (fun i => u i.succ) (fun i => v i.succ) (fun i => hu i.succ) (fun i => hv i.succ)
    have hterm1 : ‖(u 0 - v 0) * (∏ i : Fin r, u i.succ)‖ ≤ C ^ r * ‖u 0 - v 0‖ := by
      rw [norm_mul, mul_comm]
      exact mul_le_mul_of_nonneg_right hprod_u (norm_nonneg _)
    have hterm2 : ‖v 0 * ((∏ i : Fin r, u i.succ) - (∏ i : Fin r, v i.succ))‖ ≤
        C ^ r * ∑ i : Fin r, ‖u i.succ - v i.succ‖ := by
      rw [norm_mul]
      cases r with
      | zero => simp
      | succ r' =>
        simp only [Nat.add_sub_cancel] at hih ⊢
        calc ‖v 0‖ * ‖(∏ i : Fin (r' + 1), u i.succ) - ∏ i : Fin (r' + 1), v i.succ‖
            ≤ C * (C ^ r' * ∑ i : Fin (r' + 1), ‖u i.succ - v i.succ‖) :=
              mul_le_mul (hv 0) hih (norm_nonneg _) hC
          _ = C ^ (r' + 1) * ∑ i : Fin (r' + 1), ‖u i.succ - v i.succ‖ := by rw [pow_succ', mul_assoc]
    calc ‖(u 0 - v 0) * (∏ i : Fin r, u i.succ) + v 0 * ((∏ i : Fin r, u i.succ) - ∏ i : Fin r, v i.succ)‖
        ≤ ‖(u 0 - v 0) * (∏ i : Fin r, u i.succ)‖ + ‖v 0 * ((∏ i : Fin r, u i.succ) - ∏ i : Fin r, v i.succ)‖ :=
          norm_add_le _ _
      _ ≤ C ^ r * ‖u 0 - v 0‖ + C ^ r * ∑ i : Fin r, ‖u i.succ - v i.succ‖ := add_le_add hterm1 hterm2
      _ = C ^ r * (‖u 0 - v 0‖ + ∑ i : Fin r, ‖u i.succ - v i.succ‖) := by ring

/-- **Proposition 3**: For every `k ≥ 2`, the action `shiftAct` of `F_k` on `(SignSpace k, mu hk)`
is mixing of every order. -/
theorem prop3_mixing_all_orders {k : ℕ} (hk : 2 ≤ k) :
    IsMixingAllOrders (shiftAct (k := k)) (mu hk) := by
  intro r f hmeas hbdd ε hε
  by_cases hr : r = 0
  · subst hr
    refine ⟨∅, fun a _ => ?_⟩
    simp [hε]
  have hrpos : 0 < r := Nat.pos_of_ne_zero hr
  -- Find a common bound `C ≥ 1` for all `f l`.
  choose Cl hCl using hbdd
  let C : ℝ := max 1 (Finset.univ.sup' ⟨⟨0, hrpos⟩, Finset.mem_univ _⟩ Cl)
  have hC1 : 1 ≤ C := le_max_left _ _
  have hCpos : 0 < C := lt_of_lt_of_le zero_lt_one hC1
  have hfC : ∀ l x, ‖f l x‖ ≤ C := fun l x =>
    le_trans (hCl l x) (le_trans (Finset.le_sup' Cl (Finset.mem_univ l)) (le_max_right _ _))
  -- Step 1: approximate each `f l` in `L^1(mu hk)` by a cylinder function `g l` with `‖g l x‖ ≤ C`
  -- and `∫ ‖f l - g l‖ < δ` where `2 * C^(r-1) * r * δ < ε / 3`!
  let δ : ℝ := ε / (6 * (r : ℝ) * C ^ (r - 1))
  have hδpos : 0 < δ := by positivity
  have hcyl_approx : ∀ l : Fin r, ∃ (Fl : Finset (Coord k)) (gl : SignSpace k → ℂ),
      IsCylinderFn Fl gl ∧ (∀ x, ‖gl x‖ ≤ C) ∧ ∫ x, ‖f l x - gl x‖ ∂(mu hk) < δ :=
    fun l => exists_bounded_cylinder_L1_approx (hmeas l) hCpos.le (hfC l) hδpos
  choose Fl gl hgl_cyl hgl_bdd hgl_L1 using hcyl_approx
  -- Step 2: prove mixing for the cylinder tuple `gl` within `ε / 3` using finite Fourier expansion + `mixing_signChar`!
  have hexp : ∀ l : Fin r, ∃ c : Finset (Coord k) → ℂ, ∀ x,
      gl l x = ∑ A ∈ (Fl l).powerset, c A * (signChar A x : ℂ) :=
    fun l => cylinderFn_fourier_expansion (hgl_cyl l)
  choose coeff hcoeff using hexp
  -- Index set of all tuples `τ : (l : Fin r) → {A // A ∈ (Fl l).powerset}` (finite!).
  let Idx := (l : Fin r) → {A : Finset (Coord k) // A ∈ (Fl l).powerset}
  let coeffNormSum : ℝ := ∑ τ : Idx, ‖∏ l : Fin r, coeff l (τ l).1‖
  let η : ℝ := (ε / 3) / (coeffNormSum + 1)
  have hηpos : 0 < η := by
    have : 0 ≤ coeffNormSum := Finset.sum_nonneg fun _ _ => norm_nonneg _
    positivity
  have hmix_tau : ∀ τ : Idx, ∃ K : Finset (FreeGen k), ∀ a : Fin r → FreeGen k,
      (∀ l₁ l₂ : Fin r, l₁ ≠ l₂ → (a l₁)⁻¹ * a l₂ ∉ K) →
      |(∫ x, (∏ l : Fin r, signChar (τ l).1 (shiftAct (a l)⁻¹ x)) ∂(mu hk)) -
        ∏ l : Fin r, ∫ x, signChar (τ l).1 x ∂(mu hk)| < η :=
    fun τ => mixing_signChar hk r (fun l => (τ l).1) hηpos
  choose Ktau hKtau using hmix_tau
  let K : Finset (FreeGen k) := Finset.univ.biUnion Ktau
  refine ⟨K, fun a hsep => ?_⟩
  -- Compare `gl` product integral and product of integrals of `gl`:
  have hgl_meas : ∀ l : Fin r, Measurable (gl l) := fun l => measurable_of_isCylinderFn (hgl_cyl l)
  have hgl_mix : ‖(∫ x, (∏ l : Fin r, gl l (shiftAct (a l)⁻¹ x)) ∂(mu hk)) -
      ∏ l : Fin r, ∫ x, gl l x ∂(mu hk)‖ < ε / 3 := by
    -- Expand both terms as sums over `τ : Idx`!
    have hlhs_exp : ∀ x : SignSpace k,
        (∏ l : Fin r, gl l (shiftAct (a l)⁻¹ x)) =
          ∑ τ : Idx, (∏ l : Fin r, coeff l (τ l).1) *
            ((∏ l : Fin r, signChar (τ l).1 (shiftAct (a l)⁻¹ x) : ℝ) : ℂ) := by
      intro x
      simp_rw [hcoeff]
      have hcoe : ∀ l : Fin r,
          (∑ A ∈ (Fl l).powerset, coeff l A * (signChar A (shiftAct (a l)⁻¹ x) : ℂ)) =
          ∑ A : {A : Finset (Coord k) // A ∈ (Fl l).powerset},
            coeff l A.1 * (signChar A.1 (shiftAct (a l)⁻¹ x) : ℂ) :=
        fun l => (Finset.sum_coe_sort (Fl l).powerset _).symm
      simp_rw [hcoe]
      rw [Fintype.prod_sum]
      refine Finset.sum_congr rfl fun τ _ => ?_
      rw [Finset.prod_mul_distrib, Complex.ofReal_prod]
    have hrhs_exp : (∏ l : Fin r, ∫ x, gl l x ∂(mu hk)) =
        ∑ τ : Idx, (∏ l : Fin r, coeff l (τ l).1) *
          ((∏ l : Fin r, ∫ x, signChar (τ l).1 x ∂(mu hk) : ℝ) : ℂ) := by
      have hint_l : ∀ l : Fin r, ∫ x, gl l x ∂(mu hk) =
          ∑ A ∈ (Fl l).powerset, coeff l A * ((∫ x, signChar A x ∂(mu hk) : ℝ) : ℂ) := by
        intro l
        simp_rw [hcoeff l]
        rw [integral_finset_sum_complex]
        · refine Finset.sum_congr rfl fun A _ => ?_
          rw [integral_const_mul]
          congr 1
          have hintA : Integrable (signChar A) (mu hk) :=
            Integrable.of_bound
              (Finset.measurable_prod A fun c _ => (measurable_of_countable signVal).comp (measurable_pi_apply c)).aestronglyMeasurable
              1 (ae_of_all _ fun x => by
                rw [Real.norm_eq_abs]; unfold signChar; rw [Finset.abs_prod]; simp [abs_signVal])
          exact Complex.ofRealCLM.integral_comp_comm hintA
        · intro A _
          refine Integrable.of_bound ?_ ‖coeff l A‖ (ae_of_all _ fun x => ?_)
          · exact (measurable_const.mul (Complex.measurable_ofReal.comp
              (Finset.measurable_prod A fun c _ =>
                (measurable_of_countable signVal).comp (measurable_pi_apply c)))).aestronglyMeasurable
          · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
            have : |signChar A x| = 1 := by unfold signChar; rw [Finset.abs_prod]; simp [abs_signVal]
            rw [this, mul_one]
      simp_rw [hint_l]
      have hcoe : ∀ l : Fin r,
          (∑ A ∈ (Fl l).powerset, coeff l A * ((∫ x, signChar A x ∂(mu hk) : ℝ) : ℂ)) =
          ∑ A : {A : Finset (Coord k) // A ∈ (Fl l).powerset},
            coeff l A.1 * ((∫ x, signChar A.1 x ∂(mu hk) : ℝ) : ℂ) :=
        fun l => (Finset.sum_coe_sort (Fl l).powerset _).symm
      simp_rw [hcoe]
      rw [Fintype.prod_sum]
      refine Finset.sum_congr rfl fun τ _ => ?_
      rw [Finset.prod_mul_distrib, Complex.ofReal_prod]
    simp_rw [hlhs_exp]
    rw [integral_finset_sum_complex, hrhs_exp, ← Finset.sum_sub_distrib]
    · calc ‖∑ τ : Idx, ((∫ x, (∏ l : Fin r, coeff l (τ l).1) *
              ((∏ l : Fin r, signChar (τ l).1 (shiftAct (a l)⁻¹ x) : ℝ) : ℂ) ∂(mu hk)) -
              (∏ l : Fin r, coeff l (τ l).1) * ((∏ l : Fin r, ∫ x, signChar (τ l).1 x ∂(mu hk) : ℝ) : ℂ))‖
          ≤ ∑ τ : Idx, ‖(∫ x, (∏ l : Fin r, coeff l (τ l).1) *
              ((∏ l : Fin r, signChar (τ l).1 (shiftAct (a l)⁻¹ x) : ℝ) : ℂ) ∂(mu hk)) -
              (∏ l : Fin r, coeff l (τ l).1) * ((∏ l : Fin r, ∫ x, signChar (τ l).1 x ∂(mu hk) : ℝ) : ℂ)‖ :=
            norm_sum_le _ _
        _ ≤ ∑ τ : Idx, ‖∏ l : Fin r, coeff l (τ l).1‖ * η := by
            refine Finset.sum_le_sum fun τ _ => ?_
            have hintT : Integrable (fun x => ∏ l : Fin r, signChar (τ l).1 (shiftAct (a l)⁻¹ x)) (mu hk) :=
              Integrable.of_bound
                (Finset.measurable_prod Finset.univ fun l _ =>
                  (Finset.measurable_prod (τ l).1 fun c _ =>
                    (measurable_of_countable signVal).comp (measurable_pi_apply c)).comp
                    (measurable_shiftAct (a l)⁻¹)).aestronglyMeasurable
                1 (ae_of_all _ fun x => by
                  rw [Real.norm_eq_abs, Finset.abs_prod]
                  have : ∏ l : Fin r, |signChar (τ l).1 (shiftAct (a l)⁻¹ x)| = 1 := by
                    refine Finset.prod_eq_one fun l _ => ?_
                    unfold signChar; rw [Finset.abs_prod]; simp [abs_signVal]
                  rw [this])
            rw [integral_const_mul,
              show (∫ x, ((∏ l : Fin r, signChar (τ l).1 (shiftAct (a l)⁻¹ x) : ℝ) : ℂ) ∂(mu hk)) =
                ((∫ x, (∏ l : Fin r, signChar (τ l).1 (shiftAct (a l)⁻¹ x)) ∂(mu hk) : ℝ) : ℂ) from
                Complex.ofRealCLM.integral_comp_comm hintT,
              ← mul_sub, norm_mul, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
            have hsep_tau : ∀ l₁ l₂ : Fin r, l₁ ≠ l₂ → (a l₁)⁻¹ * a l₂ ∉ Ktau τ :=
              fun l₁ l₂ hne hmem => hsep l₁ l₂ hne (Finset.mem_biUnion.mpr ⟨τ, Finset.mem_univ _, hmem⟩)
            exact mul_le_mul_of_nonneg_left (hKtau τ a hsep_tau).le (norm_nonneg _)
        _ = coeffNormSum * η := (Finset.sum_mul _ _ _).symm
        _ < ε / 3 := by
            dsimp [η]
            have hcs : 0 ≤ coeffNormSum := Finset.sum_nonneg fun _ _ => norm_nonneg _
            rw [mul_div_assoc', div_lt_iff₀ (by linarith)]
            nlinarith
    · intro τ _
      refine Integrable.of_bound ?_ ‖∏ l : Fin r, coeff l (τ l).1‖ (ae_of_all _ fun x => ?_)
      · exact (measurable_const.mul (Complex.measurable_ofReal.comp
          (Finset.measurable_prod Finset.univ fun l _ =>
            (Finset.measurable_prod (τ l).1 fun c _ =>
              (measurable_of_countable signVal).comp (measurable_pi_apply c)).comp
              (measurable_shiftAct (a l)⁻¹)))).aestronglyMeasurable
      · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, Finset.abs_prod]
        have : ∏ l : Fin r, |signChar (τ l).1 (shiftAct (a l)⁻¹ x)| = 1 := by
          refine Finset.prod_eq_one fun l _ => ?_
          unfold signChar; rw [Finset.abs_prod]; simp [abs_signVal]
        rw [this, mul_one]
  -- Step 3: Telescope `f` vs `g` on both the joint integral and the product of integrals!
  have hint_fprod : Integrable (fun x => ∏ l : Fin r, f l (shiftAct (a l)⁻¹ x)) (mu hk) :=
    Integrable.of_bound (Finset.measurable_prod Finset.univ fun l _ =>
      (hmeas l).comp (measurable_shiftAct (a l)⁻¹)).aestronglyMeasurable (C ^ r) (ae_of_all _ fun x => by
        rw [norm_prod]
        calc _ ≤ ∏ _l : Fin r, C := real_prod_le_prod _ _ _ (fun _ _ => norm_nonneg _) (fun l _ => hfC l _)
          _ = C ^ r := by simp)
  have hint_gprod : Integrable (fun x => ∏ l : Fin r, gl l (shiftAct (a l)⁻¹ x)) (mu hk) :=
    Integrable.of_bound (Finset.measurable_prod Finset.univ fun l _ =>
      (hgl_meas l).comp (measurable_shiftAct (a l)⁻¹)).aestronglyMeasurable (C ^ r) (ae_of_all _ fun x => by
        rw [norm_prod]
        calc _ ≤ ∏ _l : Fin r, C := real_prod_le_prod _ _ _ (fun _ _ => norm_nonneg _) (fun l _ => hgl_bdd l _)
          _ = C ^ r := by simp)
  have hdiff1 : ‖(∫ x, (∏ l : Fin r, f l (shiftAct (a l)⁻¹ x)) ∂(mu hk)) -
      (∫ x, (∏ l : Fin r, gl l (shiftAct (a l)⁻¹ x)) ∂(mu hk))‖ < ε / 3 := by
    rw [← integral_sub hint_fprod hint_gprod]
    have hle1 : ‖∫ x, ((∏ l : Fin r, f l (shiftAct (a l)⁻¹ x)) - ∏ l : Fin r, gl l (shiftAct (a l)⁻¹ x)) ∂(mu hk)‖ ≤
        ∫ x, ‖(∏ l : Fin r, f l (shiftAct (a l)⁻¹ x)) - ∏ l : Fin r, gl l (shiftAct (a l)⁻¹ x)‖ ∂(mu hk) :=
      norm_integral_le_integral_norm _
    have hpt : ∀ x, ‖(∏ l : Fin r, f l (shiftAct (a l)⁻¹ x)) - ∏ l : Fin r, gl l (shiftAct (a l)⁻¹ x)‖ ≤
        C ^ (r - 1) * ∑ l : Fin r, ‖f l (shiftAct (a l)⁻¹ x) - gl l (shiftAct (a l)⁻¹ x)‖ := fun x =>
      norm_prod_sub_prod_le _ _ hCpos.le (fun l => hfC l _) (fun l => hgl_bdd l _)
    have hint_diff : ∀ l : Fin r, Integrable (fun x => ‖f l (shiftAct (a l)⁻¹ x) - gl l (shiftAct (a l)⁻¹ x)‖) (mu hk) :=
      fun l => Integrable.of_bound
        (((hmeas l).comp (measurable_shiftAct _)).sub ((hgl_meas l).comp (measurable_shiftAct _))).norm.aestronglyMeasurable
        (2 * C) (ae_of_all _ fun x => by
          rw [Real.norm_of_nonneg (norm_nonneg _)]
          linarith [norm_sub_le (f l (shiftAct (a l)⁻¹ x)) (gl l (shiftAct (a l)⁻¹ x)), hfC l (shiftAct (a l)⁻¹ x), hgl_bdd l (shiftAct (a l)⁻¹ x)])
    have hinv_int : ∀ l : Fin r,
        ∫ x, ‖f l (shiftAct (a l)⁻¹ x) - gl l (shiftAct (a l)⁻¹ x)‖ ∂(mu hk) =
        ∫ x, ‖f l x - gl l x‖ ∂(mu hk) := by
      intro l
      have hmp := measurePreserving_shiftAct hk (a l)⁻¹
      have him := integral_map (μ := mu hk) (φ := shiftAct (a l)⁻¹)
        (f := fun x => ‖f l x - gl l x‖) hmp.measurable.aemeasurable
        ((hmeas l).sub (hgl_meas l)).norm.aestronglyMeasurable
      rw [hmp.map_eq] at him
      exact him.symm
    calc _ ≤ ∫ x, (C ^ (r - 1) * ∑ l : Fin r, ‖f l (shiftAct (a l)⁻¹ x) - gl l (shiftAct (a l)⁻¹ x)‖) ∂(mu hk) :=
          le_trans hle1 (integral_mono (hint_fprod.sub hint_gprod).norm
            ((integrable_finset_sum_real Finset.univ _ fun l _ => hint_diff l).const_mul _) hpt)
      _ = C ^ (r - 1) * ∑ l : Fin r, ∫ x, ‖f l x - gl l x‖ ∂(mu hk) := by
          rw [integral_const_mul, integral_finset_sum_real Finset.univ _ fun l _ => hint_diff l]
          congr 1; exact Finset.sum_congr rfl fun l _ => hinv_int l
      _ < C ^ (r - 1) * ∑ _l : Fin r, δ :=
          mul_lt_mul_of_pos_left (Finset.sum_lt_sum_of_nonempty ⟨⟨0, hrpos⟩, Finset.mem_univ _⟩
            fun l _ => hgl_L1 l) (by positivity)
      _ = ε / 6 := by simp [δ]; field_simp
      _ < ε / 3 := by linarith
  have hdiff2 : ‖(∏ l : Fin r, ∫ x, gl l x ∂(mu hk)) - ∏ l : Fin r, ∫ x, f l x ∂(mu hk)‖ < ε / 3 := by
    have hbd_int : ∀ (h : SignSpace k → ℂ), Measurable h → (∀ x, ‖h x‖ ≤ C) →
        ‖∫ x, h x ∂(mu hk)‖ ≤ C := fun h hm hb => by
      calc ‖∫ x, h x ∂(mu hk)‖ ≤ ∫ x, ‖h x‖ ∂(mu hk) := norm_integral_le_integral_norm _
        _ ≤ ∫ _x, C ∂(mu hk) := integral_mono
            (Integrable.of_bound hm.norm.aestronglyMeasurable C (ae_of_all _ fun x => by
              rw [Real.norm_of_nonneg (norm_nonneg _)]; exact hb x))
            (integrable_const C) hb
        _ = C := by simp
    have htele := norm_prod_sub_prod_le (fun l => ∫ x, gl l x ∂(mu hk)) (fun l => ∫ x, f l x ∂(mu hk))
      hCpos.le (fun l => hbd_int (gl l) (hgl_meas l) (hgl_bdd l)) (fun l => hbd_int (f l) (hmeas l) (hfC l))
    have hsub_int : ∀ l : Fin r, ‖(∫ x, gl l x ∂(mu hk)) - ∫ x, f l x ∂(mu hk)‖ < δ := by
      intro l
      have hint_f : Integrable (f l) (mu hk) :=
        Integrable.of_bound (hmeas l).aestronglyMeasurable C (ae_of_all _ (hfC l))
      have hint_g : Integrable (gl l) (mu hk) :=
        Integrable.of_bound (hgl_meas l).aestronglyMeasurable C (ae_of_all _ (hgl_bdd l))
      rw [← integral_sub hint_g hint_f]
      calc ‖∫ x, (gl l x - f l x) ∂(mu hk)‖ ≤ ∫ x, ‖gl l x - f l x‖ ∂(mu hk) := norm_integral_le_integral_norm _
        _ = ∫ x, ‖f l x - gl l x‖ ∂(mu hk) := by simp_rw [norm_sub_rev]
        _ < δ := hgl_L1 l
    calc _ ≤ C ^ (r - 1) * ∑ l : Fin r, ‖(∫ x, gl l x ∂(mu hk)) - ∫ x, f l x ∂(mu hk)‖ := htele
      _ < C ^ (r - 1) * ∑ _l : Fin r, δ :=
          mul_lt_mul_of_pos_left (Finset.sum_lt_sum_of_nonempty ⟨⟨0, hrpos⟩, Finset.mem_univ _⟩
            fun l _ => hsub_int l) (by positivity)
      _ = ε / 6 := by simp [δ]; field_simp
      _ < ε / 3 := by linarith
  -- Triangle inequality combines the three `< ε / 3` bounds!
  have htri : (∫ x, (∏ l : Fin r, f l (shiftAct (a l)⁻¹ x)) ∂(mu hk)) - ∏ l : Fin r, ∫ x, f l x ∂(mu hk) =
      ((∫ x, (∏ l : Fin r, f l (shiftAct (a l)⁻¹ x)) ∂(mu hk)) - ∫ x, (∏ l : Fin r, gl l (shiftAct (a l)⁻¹ x)) ∂(mu hk)) +
      ((∫ x, (∏ l : Fin r, gl l (shiftAct (a l)⁻¹ x)) ∂(mu hk)) - ∏ l : Fin r, ∫ x, gl l x ∂(mu hk)) +
      ((∏ l : Fin r, ∫ x, gl l x ∂(mu hk)) - ∏ l : Fin r, ∫ x, f l x ∂(mu hk)) := by ring
  rw [htri]
  have h1 := norm_add_le
    (((∫ x, (∏ l : Fin r, f l (shiftAct (a l)⁻¹ x)) ∂(mu hk)) - ∫ x, (∏ l : Fin r, gl l (shiftAct (a l)⁻¹ x)) ∂(mu hk)) +
     ((∫ x, (∏ l : Fin r, gl l (shiftAct (a l)⁻¹ x)) ∂(mu hk)) - ∏ l : Fin r, ∫ x, gl l x ∂(mu hk)))
    ((∏ l : Fin r, ∫ x, gl l x ∂(mu hk)) - ∏ l : Fin r, ∫ x, f l x ∂(mu hk))
  have h2 := norm_add_le
    ((∫ x, (∏ l : Fin r, f l (shiftAct (a l)⁻¹ x)) ∂(mu hk)) - ∫ x, (∏ l : Fin r, gl l (shiftAct (a l)⁻¹ x)) ∂(mu hk))
    ((∫ x, (∏ l : Fin r, gl l (shiftAct (a l)⁻¹ x)) ∂(mu hk)) - ∏ l : Fin r, ∫ x, gl l x ∂(mu hk))
  linarith

/-- **Corollary 4 (Weighted `L^2` convergence)**: for any `k ≥ 2`, probability weights `w_N`
on positive integers with `sup_n w_N(n) → 0`, and bounded measurable `f : Fin k → SignSpace k → ℂ`,
`weightedAvg genShift (w N) f → ∏ i, ∫ f_i ∂(mu hk)` in `L^2(mu hk)`. -/
theorem cor4_weighted_L2_convergence {k : ℕ} (hk : 2 ≤ k)
    {w : ℕ → ℕ → ℝ} (hw : IsProbWeights w)
    (f : Fin k → SignSpace k → ℂ)
    (hmeas : ∀ i : Fin k, Measurable (f i))
    (hbdd : ∀ i : Fin k, ∃ C : ℝ, ∀ x, ‖f i x‖ ≤ C) :
    Tendsto (fun N : ℕ =>
      ∫ x, ‖weightedAvg genShift (w N) f x - ∏ i : Fin k, ∫ y, f i y ∂(mu hk)‖ ^ 2 ∂(mu hk))
      atTop (𝓝 0) := by
  rcases hw with ⟨hw_nn, hw_zero, hw_sum, hw_one, hw_vanish⟩
  have hkpos : 0 < k := by omega
  choose Cl hCl using hbdd
  let C : ℝ := max 1 (Finset.univ.sup' ⟨⟨0, hkpos⟩, Finset.mem_univ _⟩ Cl)
  have hC1 : 1 ≤ C := le_max_left _ _
  have hCpos : 0 < C := lt_of_lt_of_le zero_lt_one hC1
  have hfC : ∀ i x, ‖f i x‖ ≤ C := fun i x =>
    le_trans (hCl i x) (le_trans (Finset.le_sup' Cl (Finset.mem_univ i)) (le_max_right _ _))
  let Y (n : ℕ) (x : SignSpace k) : ℂ := ∏ i : Fin k, f i ((genShift i)^[n] x)
  let c : ℂ := ∏ i : Fin k, ∫ y, f i y ∂(mu hk)
  have hY_meas : ∀ n, Measurable (Y n) := fun n =>
    Finset.measurable_prod Finset.univ fun i _ =>
      (hmeas i).comp (by
        have hact : (genShift i)^[n] = shiftAct ((gen i) ^ n)⁻¹ := by
          funext x; ext p
          rw [genShift_iterate_apply, shiftAct, inv_inv]
        rw [hact]
        exact measurable_shiftAct _)
  have hY_bdd : ∀ n x, ‖Y n x‖ ≤ C ^ k := fun n x => by
    dsimp [Y]; rw [norm_prod]
    calc _ ≤ ∏ _i : Fin k, C := real_prod_le_prod _ _ _ (fun _ _ => norm_nonneg _) (fun i _ => hfC i _)
      _ = C ^ k := by simp
  have hc_bdd : ‖c‖ ≤ C ^ k := by
    dsimp [c]; rw [norm_prod]
    calc _ ≤ ∏ _i : Fin k, C := real_prod_le_prod _ _ _ (fun _ _ => norm_nonneg _) fun i _ => by
          calc ‖∫ y, f i y ∂(mu hk)‖ ≤ ∫ y, ‖f i y‖ ∂(mu hk) := norm_integral_le_integral_norm _
            _ ≤ ∫ _y, C ∂(mu hk) := integral_mono
                (Integrable.of_bound (hmeas i).norm.aestronglyMeasurable C (ae_of_all _ fun y => by
                  rw [Real.norm_of_nonneg (norm_nonneg _)]; exact hfC i y))
                (integrable_const C) (hfC i)
            _ = C := by simp
      _ = C ^ k := by simp
  let B : ℝ := 2 * C ^ k
  have hBpos : 0 < B := by positivity
  have hYc_bdd : ∀ n x, ‖Y n x - c‖ ≤ B := fun n x =>
    le_trans (norm_sub_le _ _) (by dsimp [B]; linarith [hY_bdd n x, hc_bdd])
  -- Covariance decay from Proposition 3: for any `δ > 0`, `∃ H`, for all `n, m > H` with `|n - m| > H`,
  -- `‖∫ (Y n - c) * conj (Y m - c) ∂mu‖ < δ`!
  have hcov_decay : ∀ δ > 0, ∃ H : ℕ, ∀ n m : ℕ,
      H < n → H < m → H < Int.natAbs ((n : ℤ) - (m : ℤ)) →
      ‖∫ x, (Y n x - c) * starRingEnd ℂ (Y m x - c) ∂(mu hk)‖ < δ := by
    intro δ hδ
    have hδ3 : 0 < δ / 3 := by positivity
    -- Apply Prop 3 to: (1) `2k` functions `(f, conj f)` within `δ / 3`, (2) `k` functions `f` within `δ / (3 * (C^k + 1))`.
    let f2 : Fin (k + k) → SignSpace k → ℂ := fun l =>
      if h : l.1 < k then f ⟨l.1, h⟩ else fun x => starRingEnd ℂ (f ⟨l.1 - k, by omega⟩ x)
    have hf2_meas : ∀ l, Measurable (f2 l) := fun l => by
      dsimp [f2]; split_ifs with h
      · exact hmeas _
      · exact Complex.continuous_conj.measurable.comp (hmeas _)
    have hf2_bdd : ∀ l, ∃ M, ∀ x, ‖f2 l x‖ ≤ M := fun l => ⟨C, fun x => by
      dsimp [f2]; split_ifs with h
      · exact hfC _ x
      · rw [RCLike.norm_conj]; exact hfC _ x⟩
    rcases prop3_mixing_all_orders hk (k + k) f2 hf2_meas hf2_bdd (δ / 3) hδ3 with ⟨K2, hK2⟩
    let δ1 : ℝ := δ / (3 * (C ^ k + 1))
    have hδ1 : 0 < δ1 := by positivity
    rcases prop3_mixing_all_orders hk k f hmeas (fun i => ⟨C, hfC i⟩) δ1 hδ1 with ⟨K1, hK1⟩
    let K := K1 ∪ K2
    let H : ℕ := K.sup wordLen
    refine ⟨H, fun n m hn hm hnm => ?_⟩
    -- Check pairwise separation for `a2 : Fin (k + k) → FreeGen k` with `s_i^n` on first `k`, `s_i^m` on second `k`!
    let a1 (i : Fin k) : FreeGen k := (gen i) ^ n
    let a2 (l : Fin (k + k)) : FreeGen k :=
      if h : l.1 < k then (gen ⟨l.1, h⟩) ^ n else (gen ⟨l.1 - k, by omega⟩) ^ m
    have hword_diff : ∀ (i j : Fin k) (p q : ℕ), i ≠ j →
        wordLen (((gen i) ^ p)⁻¹ * (gen j) ^ q) = p + q := by
      intro i j p q hij
      by_cases hp : p = 0
      · subst hp
        rw [pow_zero, inv_one, one_mul, ← zpow_natCast, wordLen_gen_zpow]; simp
      by_cases hq : q = 0
      · subst hq
        rw [pow_zero, mul_one, wordLen_inv, ← zpow_natCast, wordLen_gen_zpow]; simp
      have h1 : (((gen i) ^ p)⁻¹).toWord = List.replicate p (i, false) := by
        have : ((gen i) ^ p)⁻¹ = (gen i) ^ (-(p : ℤ)) := by rw [zpow_neg, zpow_natCast]
        rw [this, show -(p : ℤ) = Int.negSucc (p - 1) by omega, ← mk_replicate_false i (p - 1),
          FreeGroup.toWord_mk, FreeGroup.IsReduced.reduce_eq (List.isChain_replicate_of_rel _ (by simp)),
          Nat.sub_add_cancel (Nat.pos_of_ne_zero hp)]
      have h2 : ((gen j) ^ q).toWord = List.replicate q (j, true) := by
        rw [← zpow_natCast, ← mk_replicate_true j q, FreeGroup.toWord_mk,
          FreeGroup.IsReduced.reduce_eq (List.isChain_replicate_of_rel _ (by simp))]
      have hcat_red : FreeGroup.IsReduced (List.replicate p (i, false) ++ List.replicate q (j, true)) := by
        rw [FreeGroup.IsReduced, List.isChain_append]
        refine ⟨List.isChain_replicate_of_rel _ (by simp), List.isChain_replicate_of_rel _ (by simp),
          fun a ha b hb => ?_⟩
        have ha' : a.1 = i := by
          have := List.mem_of_getLast? ha; rw [List.mem_replicate] at this; simp [this.2]
        have hb' : b.1 = j := by
          have := List.mem_of_head? hb; rw [List.mem_replicate] at this; simp [this.2]
        intro heq; exact absurd (ha'.symm.trans (heq.trans hb')) hij
      have hprod : ((gen i) ^ p)⁻¹ * (gen j) ^ q =
          FreeGroup.mk (List.replicate p (i, false) ++ List.replicate q (j, true)) := by
        conv_lhs => rw [← FreeGroup.mk_toWord (x := ((gen i) ^ p)⁻¹), ← FreeGroup.mk_toWord (x := (gen j) ^ q), h1, h2]
        rfl
      unfold wordLen
      rw [hprod, FreeGroup.toWord_mk, FreeGroup.IsReduced.reduce_eq hcat_red,
        List.length_append, List.length_replicate, List.length_replicate]
    have hsep1 : ∀ i j : Fin k, i ≠ j → (a1 i)⁻¹ * a1 j ∉ K1 := by
      intro i j hij hmem
      have hle : wordLen ((a1 i)⁻¹ * a1 j) ≤ H := Finset.le_sup (f := wordLen) (Finset.mem_union_left _ hmem)
      rw [show wordLen ((a1 i)⁻¹ * a1 j) = n + n from hword_diff i j n n hij] at hle
      omega
    have hsep1m : ∀ i j : Fin k, i ≠ j → ((gen i) ^ m)⁻¹ * (gen j) ^ m ∉ K1 := by
      intro i j hij hmem
      have hle : wordLen (((gen i) ^ m)⁻¹ * (gen j) ^ m) ≤ H :=
        Finset.le_sup (f := wordLen) (Finset.mem_union_left _ hmem)
      rw [hword_diff i j m m hij] at hle
      omega
    have hsep2 : ∀ l₁ l₂ : Fin (k + k), l₁ ≠ l₂ → (a2 l₁)⁻¹ * a2 l₂ ∉ K2 := by
      intro l₁ l₂ hne hmem
      have hle : wordLen ((a2 l₁)⁻¹ * a2 l₂) ≤ H :=
        Finset.le_sup (f := wordLen) (Finset.mem_union_right _ hmem)
      dsimp [a2] at hle
      split_ifs at hle with h1 h2 h2
      · have hij : (⟨l₁.1, h1⟩ : Fin k) ≠ ⟨l₂.1, h2⟩ := fun h => by
          have hv : l₁.1 = l₂.1 := congrArg (Fin.val (n := k)) h
          exact hne (Fin.ext hv)
        rw [hword_diff _ _ n n hij] at hle; omega
      · have hl2lt : l₂.1 - k < k := by have := l₂.isLt; omega
        by_cases hij : (⟨l₁.1, h1⟩ : Fin k) = ⟨l₂.1 - k, hl2lt⟩
        · have hz : ((gen ⟨l₂.1 - k, hl2lt⟩) ^ n)⁻¹ * (gen ⟨l₂.1 - k, hl2lt⟩) ^ m =
              (gen ⟨l₂.1 - k, hl2lt⟩) ^ ((m : ℤ) - (n : ℤ)) := by
            rw [← zpow_natCast, ← zpow_natCast, ← zpow_neg, ← zpow_add, neg_add_eq_sub]
          rw [hij, hz, wordLen_gen_zpow] at hle
          have : Int.natAbs ((m : ℤ) - (n : ℤ)) = Int.natAbs ((n : ℤ) - (m : ℤ)) := by
            rw [← Int.natAbs_neg, neg_sub]
          omega
        · rw [hword_diff _ _ n m hij] at hle; omega
      · have hl1lt : l₁.1 - k < k := by have := l₁.isLt; omega
        by_cases hij : (⟨l₁.1 - k, hl1lt⟩ : Fin k) = ⟨l₂.1, h2⟩
        · have hz : ((gen ⟨l₂.1, h2⟩) ^ m)⁻¹ * (gen ⟨l₂.1, h2⟩) ^ n =
              (gen ⟨l₂.1, h2⟩) ^ ((n : ℤ) - (m : ℤ)) := by
            rw [← zpow_natCast, ← zpow_natCast, ← zpow_neg, ← zpow_add, neg_add_eq_sub]
          rw [hij, hz, wordLen_gen_zpow] at hle; omega
        · rw [hword_diff _ _ m n hij] at hle; omega
      · have hl1lt : l₁.1 - k < k := by have := l₁.isLt; omega
        have hl2lt : l₂.1 - k < k := by have := l₂.isLt; omega
        have hij : (⟨l₁.1 - k, hl1lt⟩ : Fin k) ≠ ⟨l₂.1 - k, hl2lt⟩ := fun h => by
          have hv : l₁.1 - k = l₂.1 - k := congrArg Fin.val h
          exact hne (Fin.ext (by omega))
        rw [hword_diff _ _ m m hij] at hle; omega
    -- Relate the translated products to `Y n`, `Y m`, `Y n * conj (Y m)`.
    have hact_eq : ∀ (i : Fin k) (p : ℕ) (x : SignSpace k),
        shiftAct ((gen i) ^ p)⁻¹ x = (genShift i)^[p] x := by
      intro i p x; ext q; rw [genShift_iterate_apply, shiftAct, inv_inv]
    have hm1n := hK1 a1 hsep1
    have hm1m := hK1 (fun i => (gen i) ^ m) hsep1m
    have hm2 := hK2 a2 hsep2
    have hY_n_eq : (∫ x, ∏ i : Fin k, f i (shiftAct (a1 i)⁻¹ x) ∂(mu hk)) = ∫ x, Y n x ∂(mu hk) := by
      congr 1; funext x; dsimp [Y, a1]; exact Finset.prod_congr rfl fun i _ => by rw [hact_eq]
    have hY_m_eq : (∫ x, ∏ i : Fin k, f i (shiftAct ((gen i) ^ m)⁻¹ x) ∂(mu hk)) = ∫ x, Y m x ∂(mu hk) := by
      congr 1; funext x; dsimp [Y]; exact Finset.prod_congr rfl fun i _ => by rw [hact_eq]
    have hY2_eq : (∫ x, ∏ l : Fin (k + k), f2 l (shiftAct (a2 l)⁻¹ x) ∂(mu hk)) =
        ∫ x, Y n x * starRingEnd ℂ (Y m x) ∂(mu hk) := by
      congr 1; funext x
      rw [Fin.prod_univ_add]
      congr 1
      · refine Finset.prod_congr rfl fun i _ => ?_
        dsimp [f2, a2]; simp only [i.isLt, ↓reduceDIte, hact_eq]
      · dsimp [Y]; rw [map_prod]
        refine Finset.prod_congr rfl fun i _ => ?_
        dsimp [f2, a2]
        have hnot : ¬ (k + i.1 < k) := by omega
        simp only [hnot, ↓reduceDIte, Nat.add_sub_cancel_left, hact_eq]
    have hprod2_eq : (∏ l : Fin (k + k), ∫ x, f2 l x ∂(mu hk)) = c * starRingEnd ℂ c := by
      rw [Fin.prod_univ_add]
      congr 1
      · refine Finset.prod_congr rfl fun i _ => ?_
        dsimp [f2]; simp only [i.isLt, ↓reduceDIte]
      · dsimp [c]; rw [map_prod]
        refine Finset.prod_congr rfl fun i _ => ?_
        dsimp [f2]
        have hnot : ¬ (k + i.1 < k) := by omega
        simp only [hnot, ↓reduceDIte, Nat.add_sub_cancel_left]
        exact (integral_conj (μ := mu hk) (f := f i))
    rw [hY_n_eq] at hm1n
    rw [hY_m_eq] at hm1m
    rw [hY2_eq, hprod2_eq] at hm2
    have hint_Yn : Integrable (Y n) (mu hk) :=
      Integrable.of_bound (hY_meas n).aestronglyMeasurable (C ^ k) (ae_of_all _ (hY_bdd n))
    have hint_Ym : Integrable (Y m) (mu hk) :=
      Integrable.of_bound (hY_meas m).aestronglyMeasurable (C ^ k) (ae_of_all _ (hY_bdd m))
    have hint_Ynm : Integrable (fun x => Y n x * starRingEnd ℂ (Y m x)) (mu hk) :=
      Integrable.of_bound ((hY_meas n).mul (Complex.continuous_conj.measurable.comp (hY_meas m))).aestronglyMeasurable
        (C ^ k * C ^ k) (ae_of_all _ fun x => by
          rw [norm_mul, RCLike.norm_conj]; exact mul_le_mul (hY_bdd n x) (hY_bdd m x) (norm_nonneg _) (by positivity))
    have hexpand : ∫ x, (Y n x - c) * starRingEnd ℂ (Y m x - c) ∂(mu hk) =
        ((∫ x, Y n x * starRingEnd ℂ (Y m x) ∂(mu hk)) - c * starRingEnd ℂ c) -
        starRingEnd ℂ c * ((∫ x, Y n x ∂(mu hk)) - c) -
        c * starRingEnd ℂ ((∫ x, Y m x ∂(mu hk)) - c) := by
      have hpt : ∀ x, (Y n x - c) * starRingEnd ℂ (Y m x - c) =
          (Y n x * starRingEnd ℂ (Y m x) - starRingEnd ℂ c * Y n x -
          c * starRingEnd ℂ (Y m x)) + c * starRingEnd ℂ c := fun x => by
        rw [map_sub]; ring
      simp_rw [hpt]
      have h1 : Integrable (fun x => starRingEnd ℂ c * Y n x) (mu hk) := hint_Yn.const_mul _
      have hconj_m : Integrable (fun x => starRingEnd ℂ (Y m x)) (mu hk) :=
        Integrable.of_bound (Complex.continuous_conj.measurable.comp (hY_meas m)).aestronglyMeasurable
          (C ^ k) (ae_of_all _ fun x => by rw [RCLike.norm_conj]; exact hY_bdd m x)
      have h2 : Integrable (fun x => c * starRingEnd ℂ (Y m x)) (mu hk) := hconj_m.const_mul _
      have hsub1 : Integrable (fun x => Y n x * starRingEnd ℂ (Y m x) - starRingEnd ℂ c * Y n x) (mu hk) :=
        hint_Ynm.sub h1
      have hsub2 : Integrable (fun x => Y n x * starRingEnd ℂ (Y m x) - starRingEnd ℂ c * Y n x -
          c * starRingEnd ℂ (Y m x)) (mu hk) := hsub1.sub h2
      rw [integral_add hsub2 (integrable_const (c * starRingEnd ℂ c)),
        integral_sub hsub1 h2, integral_sub hint_Ynm h1,
        integral_const_mul, integral_const_mul, integral_const,
        show (mu hk).real Set.univ = 1 by simp [measureReal_def], one_smul, integral_conj]
      rw [map_sub]; ring
    rw [hexpand]
    have ht1 : ‖starRingEnd ℂ c * ((∫ x, Y n x ∂(mu hk)) - c)‖ < δ / 3 := by
      rw [norm_mul, RCLike.norm_conj]
      calc ‖c‖ * ‖(∫ x, Y n x ∂(mu hk)) - c‖ ≤ C ^ k * δ1 :=
            mul_le_mul hc_bdd hm1n.le (norm_nonneg _) (by positivity)
        _ < (C ^ k + 1) * δ1 := mul_lt_mul_of_pos_right (by linarith) hδ1
        _ = δ / 3 := by dsimp [δ1]; field_simp
    have ht2 : ‖c * starRingEnd ℂ ((∫ x, Y m x ∂(mu hk)) - c)‖ < δ / 3 := by
      rw [norm_mul, RCLike.norm_conj]
      calc ‖c‖ * ‖(∫ x, Y m x ∂(mu hk)) - c‖ ≤ C ^ k * δ1 :=
            mul_le_mul hc_bdd hm1m.le (norm_nonneg _) (by positivity)
        _ < (C ^ k + 1) * δ1 := mul_lt_mul_of_pos_right (by linarith) hδ1
        _ = δ / 3 := by dsimp [δ1]; field_simp
    have htri1 := norm_sub_le
      (((∫ x, Y n x * starRingEnd ℂ (Y m x) ∂(mu hk)) - c * starRingEnd ℂ c) -
       starRingEnd ℂ c * ((∫ x, Y n x ∂(mu hk)) - c))
      (c * starRingEnd ℂ ((∫ x, Y m x ∂(mu hk)) - c))
    have htri2 := norm_sub_le
      ((∫ x, Y n x * starRingEnd ℂ (Y m x) ∂(mu hk)) - c * starRingEnd ℂ c)
      (starRingEnd ℂ c * ((∫ x, Y n x ∂(mu hk)) - c))
    linarith
  -- Now prove `Tendsto ... atTop (𝓝 0)` using `Metric.tendsto_atTop`!
  rw [Metric.tendsto_atTop]
  intro ε hε
  rcases hcov_decay (ε / 3) (by positivity) with ⟨H, hH⟩
  let η : ℝ := (ε / 3) / ((4 * (H : ℝ) + 1) * B ^ 2)
  have hηpos : 0 < η := by positivity
  rcases Filter.eventually_atTop.mp (hw_vanish η hηpos) with ⟨N₀, hN₀⟩
  refine ⟨N₀, fun N hN => ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ => sq_nonneg _)]
  -- Express `∫ ‖weightedAvg - c‖^2` via Dominated Convergence on partial sums `Z M`!
  let Z (M : ℕ) (x : SignSpace k) : ℂ := ∑ n ∈ Finset.range M, (w N n : ℂ) * (Y n x - c)
  have hZ_lim : ∀ x : SignSpace k,
      Tendsto (fun M => Z M x) atTop (𝓝 (weightedAvg genShift (w N) f x - c)) := by
    intro x
    have hsum1 : Summable (fun n : ℕ => (w N n : ℂ) * Y n x) := by
      refine Summable.of_norm_bounded (g := fun n => w N n * C ^ k)
        ((hw_sum N).mul_right (C ^ k)) fun n => ?_
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hw_nn N n)]
      exact mul_le_mul_of_nonneg_left (hY_bdd n x) (hw_nn N n)
    have hsum2 : Summable (fun n : ℕ => (w N n : ℂ) * c) :=
      (Complex.ofRealCLM.summable (hw_sum N)).mul_right c
    have htsum_eq : (∑' n : ℕ, (w N n : ℂ) * (Y n x - c)) = weightedAvg genShift (w N) f x - c := by
      simp_rw [mul_sub]
      rw [Summable.tsum_sub hsum1 hsum2]
      have h2 : (∑' n : ℕ, (w N n : ℂ) * c) = c := by
        rw [tsum_mul_right, ← Complex.ofReal_tsum, hw_one N, Complex.ofReal_one, one_mul]
      rw [h2]; rfl
    have hsum_sub : Summable (fun n : ℕ => (w N n : ℂ) * (Y n x - c)) :=
      (hsum1.sub hsum2).congr fun n => (mul_sub _ _ _).symm
    rw [← htsum_eq]
    exact hsum_sub.hasSum.tendsto_sum_nat
  have hZ_bdd : ∀ M x, ‖Z M x‖ ≤ B := fun M x => by
    calc ‖∑ n ∈ Finset.range M, (w N n : ℂ) * (Y n x - c)‖
        ≤ ∑ n ∈ Finset.range M, ‖(w N n : ℂ) * (Y n x - c)‖ := norm_sum_le _ _
      _ ≤ ∑ n ∈ Finset.range M, w N n * B := Finset.sum_le_sum fun n _ => by
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hw_nn N n)]
          exact mul_le_mul_of_nonneg_left (hYc_bdd n x) (hw_nn N n)
      _ = (∑ n ∈ Finset.range M, w N n) * B := (Finset.sum_mul _ _ _).symm
      _ ≤ (∑' n, w N n) * B := mul_le_mul_of_nonneg_right
          ((hw_sum N).sum_le_tsum (Finset.range M) (fun n _ => hw_nn N n)) hBpos.le
      _ = B := by rw [hw_one N, one_mul]
  have hsupW_lt : ∀ n : ℕ, w N n < η := hN₀ N hN
  have hZ_int_bound : ∀ M : ℕ,
      ∫ x, ‖Z M x‖ ^ 2 ∂(mu hk) ≤ ε / 3 + (4 * (H : ℝ) + 1) * B ^ 2 * η := by
    intro M
    have hnorm_sq : ∀ x : SignSpace k,
        (‖Z M x‖ ^ 2 : ℝ) =
          (∑ n ∈ Finset.range M, ∑ m ∈ Finset.range M,
            (w N n * w N m : ℂ) * ((Y n x - c) * starRingEnd ℂ (Y m x - c))).re := by
      intro x
      have h1 : (‖Z M x‖ ^ 2 : ℝ) = (Z M x * starRingEnd ℂ (Z M x)).re := by
        rw [Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
      rw [h1]
      congr 1
      dsimp [Z]
      rw [map_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun n _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [map_mul, Complex.conj_ofReal]
      ring
    simp_rw [hnorm_sq]
    have hint_cov : ∀ n m : ℕ, Integrable (fun x => (Y n x - c) * starRingEnd ℂ (Y m x - c)) (mu hk) :=
      fun n m => Integrable.of_bound
        (((hY_meas n).sub measurable_const).mul
          (Complex.continuous_conj.measurable.comp ((hY_meas m).sub measurable_const))).aestronglyMeasurable
        (B ^ 2) (ae_of_all _ fun x => by
          rw [norm_mul, RCLike.norm_conj, sq]
          exact mul_le_mul (hYc_bdd n x) (hYc_bdd m x) (norm_nonneg _) hBpos.le)
    have hre_mul : ∀ (n m : ℕ) (x : SignSpace k),
        ((w N n * w N m : ℂ) * ((Y n x - c) * starRingEnd ℂ (Y m x - c))).re =
          (w N n * w N m) * ((Y n x - c) * starRingEnd ℂ (Y m x - c)).re := fun n m x => by
      rw [← Complex.ofReal_mul, Complex.re_ofReal_mul]
    have hsum_int : ∫ x, (∑ n ∈ Finset.range M, ∑ m ∈ Finset.range M,
        (w N n * w N m : ℂ) * ((Y n x - c) * starRingEnd ℂ (Y m x - c))).re ∂(mu hk) =
        ∑ n ∈ Finset.range M, ∑ m ∈ Finset.range M,
          w N n * w N m * (∫ x, (Y n x - c) * starRingEnd ℂ (Y m x - c) ∂(mu hk)).re := by
      simp_rw [Complex.re_sum, hre_mul]
      rw [integral_finset_sum_real (Finset.range M)]
      · refine Finset.sum_congr rfl fun n _ => ?_
        rw [integral_finset_sum_real (Finset.range M)]
        · refine Finset.sum_congr rfl fun m _ => ?_
          rw [integral_const_mul]
          congr 1
          change ∫ x, Complex.reCLM ((Y n x - c) * starRingEnd ℂ (Y m x - c)) ∂(mu hk) =
            Complex.reCLM (∫ x, (Y n x - c) * starRingEnd ℂ (Y m x - c) ∂(mu hk))
          exact Complex.reCLM.integral_comp_comm (hint_cov n m)
        · intro m _
          exact (Complex.reCLM.integrable_comp (hint_cov n m)).const_mul _
      · intro n _
        exact integrable_finset_sum_real (Finset.range M) _ fun m _ =>
          (Complex.reCLM.integrable_comp (hint_cov n m)).const_mul _
    rw [hsum_int]
    -- Bound each term `(n, m)`: if `H < n ∧ H < m ∧ H < |n - m|`, `cov.re ≤ ε / 3`;
    -- otherwise `cov.re ≤ B ^ 2`, and `w N 0 = 0` lets us exclude `n = 0` and `m = 0`!
    have hcov_bdd : ∀ n m : ℕ, (∫ x, (Y n x - c) * starRingEnd ℂ (Y m x - c) ∂(mu hk)).re ≤ B ^ 2 := by
      intro n m
      calc (∫ x, (Y n x - c) * starRingEnd ℂ (Y m x - c) ∂(mu hk)).re
          ≤ ‖∫ x, (Y n x - c) * starRingEnd ℂ (Y m x - c) ∂(mu hk)‖ := Complex.re_le_norm _
        _ ≤ ∫ x, ‖(Y n x - c) * starRingEnd ℂ (Y m x - c)‖ ∂(mu hk) := norm_integral_le_integral_norm _
        _ ≤ ∫ _x, B ^ 2 ∂(mu hk) := integral_mono (hint_cov n m).norm (integrable_const _) fun x => by
            rw [norm_mul, RCLike.norm_conj, sq]
            exact mul_le_mul (hYc_bdd n x) (hYc_bdd m x) (norm_nonneg _) hBpos.le
        _ = B ^ 2 := by simp
    let isBad (n m : ℕ) : Prop := ¬ (H < n ∧ H < m ∧ H < Int.natAbs ((n : ℤ) - (m : ℤ)))
    have hterm_le : ∀ n m : ℕ,
        w N n * w N m * (∫ x, (Y n x - c) * starRingEnd ℂ (Y m x - c) ∂(mu hk)).re ≤
          w N n * w N m * (ε / 3) + if isBad n m then w N n * w N m * B ^ 2 else 0 := by
      intro n m
      have hwnm : 0 ≤ w N n * w N m := mul_nonneg (hw_nn N n) (hw_nn N m)
      by_cases hb : isBad n m
      · rw [if_pos hb]
        have h1 : w N n * w N m * (∫ x, (Y n x - c) * starRingEnd ℂ (Y m x - c) ∂(mu hk)).re ≤
            w N n * w N m * B ^ 2 := mul_le_mul_of_nonneg_left (hcov_bdd n m) hwnm
        have h2 : 0 ≤ w N n * w N m * (ε / 3) := mul_nonneg hwnm (by positivity)
        linarith
      · rw [if_neg hb]
        rw [add_zero]
        dsimp [isBad] at hb
        push Not at hb
        have hlt := hH n m hb.1 hb.2.1 hb.2.2
        have hre : (∫ x, (Y n x - c) * starRingEnd ℂ (Y m x - c) ∂(mu hk)).re ≤ ε / 3 :=
          le_trans (Complex.re_le_norm _) hlt.le
        exact mul_le_mul_of_nonneg_left hre hwnm
    have hsum_le : ∑ n ∈ Finset.range M, ∑ m ∈ Finset.range M,
        w N n * w N m * (∫ x, (Y n x - c) * starRingEnd ℂ (Y m x - c) ∂(mu hk)).re ≤
        (∑ n ∈ Finset.range M, ∑ m ∈ Finset.range M, w N n * w N m * (ε / 3)) +
        (∑ n ∈ Finset.range M, ∑ m ∈ Finset.range M, if isBad n m then w N n * w N m * B ^ 2 else 0) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun n _ => ?_
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun m _ => hterm_le n m
    -- Part 1: good sum `≤ 1 * 1 * (ε / 3) = ε / 3`!
    have hsumW : ∑ n ∈ Finset.range M, w N n ≤ 1 := by
      calc ∑ n ∈ Finset.range M, w N n ≤ ∑' n, w N n :=
            (hw_sum N).sum_le_tsum (Finset.range M) (fun n _ => hw_nn N n)
        _ = 1 := hw_one N
    have hgood : ∑ n ∈ Finset.range M, ∑ m ∈ Finset.range M, w N n * w N m * (ε / 3) ≤ ε / 3 := by
      have hfac : (∑ n ∈ Finset.range M, ∑ m ∈ Finset.range M, w N n * w N m * (ε / 3)) =
          (∑ n ∈ Finset.range M, w N n) * (∑ m ∈ Finset.range M, w N m) * (ε / 3) := by
        simp_rw [← Finset.sum_mul]
        congr 1
        simp_rw [← Finset.mul_sum]
        rw [← Finset.sum_mul]
      rw [hfac]
      have hnnW : 0 ≤ ∑ n ∈ Finset.range M, w N n := Finset.sum_nonneg fun n _ => hw_nn N n
      have hsq : (∑ n ∈ Finset.range M, w N n) * (∑ m ∈ Finset.range M, w N m) ≤ 1 := by
        calc _ ≤ 1 * 1 := mul_le_mul hsumW hsumW hnnW zero_le_one
          _ = 1 := one_mul 1
      calc _ ≤ 1 * (ε / 3) := mul_le_mul_of_nonneg_right hsq (by positivity)
        _ = ε / 3 := one_mul _
    -- Part 2: bad sum `≤ (4H + 1) * η * B ^ 2`!
    -- Split `isBad n m` into `n ≤ H` (mass `≤ H * η`), `m ≤ H` (mass `≤ H * η`), `|n - m| ≤ H` (mass `≤ (2H + 1) * η`)!
    have hbad : ∑ n ∈ Finset.range M, ∑ m ∈ Finset.range M, (if isBad n m then w N n * w N m * B ^ 2 else 0) ≤
        (4 * (H : ℝ) + 1) * B ^ 2 * η := by
      have hpt_bad : ∀ n m : ℕ,
          (if isBad n m then w N n * w N m * B ^ 2 else 0) ≤
          ((if n ≤ H then w N n * w N m else 0) +
           (if m ≤ H then w N n * w N m else 0) +
           (if Int.natAbs ((n : ℤ) - (m : ℤ)) ≤ H then w N n * w N m else 0)) * B ^ 2 := by
        intro n m
        have hwnm : 0 ≤ w N n * w N m := mul_nonneg (hw_nn N n) (hw_nn N m)
        by_cases hb : isBad n m
        · rw [if_pos hb]
          dsimp [isBad] at hb
          have hor : n ≤ H ∨ m ≤ H ∨ Int.natAbs ((n : ℤ) - (m : ℤ)) ≤ H := by
            by_contra hnot; push Not at hnot; exact hb hnot
          have h1 : w N n * w N m ≤ (if n ≤ H then w N n * w N m else 0) +
              (if m ≤ H then w N n * w N m else 0) +
              (if Int.natAbs ((n : ℤ) - (m : ℤ)) ≤ H then w N n * w N m else 0) := by
            have ha1 : 0 ≤ if n ≤ H then w N n * w N m else 0 := by split_ifs <;> linarith
            have ha2 : 0 ≤ if m ≤ H then w N n * w N m else 0 := by split_ifs <;> linarith
            have ha3 : 0 ≤ if Int.natAbs ((n : ℤ) - (m : ℤ)) ≤ H then w N n * w N m else 0 := by split_ifs <;> linarith
            rcases hor with h | h | h
            · rw [if_pos h]; linarith
            · rw [if_pos h]; linarith
            · rw [if_pos h]; linarith
          exact mul_le_mul_of_nonneg_right h1 (sq_nonneg B)
        · rw [if_neg hb]
          have hnn : 0 ≤ (if n ≤ H then w N n * w N m else 0) +
              (if m ≤ H then w N n * w N m else 0) +
              (if Int.natAbs ((n : ℤ) - (m : ℤ)) ≤ H then w N n * w N m else 0) := by
            have h1 : 0 ≤ if n ≤ H then w N n * w N m else 0 := by split_ifs <;> linarith
            have h2 : 0 ≤ if m ≤ H then w N n * w N m else 0 := by split_ifs <;> linarith
            have h3 : 0 ≤ if Int.natAbs ((n : ℤ) - (m : ℤ)) ≤ H then w N n * w N m else 0 := by split_ifs <;> linarith
            linarith
          exact mul_nonneg hnn (sq_nonneg B)
      have hB1 : ∑ n ∈ Finset.range M, ∑ m ∈ Finset.range M, (if n ≤ H then w N n * w N m else 0) ≤ (H : ℝ) * η := by
        have hstep : ∀ n ∈ Finset.range M, (∑ m ∈ Finset.range M, if n ≤ H then w N n * w N m else 0) ≤
            if 1 ≤ n ∧ n ≤ H then η else 0 := by
          intro n _
          by_cases h0 : n = 0
          · subst h0; simp [hw_zero N]
          · by_cases hnH : n ≤ H
            · have h1n : 1 ≤ n ∧ n ≤ H := ⟨Nat.pos_of_ne_zero h0, hnH⟩
              rw [if_pos h1n]
              have hcongr : (∑ m ∈ Finset.range M, if n ≤ H then w N n * w N m else 0) =
                  w N n * ∑ m ∈ Finset.range M, w N m := by
                rw [Finset.mul_sum]
                exact Finset.sum_congr rfl fun m _ => by rw [if_pos hnH]
              rw [hcongr]
              calc w N n * ∑ m ∈ Finset.range M, w N m ≤ w N n * 1 :=
                    mul_le_mul_of_nonneg_left hsumW (hw_nn N n)
                _ = w N n := mul_one _
                _ ≤ η := (hsupW_lt n).le
            · simp [hnH]
        calc _ ≤ ∑ n ∈ Finset.range M, if 1 ≤ n ∧ n ≤ H then η else 0 := Finset.sum_le_sum hstep
          _ ≤ ∑ n ∈ Finset.Icc 1 H, η := by
              rw [← Finset.sum_filter]
              refine Finset.sum_le_sum_of_subset_of_nonneg (fun n hn => ?_) (fun _ _ _ => hηpos.le)
              rcases Finset.mem_filter.mp hn with ⟨_, h1, h2⟩
              exact Finset.mem_Icc.mpr ⟨h1, h2⟩
          _ = (H : ℝ) * η := by simp
      have hB2 : ∑ n ∈ Finset.range M, ∑ m ∈ Finset.range M, (if m ≤ H then w N n * w N m else 0) ≤ (H : ℝ) * η := by
        rw [Finset.sum_comm]
        calc ∑ m ∈ Finset.range M, ∑ n ∈ Finset.range M, (if m ≤ H then w N n * w N m else 0)
            = ∑ m ∈ Finset.range M, ∑ n ∈ Finset.range M, (if m ≤ H then w N m * w N n else 0) := by
              refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun n _ => by split_ifs <;> ring
          _ ≤ (H : ℝ) * η := hB1
      have hB3 : ∑ n ∈ Finset.range M, ∑ m ∈ Finset.range M,
          (if Int.natAbs ((n : ℤ) - (m : ℤ)) ≤ H then w N n * w N m else 0) ≤ (2 * (H : ℝ) + 1) * η := by
        have hinner : ∀ n ∈ Finset.range M,
            (∑ m ∈ Finset.range M, if Int.natAbs ((n : ℤ) - (m : ℤ)) ≤ H then w N n * w N m else 0) ≤
              w N n * ((2 * (H : ℝ) + 1) * η) := by
          intro n _
          have hsub : (Finset.range M).filter (fun m : ℕ => Int.natAbs ((n : ℤ) - (m : ℤ)) ≤ H) ⊆
              Finset.Icc (n - H) (n + H) := by
            intro m hm
            have hle := (Finset.mem_filter.mp hm).2
            rw [Finset.mem_Icc]
            omega
          have hcard : (Finset.Icc (n - H) (n + H)).card ≤ 2 * H + 1 := by
            rw [Nat.card_Icc]; omega
          calc ∑ m ∈ Finset.range M, (if Int.natAbs ((n : ℤ) - (m : ℤ)) ≤ H then w N n * w N m else 0)
              = ∑ m ∈ (Finset.range M).filter (fun m : ℕ => Int.natAbs ((n : ℤ) - (m : ℤ)) ≤ H),
                  w N n * w N m := (Finset.sum_filter _ _).symm
            _ ≤ ∑ _m ∈ (Finset.range M).filter (fun m : ℕ => Int.natAbs ((n : ℤ) - (m : ℤ)) ≤ H),
                  w N n * η := Finset.sum_le_sum fun m _ =>
                    mul_le_mul_of_nonneg_left (hsupW_lt m).le (hw_nn N n)
            _ ≤ ∑ _m ∈ Finset.Icc (n - H) (n + H), w N n * η :=
                  Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => mul_nonneg (hw_nn N n) hηpos.le
            _ = ((Finset.Icc (n - H) (n + H)).card : ℝ) * (w N n * η) := by simp
            _ ≤ ((2 * H + 1 : ℕ) : ℝ) * (w N n * η) :=
                  mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (mul_nonneg (hw_nn N n) hηpos.le)
            _ = w N n * ((2 * (H : ℝ) + 1) * η) := by push_cast; ring
        calc _ ≤ ∑ n ∈ Finset.range M, w N n * ((2 * (H : ℝ) + 1) * η) := Finset.sum_le_sum hinner
          _ = (∑ n ∈ Finset.range M, w N n) * ((2 * (H : ℝ) + 1) * η) := (Finset.sum_mul _ _ _).symm
          _ ≤ 1 * ((2 * (H : ℝ) + 1) * η) := mul_le_mul_of_nonneg_right hsumW (by positivity)
          _ = (2 * (H : ℝ) + 1) * η := one_mul _
      calc ∑ n ∈ Finset.range M, ∑ m ∈ Finset.range M, (if isBad n m then w N n * w N m * B ^ 2 else 0)
          ≤ ∑ n ∈ Finset.range M, ∑ m ∈ Finset.range M,
              ((if n ≤ H then w N n * w N m else 0) +
               (if m ≤ H then w N n * w N m else 0) +
               (if Int.natAbs ((n : ℤ) - (m : ℤ)) ≤ H then w N n * w N m else 0)) * B ^ 2 :=
            Finset.sum_le_sum fun n _ => Finset.sum_le_sum fun m _ => hpt_bad n m
        _ = ((∑ n ∈ Finset.range M, ∑ m ∈ Finset.range M, if n ≤ H then w N n * w N m else 0) +
             (∑ n ∈ Finset.range M, ∑ m ∈ Finset.range M, if m ≤ H then w N n * w N m else 0) +
             (∑ n ∈ Finset.range M, ∑ m ∈ Finset.range M,
               if Int.natAbs ((n : ℤ) - (m : ℤ)) ≤ H then w N n * w N m else 0)) * B ^ 2 := by
            simp_rw [← Finset.sum_mul, Finset.sum_add_distrib]
        _ ≤ ((H : ℝ) * η + (H : ℝ) * η + (2 * (H : ℝ) + 1) * η) * B ^ 2 :=
            mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg B)
        _ = (4 * (H : ℝ) + 1) * B ^ 2 * η := by ring
    linarith
  -- Pass to the limit `M → ∞` by Dominated Convergence!
  have hZ_tend : Tendsto (fun M => ∫ x, ‖Z M x‖ ^ 2 ∂(mu hk)) atTop
      (𝓝 (∫ x, ‖weightedAvg genShift (w N) f x - c‖ ^ 2 ∂(mu hk))) := by
    refine MeasureTheory.tendsto_integral_of_dominated_convergence (fun _ => B ^ 2)
      (fun M => (Finset.measurable_sum (Finset.range M) fun n _ =>
        measurable_const.mul ((hY_meas n).sub measurable_const)).norm.pow_const 2 |>.aestronglyMeasurable)
      (integrable_const _) (fun M => ae_of_all _ fun x => by
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        exact pow_le_pow_left₀ (norm_nonneg _) (hZ_bdd M x) 2)
      (ae_of_all _ fun x => ((hZ_lim x).norm).pow 2)
  have hlim_le : ∫ x, ‖weightedAvg genShift (w N) f x - c‖ ^ 2 ∂(mu hk) ≤
      ε / 3 + (4 * (H : ℝ) + 1) * B ^ 2 * η :=
    le_of_tendsto hZ_tend (eventually_atTop.mpr ⟨0, fun M _ => hZ_int_bound M⟩)
  have hη_eq : (4 * (H : ℝ) + 1) * B ^ 2 * η = ε / 3 := by
    dsimp [η]; field_simp
  linarith

/-- **Ordinary `L^2` convergence** (Theorem 1(2), first sentence): special case of Corollary 4
for uniform Cesàro weights on `{1, ..., N}`. -/
theorem theorem1_part2_ordinary_L2 {k : ℕ} (hk : 2 ≤ k)
    (f : Fin k → SignSpace k → ℂ)
    (hmeas : ∀ i : Fin k, Measurable (f i))
    (hbdd : ∀ i : Fin k, ∃ C : ℝ, ∀ x, ‖f i x‖ ≤ C) :
    Tendsto (fun N : ℕ =>
      ∫ x, ‖ordinaryAvg genShift N f x - ∏ i : Fin k, ∫ y, f i y ∂(mu hk)‖ ^ 2 ∂(mu hk))
      atTop (𝓝 0) := by
  let w (N n : ℕ) : ℝ :=
    if N = 0 then (if n = 1 then 1 else 0)
    else if n ∈ Finset.Icc 1 N then (N : ℝ)⁻¹ else 0
  have hw : IsProbWeights w := by
    refine ⟨fun N n => ?_, fun N => ?_, fun N => ?_, fun N => ?_, fun ε hε => ?_⟩
    · dsimp [w]; split_ifs <;> positivity
    · dsimp [w]; split_ifs <;> simp_all
    · dsimp [w]
      split_ifs with h0
      · exact summable_of_ne_finset_zero (s := {1}) fun n hn => by
          have : n ≠ 1 := Finset.notMem_singleton.mp hn
          simp [this]
      · exact summable_of_ne_finset_zero (s := Finset.Icc 1 N) fun n hn => by simp [hn]
    · dsimp [w]
      split_ifs with h0
      · rw [tsum_eq_single 1 (fun n hn => by simp [hn])]; simp
      · rw [tsum_eq_sum (s := Finset.Icc 1 N) (fun n hn => by simp [hn])]
        have hsum : ∑ n ∈ Finset.Icc 1 N, (if n ∈ Finset.Icc 1 N then (N : ℝ)⁻¹ else 0) =
            ∑ _n ∈ Finset.Icc 1 N, (N : ℝ)⁻¹ := Finset.sum_congr rfl fun n hn => by simp [hn]
        rw [hsum, Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
        have hNpos : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr h0
        exact mul_inv_cancel₀ hNpos
    · obtain ⟨M, hM⟩ := exists_nat_gt (1 / ε)
      refine eventually_atTop.mpr ⟨max M 1, fun N hN n => ?_⟩
      have hN1 : 1 ≤ N := le_trans (le_max_right _ _) hN
      have hN0 : N ≠ 0 := by omega
      have hNM : M ≤ N := le_trans (le_max_left _ _) hN
      dsimp [w]
      rw [if_neg hN0]
      by_cases hn : n ∈ Finset.Icc 1 N
      · rw [if_pos hn]
        have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
        have hlt : 1 / ε < (N : ℝ) := lt_of_lt_of_le hM (by exact_mod_cast hNM)
        rw [div_lt_iff₀ hε] at hlt
        rw [inv_lt_iff_one_lt_mul₀ hNpos]; linarith
      · rw [if_neg hn]; exact hε
  have htend := cor4_weighted_L2_convergence hk hw f hmeas hbdd
  refine htend.congr' (eventually_atTop.mpr ⟨1, fun N hN => ?_⟩)
  have hN0 : N ≠ 0 := by omega
  congr 1; funext x; congr 2; congr 1
  unfold weightedAvg ordinaryAvg
  rw [tsum_eq_sum (s := Finset.Icc 1 N) (fun n hn => by
    dsimp [w]; rw [if_neg hN0, if_neg hn]; simp)]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun n hn => ?_
  dsimp [w]
  rw [if_neg hN0, if_pos hn]
  simp

end FreeGroupErgodic

