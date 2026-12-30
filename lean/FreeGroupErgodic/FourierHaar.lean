-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FreeGroupErgodic.IncidenceForest
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.Probability.Independence.InfinitePi
public import Mathlib.Probability.BorelCantelli
public import Mathlib.Analysis.PSeries

/-!
# Equation (1), Fourier Uniqueness, G-Invariance, and Almost-Sure Oscillation

Proves:
1. Two-sided isomorphism between `(p, r)` and `x : SignSpace k` via `rootRecover` / `rootSplit`,
   including surjectivity of `parityMap` and finite linear coordinate expansion.
2. Finite Fourier inversion and Fourier uniqueness for probability measures on `I → Sign`
   with `Countable I`.
3. **Equation (1)**: exact character integral formula for `mu hk`.
4. **Block moment formula** for `parityLaw k` and **G-invariance** of `mu hk`.
5. **Theorem 1(3)**: almost-sure oscillation `limsup A_N = 1` and `liminf A_N = -1` for the
   full tuple of sign functions `f_i(x) = signVal (x (i, 1))`.
-/

@[expose] public section

open MeasureTheory Filter Topology ProbabilityTheory
open scoped ENNReal BigOperators Classical

namespace FreeGroupErgodic

/-! ### Part 1: Root-Tree Isomorphism and Finite Linear Expansion -/

lemma measurable_sign_add {α : Type*} [MeasurableSpace α] {f₁ f₂ : α → Sign}
    (hf₁ : Measurable f₁) (hf₂ : Measurable f₂) : Measurable (fun a => f₁ a + f₂ a) :=
  (measurable_of_countable (fun pq : Sign × Sign => pq.1 + pq.2)).comp (hf₁.prodMk hf₂)

lemma measurable_sign_finset_sum {α ι : Type*} [MeasurableSpace α] (s : Finset ι)
    (F : ι → α → Sign) (hF : ∀ i ∈ s, Measurable (F i)) :
    Measurable (fun a => ∑ i ∈ s, F i a) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hstep : (fun x => ∑ i ∈ insert a s, F i x) = fun x => F a x + ∑ i ∈ s, F i x := by
      funext x; exact Finset.sum_insert ha
    rw [hstep]
    exact measurable_sign_add (hF a (Finset.mem_insert_self a s))
      (ih fun i hi => hF i (Finset.mem_insert_of_mem hi))

lemma measurable_parity {k : ℕ} (g : FreeGen k) (n : ℤ) :
    Measurable (parity g n) :=
  measurable_sign_finset_sum Finset.univ _ fun i _ => measurable_pi_apply (i, g * (gen i) ^ n)

lemma rootRecover_retained {k : ℕ} (hk : 2 ≤ k) (p : FreeGen k → ℕ+ → Sign)
    (r : RootRetained hk → Sign) (c : RootRetained hk) :
    rootRecover hk p r c.1 = r c := by
  unfold rootRecover
  split
  · rfl
  · rename_i g n hpre
    exact absurd (c.2.symm.trans hpre) (by simp)

lemma rootRecover_omitted {k : ℕ} (hk : 2 ≤ k) (p : FreeGen k → ℕ+ → Sign)
    (r : RootRetained hk → Sign) (g : FreeGen k) (n : ℕ+) :
    rootRecover hk p r (rootOmitCoord hk g n) =
      p g n + ∑ j : Fin k, if j = rootChildColor hk g then 0
        else rootRecover hk p r (j, g * (gen j) ^ (n : ℤ)) := by
  have hpre : rootOmitPreimage hk (rootOmitCoord hk g n) = some (g, n) :=
    (rootOmitPreimage_some_iff hk _ g n).mpr rfl
  conv_lhs => unfold rootRecover
  split
  · rename_i hnone; exact absurd (hnone.symm.trans hpre) (by simp)
  · rename_i g' n' hsome
    have heq := Option.some.inj (hsome.symm.trans hpre)
    rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
    rfl

lemma sign_add_self (a : Sign) : a + a = 0 := by
  rcases sign_cases a with rfl | rfl <;> simp [sign_one_add_one]

lemma sum_erase_eq_sum_ite {k : ℕ} (i0 : Fin k) (f : Fin k → Sign) :
    ∑ i ∈ Finset.univ.erase i0, f i = ∑ i : Fin k, if i = i0 then 0 else f i := by
  rw [Finset.sum_ite, Finset.sum_const_zero, zero_add]
  refine Finset.sum_congr ?_ fun _ _ => rfl
  ext i; simp [Finset.mem_erase]

/-- `parityMap (rootRecover hk p r) = p`: `rootRecover` has exact prescribed parities. -/
theorem parityMap_rootRecover {k : ℕ} (hk : 2 ≤ k) (p : FreeGen k → ℕ+ → Sign)
    (r : RootRetained hk → Sign) :
    parityMap (rootRecover hk p r) = p := by
  funext g n
  unfold parityMap parity
  set i0 := rootChildColor hk g
  have hsplit : (∑ i : Fin k, rootRecover hk p r (i, g * (gen i) ^ (n : ℤ))) =
      rootRecover hk p r (i0, g * (gen i0) ^ (n : ℤ)) +
      ∑ i : Fin k, if i = i0 then 0 else rootRecover hk p r (i, g * (gen i) ^ (n : ℤ)) := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i0), sum_erase_eq_sum_ite]
  rw [hsplit]
  have homit := rootRecover_omitted hk p r g n
  change rootRecover hk p r (i0, g * (gen i0) ^ (n : ℤ)) =
    p g n + ∑ j : Fin k, if j = i0 then 0 else rootRecover hk p r (j, g * (gen j) ^ (n : ℤ)) at homit
  rw [homit, add_assoc, sign_add_self, add_zero]

/-- `parityMap` is surjective onto `FreeGen k → ℕ+ → Sign` (`k ≥ 2`). -/
theorem parityMap_surjective {k : ℕ} (hk : 2 ≤ k) :
    Function.Surjective (parityMap (k := k)) :=
  fun p => ⟨rootRecover hk p (fun _ => 0), parityMap_rootRecover hk p _⟩

theorem rootSplit_rootRecover {k : ℕ} (hk : 2 ≤ k) (p : FreeGen k → ℕ+ → Sign)
    (r : RootRetained hk → Sign) :
    rootSplit hk (rootRecover hk p r) = (p, r) := by
  apply Prod.ext
  · exact parityMap_rootRecover hk p r
  · funext c; exact rootRecover_retained hk p r c

theorem rootRecover_rootSplit {k : ℕ} (hk : 2 ≤ k) (x : SignSpace k) :
    rootRecover hk (rootSplit hk x).1 (rootSplit hk x).2 = x := by
  funext c
  induction hr : rootRank hk c using Nat.strong_induction_on generalizing c with
  | _ m ih =>
    unfold rootRecover
    split
    · rfl
    · rename_i g n hpre
      have hc : c = rootOmitCoord hk g n := (rootOmitPreimage_some_iff hk c g n).mp hpre
      have hci : c.1 = rootChildColor hk g := by rw [hc]; rfl
      have hcg : c.2 = g * (gen c.1) ^ (n : ℤ) := by
        calc c.2 = (rootOmitCoord hk g n).2 := congrArg Prod.snd hc
          _ = g * (gen (rootChildColor hk g)) ^ (n : ℤ) := rfl
          _ = g * (gen c.1) ^ (n : ℤ) := by rw [hci]
      have hsum : (∑ j : Fin k, if hj : j = c.1 then (0 : Sign) else
          rootRecover hk (rootSplit hk x).1 (rootSplit hk x).2 (j, g * (gen j) ^ (n : ℤ))) =
          ∑ j : Fin k, if j = c.1 then (0 : Sign) else x (j, g * (gen j) ^ (n : ℤ)) := by
        refine Finset.sum_congr rfl fun j _ => ?_
        by_cases hj : j = c.1
        · simp [hj]
        · simp only [hj, ↓reduceDIte, ↓reduceIte]
          have hlt : rootRank hk (j, g * (gen j) ^ (n : ℤ)) < m := by
            rw [← hr]; exact rootRank_lt_of_ne hk hpre hj
          exact ih _ hlt _ rfl
      rw [hsum]
      change parity g (n : ℤ) x + (∑ j : Fin k, if j = c.1 then 0 else x (j, g * (gen j) ^ (n : ℤ))) = x c
      unfold parity
      have hpar : (∑ i : Fin k, x (i, g * (gen i) ^ (n : ℤ))) =
          x (c.1, g * (gen c.1) ^ (n : ℤ)) +
          ∑ j : Fin k, if j = c.1 then 0 else x (j, g * (gen j) ^ (n : ℤ)) := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ c.1), sum_erase_eq_sum_ite]
      rw [hpar, add_assoc, sign_add_self, add_zero, ← hcg]

/-- Symmetric difference of a finite family of finsets (XOR sum in `ZMod 2`). -/
def finsetSymmDiff {α ι : Type*} [DecidableEq α] (s : Finset ι) (f : ι → Finset α) : Finset α :=
  (s.biUnion f).filter (fun a => Odd (s.filter (fun i => a ∈ f i)).card)

lemma sum_sign_finsetSymmDiff {α ι : Type*} [DecidableEq α]
    (s : Finset ι) (f : ι → Finset α) (x : α → Sign) :
    ∑ i ∈ s, ∑ a ∈ f i, x a = ∑ a ∈ finsetSymmDiff s f, x a := by
  classical
  have h20 : (2 : ZMod 2) = 0 := rfl
  calc ∑ i ∈ s, ∑ a ∈ f i, x a
      = ∑ i ∈ s, ∑ a ∈ s.biUnion f, if a ∈ f i then x a else 0 := by
        refine Finset.sum_congr rfl fun i hi => ?_
        rw [← Finset.sum_filter]
        refine Finset.sum_congr ?_ fun _ _ => rfl
        ext a; simp only [Finset.mem_filter, Finset.mem_biUnion]
        exact ⟨fun ha => ⟨⟨i, hi, ha⟩, ha⟩, fun h => h.2⟩
    _ = ∑ a ∈ s.biUnion f, ∑ i ∈ s, if a ∈ f i then x a else 0 := Finset.sum_comm
    _ = ∑ a ∈ s.biUnion f, ((s.filter (fun i => a ∈ f i)).card : ZMod 2) * x a := by
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    _ = ∑ a ∈ finsetSymmDiff s f, x a := by
        unfold finsetSymmDiff
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun a _ => ?_
        by_cases hodd : Odd (s.filter (fun i => a ∈ f i)).card
        · have hmod : ((s.filter (fun i => a ∈ f i)).card : ZMod 2) = 1 := by
            rcases hodd with ⟨m, hm⟩; rw [hm]; push_cast; rw [h20, zero_mul, zero_add]
          simp [hodd, hmod]
        · have hmod : ((s.filter (fun i => a ∈ f i)).card : ZMod 2) = 0 := by
            rcases Nat.not_odd_iff_even.mp hodd with ⟨m, hm⟩
            rw [hm]; push_cast; rw [← two_mul, h20, zero_mul]
          simp [hodd, hmod]

/-- Every coordinate of `rootRecover hk p r` is a finite `ZMod 2`-linear combination of
finitely many coordinates of `p` and `r`. -/
lemma rootRecover_finite_linear {k : ℕ} (hk : 2 ≤ k) (c : Coord k) :
    ∃ (Dp : Finset (FreeGen k × ℕ+)) (Dr : Finset (RootRetained hk)),
      ∀ (p : FreeGen k → ℕ+ → Sign) (r : RootRetained hk → Sign),
        rootRecover hk p r c = (∑ q ∈ Dp, p q.1 q.2) + (∑ u ∈ Dr, r u) := by
  classical
  induction hr : rootRank hk c using Nat.strong_induction_on generalizing c with
  | _ m ih =>
    cases hpre : rootOmitPreimage hk c with
    | none =>
      let u0 : RootRetained hk := ⟨c, hpre⟩
      refine ⟨∅, {u0}, fun p r => ?_⟩
      simp only [Finset.sum_empty, zero_add]
      rw [Finset.sum_singleton]
      exact rootRecover_retained hk p r u0
    | some gn =>
      rcases gn with ⟨g, n⟩
      have hsub : ∀ j : Fin k, ∃ (Dp : Finset (FreeGen k × ℕ+)) (Dr : Finset (RootRetained hk)),
          ∀ (p : FreeGen k → ℕ+ → Sign) (r : RootRetained hk → Sign),
            (if j = c.1 then (0 : Sign) else rootRecover hk p r (j, g * (gen j) ^ (n : ℤ))) =
              (∑ q ∈ Dp, p q.1 q.2) + (∑ u ∈ Dr, r u) := by
        intro j
        by_cases hj : j = c.1
        · exact ⟨∅, ∅, fun _ _ => by simp [hj]⟩
        · have hlt : rootRank hk (j, g * (gen j) ^ (n : ℤ)) < m := by
            rw [← hr]; exact rootRank_lt_of_ne hk hpre hj
          rcases ih _ hlt _ rfl with ⟨Dp, Dr, hDr⟩
          exact ⟨Dp, Dr, fun p r => by simp only [hj, ↓reduceIte]; exact hDr p r⟩
      choose Dpj Drj hDj using hsub
      let DpAll : Finset (FreeGen k × ℕ+) :=
        symmDiff {(g, n)} (finsetSymmDiff Finset.univ Dpj)
      let DrAll : Finset (RootRetained hk) := finsetSymmDiff Finset.univ Drj
      refine ⟨DpAll, DrAll, fun p r => ?_⟩
      have hstep : rootRecover hk p r c = p g n +
          ∑ j : Fin k, if j = c.1 then (0 : Sign) else rootRecover hk p r (j, g * (gen j) ^ (n : ℤ)) := by
        have hc : c = rootOmitCoord hk g n := (rootOmitPreimage_some_iff hk c g n).mp hpre
        have hci : c.1 = rootChildColor hk g := by rw [hc]; rfl
        rw [hci, hc, rootRecover_omitted]
      rw [hstep]
      have hsumj : (∑ j : Fin k, if j = c.1 then (0 : Sign) else
          rootRecover hk p r (j, g * (gen j) ^ (n : ℤ))) =
          (∑ q ∈ finsetSymmDiff Finset.univ Dpj, p q.1 q.2) + (∑ u ∈ DrAll, r u) := by
        calc ∑ j : Fin k, (if j = c.1 then (0 : Sign) else rootRecover hk p r (j, g * (gen j) ^ (n : ℤ)))
            = ∑ j : Fin k, ((∑ q ∈ Dpj j, p q.1 q.2) + (∑ u ∈ Drj j, r u)) :=
              Finset.sum_congr rfl fun j _ => hDj j p r
          _ = (∑ j : Fin k, ∑ q ∈ Dpj j, p q.1 q.2) + (∑ j : Fin k, ∑ u ∈ Drj j, r u) :=
              Finset.sum_add_distrib
          _ = (∑ q ∈ finsetSymmDiff Finset.univ Dpj, p q.1 q.2) + (∑ u ∈ DrAll, r u) := by
              rw [sum_sign_finsetSymmDiff, sum_sign_finsetSymmDiff]
      rw [hsumj, ← add_assoc]
      congr 1
      -- `p g n + ∑ q ∈ S, p q = ∑ q ∈ symmDiff {(g, n)} S, p q`
      set S := finsetSymmDiff Finset.univ Dpj
      by_cases hmem : (g, n) ∈ S
      · have hsd : symmDiff {(g, n)} S = S.erase (g, n) := by
          ext q; simp only [Finset.mem_symmDiff, Finset.mem_singleton, Finset.mem_erase]
          constructor
          · rintro (⟨rfl, hnot⟩ | ⟨hq, hne⟩)
            · exact absurd hmem hnot
            · exact ⟨hne, hq⟩
          · rintro ⟨hne, hq⟩; right; exact ⟨hq, hne⟩
        rw [show DpAll = S.erase (g, n) from hsd]
        rw [← Finset.add_sum_erase S (fun q => p q.1 q.2) hmem, ← add_assoc, sign_add_self, zero_add]
      · have hsd : symmDiff {(g, n)} S = insert (g, n) S := by
          ext q; simp only [Finset.mem_symmDiff, Finset.mem_singleton, Finset.mem_insert]
          constructor
          · rintro (⟨rfl, _⟩ | ⟨hq, _⟩)
            · left; rfl
            · right; exact hq
          · rintro (rfl | hq)
            · left; exact ⟨rfl, hmem⟩
            · right; exact ⟨hq, fun h => hmem (h ▸ hq)⟩
        rw [show DpAll = insert (g, n) S from hsd, Finset.sum_insert hmem]

/-- Any finite sign character `signChar A` pulled back along `rootRecover` factors into a
finite product over `Dp` and a finite product over `Dr`. -/
lemma signChar_rootRecover_linear {k : ℕ} (hk : 2 ≤ k) (A : Finset (Coord k)) :
    ∃ (Dp : Finset (FreeGen k × ℕ+)) (Dr : Finset (RootRetained hk)),
      ∀ (p : FreeGen k → ℕ+ → Sign) (r : RootRetained hk → Sign),
        signChar A (rootRecover hk p r) =
          (∏ q ∈ Dp, signVal (p q.1 q.2)) * (∏ u ∈ Dr, signVal (r u)) := by
  classical
  choose Dpc Drc hc using fun c => rootRecover_finite_linear hk c
  refine ⟨finsetSymmDiff A Dpc, finsetSymmDiff A Drc, fun p r => ?_⟩
  unfold signChar
  rw [← signVal_sum, ← signVal_sum, ← signVal_sum, ← signVal_add]
  congr 1
  calc ∑ c ∈ A, rootRecover hk p r c
      = ∑ c ∈ A, ((∑ q ∈ Dpc c, p q.1 q.2) + (∑ u ∈ Drc c, r u)) :=
        Finset.sum_congr rfl fun c _ => hc c p r
    _ = (∑ c ∈ A, ∑ q ∈ Dpc c, p q.1 q.2) + (∑ c ∈ A, ∑ u ∈ Drc c, r u) :=
        Finset.sum_add_distrib
    _ = (∑ q ∈ finsetSymmDiff A Dpc, p q.1 q.2) + (∑ u ∈ finsetSymmDiff A Drc, r u) := by
        rw [sum_sign_finsetSymmDiff, sum_sign_finsetSymmDiff]

/-! ### Part 2: Fair Coin Integrals & Finite Fourier Uniqueness on `I → Sign` -/

lemma integral_fairCoin_signVal : ∫ s : Sign, signVal s ∂fairCoin = 0 := by
  unfold fairCoin
  have hne : (2⁻¹ : ℝ≥0∞) ≠ ⊤ := ENNReal.inv_ne_top.mpr (by norm_num)
  have h0 : Integrable signVal ((2⁻¹ : ℝ≥0∞) • Measure.dirac (0 : Sign)) :=
    (integrable_dirac (by simp)).smul_measure hne
  have h1 : Integrable signVal ((2⁻¹ : ℝ≥0∞) • Measure.dirac (1 : Sign)) :=
    (integrable_dirac (by simp)).smul_measure hne
  rw [integral_add_measure h0 h1, integral_smul_measure, integral_smul_measure,
    integral_dirac, integral_dirac]
  simp [signVal_zero, signVal_one]

lemma integral_fairProd_prod_signVal {I : Type*} (S : Finset I) :
    ∫ r : I → Sign, (∏ i ∈ S, signVal (r i)) ∂(fairProd I) = if S = ∅ then 1 else 0 := by
  by_cases hS : S = ∅
  · subst hS; simp
  · simp only [hS, ↓reduceIte]
    unfold fairProd
    have hne : S.Nonempty := Finset.ne_empty_iff_nonempty.mp hS
    have hmap : Measure.map (Finset.restrict S) (Measure.infinitePi (μ := fun _ : I => fairCoin)) =
        Measure.pi (fun _ : S => fairCoin) :=
      Measure.infinitePi_map_restrict (μ := fun _ : I => fairCoin)
    have hmeas : Measurable (fun y : (i : S) → Sign => ∏ i : S, signVal (y i)) :=
      measurable_of_countable _
    have hrewrite : (fun r : I → Sign => ∏ i ∈ S, signVal (r i)) =
        fun r => (fun y : (i : S) → Sign => ∏ i : S, signVal (y i)) (Finset.restrict S r) := by
      funext r
      simp only [Finset.restrict_def]
      exact (Finset.prod_coe_sort S (fun i => signVal (r i))).symm
    have him := integral_map (μ := Measure.infinitePi (μ := fun _ : I => fairCoin))
      (φ := Finset.restrict S) (f := fun y : (i : S) → Sign => ∏ i : S, signVal (y i))
      (Finset.measurable_restrict S).aemeasurable hmeas.aestronglyMeasurable
    rw [hmap] at him
    rw [hrewrite, ← him, MeasureTheory.integral_fintype_prod_eq_prod]
    rcases hne with ⟨i0, hi0⟩
    exact Finset.prod_eq_zero (Finset.mem_univ ⟨i0, hi0⟩) integral_fairCoin_signVal

/-- Pointwise finite Fourier inversion identity on `Finset I`. -/
lemma fourier_indicator_eq {I : Type*} [DecidableEq I] (F : Finset I) (v x : I → Sign) :
    ((2 : ℝ) ^ F.card)⁻¹ * ∑ A ∈ F.powerset, (∏ i ∈ A, signVal (v i)) * (∏ i ∈ A, signVal (x i)) =
      if ∀ i ∈ F, x i = v i then 1 else 0 := by
  have hprod : ∏ i ∈ F, (1 + signVal (v i) * signVal (x i)) =
      ∑ A ∈ F.powerset, (∏ i ∈ A, signVal (v i)) * (∏ i ∈ A, signVal (x i)) := by
    rw [Finset.prod_one_add]
    refine Finset.sum_congr rfl fun A _ => ?_
    rw [Finset.prod_mul_distrib]
  rw [← hprod]
  by_cases h : ∀ i ∈ F, x i = v i
  · split_ifs
    have hterm : ∀ i ∈ F, 1 + signVal (v i) * signVal (x i) = 2 := by
      intro i hi
      rw [h i hi, ← sq, signVal_sq]
      norm_num
    rw [Finset.prod_congr rfl hterm, Finset.prod_const]
    have hne2 : (2 : ℝ) ^ F.card ≠ 0 := by positivity
    exact inv_mul_cancel₀ hne2
  · split_ifs
    push Not at h
    rcases h with ⟨i0, hi0, hne⟩
    have hzero : 1 + signVal (v i0) * signVal (x i0) = 0 := by
      rcases sign_cases (v i0) with hv | hv <;> rcases sign_cases (x i0) with hx | hx
      · exact absurd (hx.trans hv.symm) hne
      · rw [hv, hx, signVal_zero, signVal_one]; norm_num
      · rw [hv, hx, signVal_zero, signVal_one]; norm_num
      · exact absurd (hx.trans hv.symm) hne
    rw [Finset.prod_eq_zero hi0 hzero, mul_zero]

lemma integrable_finset_sum_real {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) (f : ι → α → ℝ) (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun x => ∑ i ∈ s, f i x) μ := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

lemma integral_finset_sum_real {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) (f : ι → α → ℝ) (hf : ∀ i ∈ s, Integrable (f i) μ) :
    ∫ x, (∑ i ∈ s, f i x) ∂μ = ∑ i ∈ s, ∫ x, f i x ∂μ := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    rw [integral_add (hf a (Finset.mem_insert_self a s))
        (integrable_finset_sum_real s f fun i hi => hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi => hf i (Finset.mem_insert_of_mem hi)]

/-- **Fourier uniqueness on `I → Sign`** (`Countable I`): two Borel probability measures with
equal character integrals `∫ ∏ i ∈ A, signVal (x i)` for all finite `A : Finset I` are equal. -/
theorem measure_eq_of_signChar_eq {I : Type*} [Countable I]
    {μ₁ μ₂ : Measure (I → Sign)} [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]
    (h : ∀ A : Finset I,
      ∫ x, (∏ i ∈ A, signVal (x i)) ∂μ₁ = ∫ x, (∏ i ∈ A, signVal (x i)) ∂μ₂) :
    μ₁ = μ₂ := by
  classical
  -- First show `μ₁` and `μ₂` agree on every finite cylinder `{x | ∀ i ∈ F, x i = v i}`.
  have hpoint : ∀ (F : Finset I) (v : I → Sign),
      μ₁ {x | ∀ i ∈ F, x i = v i} = μ₂ {x | ∀ i ∈ F, x i = v i} := by
    intro F v
    have hmeas_set : MeasurableSet {x : I → Sign | ∀ i ∈ F, x i = v i} := by
      have : {x : I → Sign | ∀ i ∈ F, x i = v i} = ⋂ i ∈ F, (fun x : I → Sign => x i) ⁻¹' {v i} := by
        ext x; simp
      rw [this]
      exact Finset.measurableSet_biInter F fun i _ =>
        (measurable_pi_apply i) (MeasurableSet.singleton _)
    have hreal : μ₁.real {x | ∀ i ∈ F, x i = v i} = μ₂.real {x | ∀ i ∈ F, x i = v i} := by
      have hint_eq : ∀ (μ : Measure (I → Sign)) [IsProbabilityMeasure μ],
          μ.real {x | ∀ i ∈ F, x i = v i} =
          ((2 : ℝ) ^ F.card)⁻¹ * ∑ A ∈ F.powerset,
            (∏ i ∈ A, signVal (v i)) * ∫ x, (∏ i ∈ A, signVal (x i)) ∂μ := by
        intro μ _
        have h1 : μ.real {x | ∀ i ∈ F, x i = v i} =
            ∫ x, (if ∀ i ∈ F, x i = v i then (1 : ℝ) else 0) ∂μ := by
          have hind : (fun x : I → Sign => if ∀ i ∈ F, x i = v i then (1 : ℝ) else 0) =
              Set.indicator {x | ∀ i ∈ F, x i = v i} (fun _ => (1 : ℝ)) := by
            funext x; simp [Set.indicator]
          rw [hind, integral_indicator_const _ hmeas_set, smul_eq_mul, mul_one]
        rw [h1]
        simp_rw [← fourier_indicator_eq F v]
        rw [integral_const_mul, integral_finset_sum_real]
        · congr 1
          refine Finset.sum_congr rfl fun A _ => integral_const_mul _ _
        · intro A _
          refine Integrable.of_bound ?_ 1 (ae_of_all _ fun x => ?_)
          · refine Measurable.aestronglyMeasurable ?_
            exact Measurable.mul measurable_const
              (Finset.measurable_prod A fun i _ =>
                (measurable_of_countable signVal).comp (measurable_pi_apply i))
          · rw [Real.norm_eq_abs, abs_mul, Finset.abs_prod, Finset.abs_prod]
            simp [abs_signVal]
      rw [hint_eq μ₁, hint_eq μ₂]
      congr 1
      refine Finset.sum_congr rfl fun A _ => by rw [h A]
    have h1 := measureReal_def (μ := μ₁) (s := {x | ∀ i ∈ F, x i = v i})
    have h2 := measureReal_def (μ := μ₂) (s := {x | ∀ i ∈ F, x i = v i})
    have hfin1 : μ₁ {x | ∀ i ∈ F, x i = v i} ≠ ⊤ := measure_ne_top _ _
    have hfin2 : μ₂ {x | ∀ i ∈ F, x i = v i} ≠ ⊤ := measure_ne_top _ _
    rw [← ENNReal.toReal_eq_toReal_iff' hfin1 hfin2]
    exact hreal
  -- Now agree on every `Measure.map (Finset.restrict F)` because `F → Sign` is finite!
  have hpi : ∀ (F : Finset I) (S : Finset I → Set (I → Sign)), True := fun _ _ => trivial
  -- Use `Measure.ext_of_generateFrom_of_iUnion` on the π-system of finite cylinders `Set.pi (F : Set I) s`.
  have hcyl : ∀ (F : Finset I) (s : I → Set Sign),
      μ₁ (Set.pi (F : Set I) s) = μ₂ (Set.pi (F : Set I) s) := by
    intro F s
    -- Decompose `Set.pi F s` as a finite disjoint union over `v : F → Sign` with `∀ i : F, v i ∈ s i`.
    let vals : Finset ((i : F) → Sign) := Finset.univ.filter (fun v => ∀ i : F, v i ∈ s i)
    let cyl (v : (i : F) → Sign) : Set (I → Sign) :=
      {x | ∀ i ∈ F, x i = if hi : i ∈ F then v ⟨i, hi⟩ else 0}
    have hunion : Set.pi (F : Set I) s = ⋃ v ∈ vals, cyl v := by
      ext x
      simp only [Set.mem_pi, Finset.mem_coe, Set.mem_iUnion, vals, Finset.mem_filter,
        Finset.mem_univ, true_and, cyl, Set.mem_ofPred_eq]
      constructor
      · intro hx
        refine ⟨fun i => x i.1, fun i => hx i.1 i.2, fun i hi => by simp [hi]⟩
      · rintro ⟨v, hv, hxv⟩ i hi
        have hxi := hxv i hi
        simp only [hi, ↓reduceDIte] at hxi
        rw [hxi]
        exact hv ⟨i, hi⟩
    have hdisj : Set.PairwiseDisjoint (vals : Set ((i : F) → Sign)) cyl := by
      intro v₁ _ v₂ _ hne
      rw [Function.onFun, Set.disjoint_left]
      intro x hx₁ hx₂
      apply hne
      funext ⟨i, hi⟩
      have h1 := hx₁ i hi; have h2 := hx₂ i hi
      simp only [hi, ↓reduceDIte] at h1 h2
      exact h1.symm.trans h2
    have hmeas_cyl : ∀ v, MeasurableSet (cyl v) := by
      intro v
      have : cyl v = ⋂ i ∈ F, (fun x : I → Sign => x i) ⁻¹' {if hi : i ∈ F then v ⟨i, hi⟩ else 0} := by
        ext x; simp [cyl]
      rw [this]
      exact Finset.measurableSet_biInter F fun i _ =>
        (measurable_pi_apply i) (MeasurableSet.singleton _)
    rw [hunion, measure_biUnion_finset hdisj (fun v _ => hmeas_cyl v),
      measure_biUnion_finset hdisj (fun v _ => hmeas_cyl v)]
    refine Finset.sum_congr rfl fun v _ => ?_
    exact hpoint F (fun i => if hi : i ∈ F then v ⟨i, hi⟩ else 0)
  -- Finite cylinders `Set.pi (F : Set I) s` form a π-system generating `MeasurableSpace.pi`.
  let C : Set (Set (I → Sign)) :=
    {A | ∃ (F : Finset I) (s : I → Set Sign), A = Set.pi (F : Set I) s}
  have hgen : (inferInstance : MeasurableSpace (I → Sign)) = MeasurableSpace.generateFrom C := by
    apply le_antisymm
    · rw [MeasurableSpace.pi_eq_generateFrom_projections]
      refine MeasurableSpace.generateFrom_le ?_
      rintro A ⟨i, s, _, rfl⟩
      refine MeasurableSpace.measurableSet_generateFrom ⟨{i}, fun j => if j = i then s else Set.univ, ?_⟩
      ext x; simp
    · refine MeasurableSpace.generateFrom_le ?_
      rintro A ⟨F, s, rfl⟩
      exact MeasurableSet.pi F.countable_toSet fun i _ => MeasurableSet.of_discrete
  have hpiSys : IsPiSystem C := by
    rintro A₁ ⟨F₁, s₁, rfl⟩ A₂ ⟨F₂, s₂, rfl⟩ _
    refine ⟨F₁ ∪ F₂, fun i => (if i ∈ F₁ then s₁ i else Set.univ) ∩ (if i ∈ F₂ then s₂ i else Set.univ), ?_⟩
    ext x
    simp only [Set.mem_inter_iff, Set.mem_pi, Finset.mem_coe, Finset.mem_union]
    constructor
    · rintro ⟨h1, h2⟩ i (hi | hi)
      · exact ⟨by simp [hi, h1 i hi], by split_ifs with h <;> [exact h2 i h; trivial]⟩
      · exact ⟨by split_ifs with h <;> [exact h1 i h; trivial], by simp [hi, h2 i hi]⟩
    · intro h
      refine ⟨fun i hi => ?_, fun i hi => ?_⟩
      · have := (h i (Or.inl hi)).1; simpa [hi] using this
      · have := (h i (Or.inr hi)).2; simpa [hi] using this
  refine Measure.ext_of_generateFrom_of_iUnion C (fun _ : ℕ => Set.univ) hgen hpiSys
    (Set.iUnion_const _) (fun _ => ⟨∅, fun _ => Set.univ, by simp⟩) (fun _ => measure_ne_top _ _) ?_
  rintro A ⟨F, s, rfl⟩
  exact hcyl F s

/-! ### Part 3: Equation (1) — Exact Character Integral Formula for `μ_k` -/

lemma integral_mu_signChar_eq {k : ℕ} (hk : 2 ≤ k) (A : Finset (Coord k)) :
    ∫ x, signChar A x ∂(mu hk) =
      if h : ∃ D : Finset (FreeGen k × ℕ+),
          A = parityBoundary (D.image (fun q => (q.1, (q.2 : ℤ))))
      then
        ∫ p, (∏ q ∈ Classical.choose h, signVal (p q.1 q.2)) ∂(parityLaw k)
      else 0 := by
  classical
  -- Pull back along `rootRecover hk` and apply Fubini!
  rcases signChar_rootRecover_linear hk A with ⟨Dp, Dr, hlin⟩
  have hmeas_char : Measurable (signChar A) :=
    Finset.measurable_prod A fun c _ => (measurable_of_countable signVal).comp (measurable_pi_apply c)
  have hpull : ∫ x, signChar A x ∂(mu hk) =
      ∫ pr, signChar A (rootRecover hk pr.1 pr.2) ∂((parityLaw k).prod (fairProd (RootRetained hk))) := by
    unfold mu
    exact integral_map (measurable_rootRecover hk).aemeasurable hmeas_char.aestronglyMeasurable
  rw [hpull]
  simp_rw [hlin]
  rw [MeasureTheory.integral_prod_mul
      (f := fun p : FreeGen k → ℕ+ → Sign => ∏ q ∈ Dp, signVal (p q.1 q.2))
      (g := fun r : RootRetained hk → Sign => ∏ u ∈ Dr, signVal (r u)),
    integral_fairProd_prod_signVal]
  by_cases hDr : Dr = ∅
  · -- When `Dr = ∅`, `A = parityBoundary Dp`!
    simp only [hDr, ↓reduceIte, mul_one]
    have hAeq : A = parityBoundary (Dp.image (fun q => (q.1, (q.2 : ℤ)))) := by
      -- Compare `signChar A x` and `signChar (parityBoundary Dp') x` for all `x`!
      set Dp' := Dp.image (fun q : FreeGen k × ℕ+ => (q.1, (q.2 : ℤ)))
      have hchar_eq : ∀ x : SignSpace k, signChar A x = signChar (parityBoundary Dp') x := by
        intro x
        rw [← prod_signVal_parity_eq_signChar]
        have h1 := hlin (rootSplit hk x).1 (rootSplit hk x).2
        rw [rootRecover_rootSplit hk x, hDr, Finset.prod_empty, mul_one] at h1
        rw [h1]
        symm
        rw [Finset.prod_image]
        · rfl
        · rintro ⟨g₁, n₁⟩ _ ⟨g₂, n₂⟩ _ hq
          simp only [Prod.mk.injEq] at hq
          exact Prod.ext hq.1 (PNat.eq (Int.ofNat.inj hq.2))
      -- If `A ≠ parityBoundary Dp'`, evaluate at an indicator `x` supported on a single coordinate in `symmDiff`!
      ext c
      by_contra hiff
      have hmem_sd : (c ∈ A ∧ c ∉ parityBoundary Dp') ∨ (c ∉ A ∧ c ∈ parityBoundary Dp') := by
        tauto
      let xc : SignSpace k := fun c' => if c' = c then 1 else 0
      have hval : ∀ S : Finset (Coord k), signChar S xc = if c ∈ S then -1 else 1 := by
        intro S
        unfold signChar
        by_cases hc : c ∈ S
        · simp only [hc, ↓reduceIte]
          rw [Finset.prod_eq_single c]
          · simp [xc, signVal_one]
          · intro d _ hdc; simp [xc, hdc, signVal_zero]
          · intro hnot; exact absurd hc hnot
        · simp only [hc, ↓reduceIte]
          refine Finset.prod_eq_one fun d hd => ?_
          have hdc : d ≠ c := fun h => hc (h ▸ hd)
          simp [xc, hdc, signVal_zero]
      have hceq := hchar_eq xc
      rw [hval A, hval (parityBoundary Dp')] at hceq
      rcases hmem_sd with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp [h1, h2] at hceq <;> norm_num at hceq
    have hex : ∃ D : Finset (FreeGen k × ℕ+),
        A = parityBoundary (D.image (fun q => (q.1, (q.2 : ℤ)))) := ⟨Dp, hAeq⟩
    simp only [hex, ↓reduceDIte]
    -- By Lemma 2 (`parityBoundary_injective`), `Classical.choose hex = Dp`!
    have hD_eq : Classical.choose hex = Dp := by
      have hinj_img : (Classical.choose hex).image (fun q : FreeGen k × ℕ+ => (q.1, (q.2 : ℤ))) =
          Dp.image (fun q : FreeGen k × ℕ+ => (q.1, (q.2 : ℤ))) :=
        parityBoundary_injective hk ((Classical.choose_spec hex).symm.trans hAeq)
      ext q
      have hm := Finset.ext_iff.mp hinj_img (q.1, (q.2 : ℤ))
      simp only [Finset.mem_image, Prod.mk.injEq] at hm
      constructor
      · intro hq
        rcases hm.mp ⟨q, hq, rfl, rfl⟩ with ⟨q', hq', hg, hn⟩
        have : q' = q := Prod.ext hg (PNat.eq (Int.ofNat.inj hn))
        rwa [← this]
      · intro hq
        rcases hm.mpr ⟨q, hq, rfl, rfl⟩ with ⟨q', hq', hg, hn⟩
        have : q' = q := Prod.ext hg (PNat.eq (Int.ofNat.inj hn))
        rwa [← this]
    rw [hD_eq]
  · -- When `Dr ≠ ∅`, integral is `0`, and `A` cannot equal `parityBoundary D` for any `D ⊂ G × ℕ+`!
    simp only [hDr, ↓reduceIte, mul_zero]
    have hnot : ¬ ∃ D : Finset (FreeGen k × ℕ+),
        A = parityBoundary (D.image (fun q => (q.1, (q.2 : ℤ)))) := by
      rintro ⟨D, hAD⟩
      rcases Finset.ne_empty_iff_nonempty.mp hDr with ⟨u0, hu0⟩
      let r0 : RootRetained hk → Sign := fun u => if u = u0 then 1 else 0
      have h1 := hlin (fun _ _ => 0) r0
      -- LHS: since `A = parityBoundary D'`, `signChar A (rootRecover 0 r0) = ∏ q ∈ D, signVal (0) = 1`!
      have hlhs : signChar A (rootRecover hk (fun _ _ => 0) r0) = 1 := by
        rw [hAD, ← prod_signVal_parity_eq_signChar, Finset.prod_image]
        · refine Finset.prod_eq_one fun q _ => ?_
          have hp := congrFun (congrFun (parityMap_rootRecover hk (fun _ _ => 0) r0) q.1) q.2
          change parity q.1 (q.2 : ℤ) (rootRecover hk (fun _ _ => 0) r0) = 0 at hp
          rw [hp, signVal_zero]
        · rintro ⟨g₁, n₁⟩ _ ⟨g₂, n₂⟩ _ hq
          simp only [Prod.mk.injEq] at hq
          exact Prod.ext hq.1 (PNat.eq (Int.ofNat.inj hq.2))
      -- RHS: `1 * (-1) = -1`!
      have hrhs : (∏ q ∈ Dp, signVal (0 : Sign)) * (∏ u ∈ Dr, signVal (r0 u)) = -1 := by
        have h1' : (∏ q ∈ Dp, signVal (0 : Sign)) = 1 := by simp [signVal_zero]
        have h2' : (∏ u ∈ Dr, signVal (r0 u)) = -1 := by
          rw [Finset.prod_eq_single u0]
          · simp [r0, signVal_one]
          · intro u _ hu; simp [r0, hu, signVal_zero]
          · intro hno; exact absurd hu0 hno
        rw [h1', h2', one_mul]
      rw [hlhs, hrhs] at h1
      norm_num at h1
    simp [hnot]

/-- Explicit **Equation (1)** when `A = parityBoundary D` for `D ⊂ F_k × ℕ_+`. -/
theorem eq1_integral_signChar_boundary {k : ℕ} (hk : 2 ≤ k) (D : Finset (FreeGen k × ℕ+)) :
    ∫ x, signChar (parityBoundary (D.image (fun q => (q.1, (q.2 : ℤ))))) x ∂(mu hk) =
      ∫ p, (∏ q ∈ D, signVal (p q.1 q.2)) ∂(parityLaw k) := by
  classical
  rw [integral_mu_signChar_eq hk]
  have hex : ∃ D' : Finset (FreeGen k × ℕ+),
      parityBoundary (D.image (fun q => (q.1, (q.2 : ℤ)))) =
        parityBoundary (D'.image (fun q => (q.1, (q.2 : ℤ)))) := ⟨D, rfl⟩
  simp only [hex, ↓reduceDIte]
  have hD_eq : Classical.choose hex = D := by
    have hinj_img := parityBoundary_injective hk (Classical.choose_spec hex).symm
    ext q
    have hm := Finset.ext_iff.mp hinj_img (q.1, (q.2 : ℤ))
    simp only [Finset.mem_image, Prod.mk.injEq] at hm
    constructor
    · intro hq
      rcases hm.mp ⟨q, hq, rfl, rfl⟩ with ⟨q', hq', hg, hn⟩
      exact (Prod.ext hg (PNat.eq (Int.ofNat.inj hn))) ▸ hq'
    · intro hq
      rcases hm.mpr ⟨q, hq, rfl, rfl⟩ with ⟨q', hq', hg, hn⟩
      exact (Prod.ext hg (PNat.eq (Int.ofNat.inj hn))) ▸ hq'
  rw [hD_eq]

/-- Explicit **Equation (1)** when `A` is not the boundary of any finite positive-index `D`. -/
theorem eq1_integral_signChar_other {k : ℕ} (hk : 2 ≤ k) (A : Finset (Coord k))
    (h : ¬ ∃ D : Finset (FreeGen k × ℕ+),
      A = parityBoundary (D.image (fun q => (q.1, (q.2 : ℤ))))) :
    ∫ x, signChar A x ∂(mu hk) = 0 := by
  rw [integral_mu_signChar_eq hk]
  simp [h]

/-! ### Part 4: G-Invariance of `μ_k` -/

lemma measurable_shiftAct {k : ℕ} (a : FreeGen k) : Measurable (shiftAct a) :=
  Measurable.of_eval fun c => measurable_pi_apply (c.1, a⁻¹ * c.2)

/-- Left translation of `Coord k` by `a`: `(i, g) ↦ (i, a * g)`. -/
def translateCoord {k : ℕ} (a : FreeGen k) (c : Coord k) : Coord k := (c.1, a * c.2)

lemma signChar_shiftAct {k : ℕ} (a : FreeGen k) (A : Finset (Coord k)) (x : SignSpace k) :
    signChar A (shiftAct a x) = signChar (A.image (translateCoord a⁻¹)) x := by
  unfold signChar shiftAct translateCoord
  rw [Finset.prod_image]
  rintro ⟨i₁, g₁⟩ _ ⟨i₂, g₂⟩ _ h
  simp only [Prod.mk.injEq] at h
  exact Prod.ext h.1 (mul_left_cancel h.2)

lemma parityBoundary_translate {k : ℕ} (a : FreeGen k) (D : Finset (FreeGen k × ℤ)) :
    (parityBoundary D).image (translateCoord a) =
      parityBoundary (D.image (fun p => (a * p.1, p.2))) := by
  have hinj_p : Function.Injective (fun p : FreeGen k × ℤ => (a * p.1, p.2)) := by
    rintro ⟨g₁, n₁⟩ ⟨g₂, n₂⟩ h
    simp only [Prod.mk.injEq] at h
    exact Prod.ext (mul_left_cancel h.1) h.2
  have hmem_pair : ∀ (p : FreeGen k × ℤ) (c : Coord k),
      translateCoord a c ∈ pairCoords (a * p.1, p.2) ↔ c ∈ pairCoords p := by
    rintro ⟨g, n⟩ ⟨ic, gc⟩
    simp only [translateCoord, pairCoords, Finset.mem_image, Finset.mem_univ, true_and,
      Prod.mk.injEq]
    constructor
    · rintro ⟨i, hi1, hi2⟩
      exact ⟨i, hi1, mul_left_cancel (by rwa [← mul_assoc])⟩
    · rintro ⟨i, hi1, hi2⟩
      exact ⟨i, hi1, by rw [mul_assoc, hi2]⟩
  ext c
  constructor
  · intro hc
    rcases Finset.mem_image.mp hc with ⟨c₀, hc₀, rfl⟩
    unfold parityBoundary at hc₀ ⊢
    rw [Finset.mem_filter] at hc₀ ⊢
    refine ⟨?_, ?_⟩
    · rcases Finset.mem_biUnion.mp hc₀.1 with ⟨p, hp, hcp⟩
      exact Finset.mem_biUnion.mpr ⟨(a * p.1, p.2), Finset.mem_image.mpr ⟨p, hp, rfl⟩,
        (hmem_pair p c₀).mpr hcp⟩
    · have hcard : ((D.image (fun p => (a * p.1, p.2))).filter
          (fun q => translateCoord a c₀ ∈ pairCoords q)).card =
          (D.filter (fun p => c₀ ∈ pairCoords p)).card := by
        rw [Finset.filter_image, Finset.card_image_of_injective _ hinj_p]
        congr 1; ext p; simp [hmem_pair p c₀]
      rw [hcard]; exact hc₀.2
  · intro hc
    set c₀ : Coord k := translateCoord a⁻¹ c
    have hc_eq : c = translateCoord a c₀ := by
      unfold c₀ translateCoord; ext <;> simp
    rw [hc_eq] at hc ⊢
    refine Finset.mem_image.mpr ⟨c₀, ?_, rfl⟩
    unfold parityBoundary at hc ⊢
    rw [Finset.mem_filter] at hc ⊢
    refine ⟨?_, ?_⟩
    · rcases Finset.mem_biUnion.mp hc.1 with ⟨q, hq, hcq⟩
      rcases Finset.mem_image.mp hq with ⟨p, hp, rfl⟩
      exact Finset.mem_biUnion.mpr ⟨p, hp, (hmem_pair p c₀).mp hcq⟩
    · have hcard : ((D.image (fun p => (a * p.1, p.2))).filter
          (fun q => translateCoord a c₀ ∈ pairCoords q)).card =
          (D.filter (fun p => c₀ ∈ pairCoords p)).card := by
        rw [Finset.filter_image, Finset.card_image_of_injective _ hinj_p]
        congr 1; ext p; simp [hmem_pair p c₀]
      rw [← hcard]; exact hc.2

/-- Left translation of `parityLaw k` by `a ∈ F_k` preserves `parityLaw k`. -/
lemma measurePreserving_parityLaw_shift {k : ℕ} (a : FreeGen k) :
    MeasurePreserving (fun (p : FreeGen k → ℕ+ → Sign) (g : FreeGen k) => p (a⁻¹ * g))
      (parityLaw k) (parityLaw k) := by
  let e : FreeGen k ≃ FreeGen k := Equiv.mulLeft a⁻¹
  have hmap := Measure.infinitePi_map_piCongrLeft (μ := fun _ : FreeGen k => singleCenterLaw) e
  have hcomp : (MeasurableEquiv.piCongrLeft (fun _ : FreeGen k => ℕ+ → Sign) e) =
      ⟨⟨fun p g => p (a * g), fun p g => p (a⁻¹ * g),
        fun p => by funext g; simp, fun p => by funext g; simp⟩,
        Measurable.of_eval fun g => measurable_pi_apply (a * g),
        Measurable.of_eval fun g => measurable_pi_apply (a⁻¹ * g)⟩ := by
    ext p g
    simp [MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft, e]
  -- Simpler: directly use `Measure.infinitePi_map_piCongrLeft` on `Equiv.mulLeft a`!
  let e' : FreeGen k ≃ FreeGen k := Equiv.mulLeft a
  have hmap' := Measure.infinitePi_map_piCongrLeft (μ := fun _ : FreeGen k => singleCenterLaw) e'
  refine ⟨Measurable.of_eval fun g => measurable_pi_apply (a⁻¹ * g), ?_⟩
  have hfun : (fun (p : FreeGen k → ℕ+ → Sign) (g : FreeGen k) => p (a⁻¹ * g)) =
      (MeasurableEquiv.piCongrLeft (fun _ : FreeGen k => ℕ+ → Sign) e') := by
    funext p g
    simp [MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft, e']
  rw [hfun]
  exact hmap'

/-- **G-invariance of `μ_k`**: the left action `shiftAct` preserves `mu hk`. -/
theorem measurePreserving_shiftAct {k : ℕ} (hk : 2 ≤ k) (a : FreeGen k) :
    MeasurePreserving (shiftAct a) (mu hk) (mu hk) := by
  classical
  refine ⟨measurable_shiftAct a, ?_⟩
  have : IsProbabilityMeasure (Measure.map (shiftAct a) (mu hk)) := by
    constructor
    rw [Measure.map_apply (measurable_shiftAct a) MeasurableSet.univ, Set.preimage_univ, measure_univ]
  apply measure_eq_of_signChar_eq
  intro A
  change ∫ x, signChar A x ∂Measure.map (shiftAct a) (mu hk) = ∫ x, signChar A x ∂mu hk
  have hmeas_char : Measurable (signChar A) :=
    Finset.measurable_prod A fun c _ => (measurable_of_countable signVal).comp (measurable_pi_apply c)
  rw [integral_map (measurable_shiftAct a).aemeasurable hmeas_char.aestronglyMeasurable]
  simp_rw [signChar_shiftAct]
  -- Compare `∫ signChar (A.image (translateCoord a⁻¹)) ∂mu` and `∫ signChar A ∂mu` via Eq. (1)!
  by_cases hex : ∃ D : Finset (FreeGen k × ℕ+),
      A = parityBoundary (D.image (fun q => (q.1, (q.2 : ℤ))))
  · rcases hex with ⟨D, rfl⟩
    let D' := D.image (fun q => (a⁻¹ * q.1, q.2))
    have htrans : (parityBoundary (D.image (fun q => (q.1, (q.2 : ℤ))))).image (translateCoord a⁻¹) =
        parityBoundary (D'.image (fun q => (q.1, (q.2 : ℤ)))) := by
      rw [parityBoundary_translate]
      congr 1
      ext p
      simp only [Finset.mem_image, D', Prod.exists]
      exact ⟨fun ⟨_, _, ⟨g, n, hgn, h1⟩, h2⟩ => ⟨a⁻¹ * g, n, ⟨g, n, hgn, rfl⟩, by
          rcases Prod.mk.inj h1 with ⟨rfl, rfl⟩; exact h2⟩,
        fun ⟨_, _, ⟨g, n, hgn, h1⟩, h2⟩ => ⟨g, (n : ℤ), ⟨g, n, hgn, rfl⟩, by
          rcases Prod.mk.inj h1 with ⟨rfl, rfl⟩; exact h2⟩⟩
    rw [htrans, eq1_integral_signChar_boundary hk D', eq1_integral_signChar_boundary hk D]
    have hmp := measurePreserving_parityLaw_shift (k := k) a
    have hmeas_p : Measurable (fun p : FreeGen k → ℕ+ → Sign => ∏ q ∈ D, signVal (p q.1 q.2)) :=
      Finset.measurable_prod D fun q _ =>
        (measurable_of_countable signVal).comp
          ((measurable_pi_apply q.2).comp (measurable_pi_apply q.1))
    have him := integral_map (μ := parityLaw k)
      (φ := fun (p : FreeGen k → ℕ+ → Sign) (g : FreeGen k) => p (a⁻¹ * g))
      (f := fun p : FreeGen k → ℕ+ → Sign => ∏ q ∈ D, signVal (p q.1 q.2))
      hmp.measurable.aemeasurable hmeas_p.aestronglyMeasurable
    rw [hmp.map_eq] at him
    rw [him]
    congr 1
    funext p
    rw [Finset.prod_image]
    rintro ⟨g₁, n₁⟩ _ ⟨g₂, n₂⟩ _ hq
    simp only [Prod.mk.injEq] at hq
    exact Prod.ext (mul_left_cancel hq.1) hq.2
  · have hnot' : ¬ ∃ D' : Finset (FreeGen k × ℕ+),
        A.image (translateCoord a⁻¹) = parityBoundary (D'.image (fun q => (q.1, (q.2 : ℤ)))) := by
      rintro ⟨D', hD'⟩
      apply hex
      refine ⟨D'.image (fun q => (a * q.1, q.2)), ?_⟩
      have h1 : (A.image (translateCoord a⁻¹)).image (translateCoord a) = A := by
        ext c
        simp only [Finset.mem_image, translateCoord]
        constructor
        · rintro ⟨_, ⟨c₀, hc₀, rfl⟩, rfl⟩; simpa using hc₀
        · intro hc; exact ⟨(c.1, a⁻¹ * c.2), ⟨c, hc, rfl⟩, by simp⟩
      rw [← h1, hD', parityBoundary_translate]
      congr 1
      ext p
      simp only [Finset.mem_image, Prod.exists]
      exact ⟨fun ⟨_, _, ⟨g, n, hgn, h2⟩, h3⟩ => ⟨a * g, n, ⟨g, n, hgn, rfl⟩, by
          rcases Prod.mk.inj h2 with ⟨rfl, rfl⟩; exact h3⟩,
        fun ⟨_, _, ⟨g, n, hgn, h2⟩, h3⟩ => ⟨g, (n : ℤ), ⟨g, n, hgn, rfl⟩, by
          rcases Prod.mk.inj h2 with ⟨rfl, rfl⟩; exact h3⟩⟩
    rw [eq1_integral_signChar_other hk _ hnot', eq1_integral_signChar_other hk _ hex]

/-- `shiftAct` is a measure-preserving action of `FreeGen k` on `(SignSpace k, mu hk)`. -/
theorem isMeasurePreservingAction_shiftAct {k : ℕ} (hk : 2 ≤ k) :
    IsMeasurePreservingAction (shiftAct (k := k)) (mu hk) :=
  ⟨shiftAct_one, shiftAct_mul, measurePreserving_shiftAct hk⟩

/-! ### Part 5: Exact Block Moment Formula for `parityLaw k` -/

lemma integral_constSignLaw_prod {I : Type*} (S : Finset I) :
    ∫ w : I → Sign, (∏ i ∈ S, signVal (w i)) ∂(constSignLaw I) =
      if Even S.card then 1 else 0 := by
  unfold constSignLaw
  have hmeas : Measurable (fun w : I → Sign => ∏ i ∈ S, signVal (w i)) :=
    Finset.measurable_prod S fun i _ => (measurable_of_countable signVal).comp (measurable_pi_apply i)
  have hbdd : ∀ w : I → Sign, ‖∏ i ∈ S, signVal (w i)‖ ≤ (1 : ℝ) := fun w => by
    rw [Real.norm_eq_abs, Finset.abs_prod]; simp [abs_signVal]
  have hne : (2⁻¹ : ℝ≥0∞) ≠ ⊤ := ENNReal.inv_ne_top.mpr (by norm_num)
  have hint0 : Integrable (fun w : I → Sign => ∏ i ∈ S, signVal (w i))
      ((2⁻¹ : ℝ≥0∞) • Measure.dirac (fun _ : I => (0 : Sign))) :=
    (Integrable.of_bound hmeas.aestronglyMeasurable 1 (ae_of_all _ hbdd)).smul_measure hne
  have hint1 : Integrable (fun w : I → Sign => ∏ i ∈ S, signVal (w i))
      ((2⁻¹ : ℝ≥0∞) • Measure.dirac (fun _ : I => (1 : Sign))) :=
    (Integrable.of_bound hmeas.aestronglyMeasurable 1 (ae_of_all _ hbdd)).smul_measure hne
  rw [integral_add_measure hint0 hint1, integral_smul_measure, integral_smul_measure,
    integral_dirac' _ _ hmeas.stronglyMeasurable, integral_dirac' _ _ hmeas.stronglyMeasurable]
  simp only [signVal_zero, signVal_one, Finset.prod_const_one, Finset.prod_const,
    ENNReal.toReal_inv, ENNReal.toReal_ofNat, smul_eq_mul]
  by_cases he : Even S.card
  · simp only [he, ↓reduceIte, he.neg_one_pow]; norm_num
  · simp only [he, ↓reduceIte, (Nat.not_even_iff_odd.mp he).neg_one_pow]; norm_num

lemma integral_blockLaw_prod (j : ℕ+) (S : Finset (BlockIdx j)) :
    ∫ w : BlockIdx j → Sign, (∏ b ∈ S, signVal (w b)) ∂(blockLaw j) =
      if S = ∅ then 1 else if Even S.card then ((j : ℝ) + 1)⁻¹ else 0 := by
  unfold blockLaw
  have hmeas : Measurable (fun w : BlockIdx j → Sign => ∏ b ∈ S, signVal (w b)) :=
    Finset.measurable_prod S fun b _ => (measurable_of_countable signVal).comp (measurable_pi_apply b)
  have hbdd : ∀ w : BlockIdx j → Sign, ‖∏ b ∈ S, signVal (w b)‖ ≤ (1 : ℝ) := fun w => by
    rw [Real.norm_eq_abs, Finset.abs_prod]; simp [abs_signVal]
  have hint1 : Integrable (fun w : BlockIdx j → Sign => ∏ b ∈ S, signVal (w b)) (constSignLaw (BlockIdx j)) :=
    Integrable.of_bound hmeas.aestronglyMeasurable 1 (ae_of_all _ hbdd)
  have hint2 : Integrable (fun w : BlockIdx j → Sign => ∏ b ∈ S, signVal (w b)) (fairProd (BlockIdx j)) :=
    Integrable.of_bound hmeas.aestronglyMeasurable 1 (ae_of_all _ hbdd)
  have hne1 : (((j : ℕ) + 1 : ℝ≥0∞)⁻¹) ≠ ⊤ := by simp
  have hne2 : (((j : ℕ) : ℝ≥0∞) / ((j : ℕ) + 1 : ℝ≥0∞)) ≠ ⊤ :=
    ENNReal.div_ne_top (by simp) (by positivity)
  rw [integral_add_measure (hint1.smul_measure hne1) (hint2.smul_measure hne2),
    integral_smul_measure, integral_smul_measure, integral_constSignLaw_prod, integral_fairProd_prod_signVal]
  by_cases hS : S = ∅
  · subst hS
    simp only [↓reduceIte, Finset.card_empty, Even.zero, smul_eq_mul, mul_one]
    rw [ENNReal.toReal_inv, ENNReal.toReal_div, ENNReal.toReal_add (by simp) (by simp),
      ENNReal.toReal_natCast, ENNReal.toReal_one]
    have hpos : ((j : ℕ) : ℝ) + 1 ≠ 0 := by positivity
    field_simp
    ring
  · simp only [hS, ↓reduceIte, smul_eq_mul, mul_zero, add_zero]
    rw [ENNReal.toReal_inv, ENNReal.toReal_add (by simp) (by simp),
      ENNReal.toReal_natCast, ENNReal.toReal_one]
    split_ifs <;> ring

/-- Exact factorization of `∫ ∏ n ∈ S, signVal (p n) ∂singleCenterLaw` across blocks `j = blockOf n`. -/
lemma integral_singleCenterLaw_prod (S : Finset ℕ+) :
    ∫ p : ℕ+ → Sign, (∏ n ∈ S, signVal (p n)) ∂singleCenterLaw =
      ∏ j ∈ S.image blockOf,
        let Sj : Finset (BlockIdx j) :=
          (S.filter (fun n => blockOf n = j)).attach.image
            (fun ⟨n, hn⟩ => ⟨n, by
              have hmem := (Finset.mem_filter.mp hn).2
              rw [← hmem]; exact ⟨blockEnd_pred_lt n, blockOf_le n⟩⟩)
        if Even Sj.card then ((j : ℝ) + 1)⁻¹ else 0 := by
  unfold singleCenterLaw
  have hmeas : Measurable (fun p : ℕ+ → Sign => ∏ n ∈ S, signVal (p n)) :=
    Finset.measurable_prod S fun n _ => (measurable_of_countable signVal).comp (measurable_pi_apply n)
  rw [integral_map measurable_assembleBlocks.aemeasurable hmeas.aestronglyMeasurable]
  set J := S.image blockOf
  let G (j : ℕ+) (w : BlockIdx j → Sign) : ℝ :=
    ∏ b ∈ (S.filter (fun n => blockOf n = j)).attach.image
      (fun ⟨n, hn⟩ => (⟨n, by
        have hmem := (Finset.mem_filter.mp hn).2
        rw [← hmem]; exact ⟨blockEnd_pred_lt n, blockOf_le n⟩⟩ : BlockIdx j)), signVal (w b)
  have hrew : ∀ f : (j : ℕ+) → BlockIdx j → Sign,
      (∏ n ∈ S, signVal (assembleBlocks f n)) = ∏ j ∈ J, G j (f j) := by
    intro f
    rw [← Finset.prod_fiberwise_of_maps_to (g := blockOf) (t := J)
      (fun n hn => Finset.mem_image_of_mem _ hn)]
    refine Finset.prod_congr rfl fun j _ => ?_
    dsimp [G]
    rw [Finset.prod_image]
    · rw [← Finset.prod_attach (S.filter (fun n => blockOf n = j))]
      refine Finset.prod_congr rfl fun ⟨n, hn⟩ _ => ?_
      dsimp [assembleBlocks]
      have hbn : blockOf n = j := (Finset.mem_filter.mp hn).2
      have haux : ∀ (j' : ℕ+) (h : j' = j) (h1 : blockEnd ((j' : ℕ) - 1) < (n : ℕ))
          (h2 : (n : ℕ) ≤ blockEnd (j' : ℕ)) (h1' : blockEnd ((j : ℕ) - 1) < (n : ℕ))
          (h2' : (n : ℕ) ≤ blockEnd (j : ℕ)),
          f j' ⟨n, h1, h2⟩ = f j ⟨n, h1', h2'⟩ := by
        rintro _ rfl _ _ _ _; rfl
      have h1' : blockEnd ((j : ℕ) - 1) < (n : ℕ) := by rw [← hbn]; exact blockEnd_pred_lt n
      have h2' : (n : ℕ) ≤ blockEnd (j : ℕ) := by rw [← hbn]; exact blockOf_le n
      rw [haux (blockOf n) hbn (blockEnd_pred_lt n) (blockOf_le n) h1' h2']
    · rintro ⟨a, ha⟩ _ ⟨b, hb⟩ _ hab
      have hval : a = b := congrArg Subtype.val hab
      exact Subtype.ext hval
  simp_rw [hrew]
  have hmap : Measure.map (Finset.restrict J) (Measure.infinitePi blockLaw) =
      Measure.pi (fun j : J => blockLaw j.1) :=
    Measure.infinitePi_map_restrict (μ := blockLaw)
  have hmeasG : Measurable (fun y : (j : J) → BlockIdx j.1 → Sign => ∏ j : J, G j.1 (y j)) :=
    Finset.measurable_prod Finset.univ fun j _ =>
      (Finset.measurable_prod _ fun b _ =>
        (measurable_of_countable signVal).comp (measurable_pi_apply b)).comp (measurable_pi_apply j)
  have hcomp : (fun f : (j : ℕ+) → BlockIdx j → Sign => ∏ j ∈ J, G j (f j)) =
      fun f => (fun y : (j : J) → BlockIdx j.1 → Sign => ∏ j : J, G j.1 (y j)) (Finset.restrict J f) := by
    funext f
    simp only [Finset.restrict_def]
    exact (Finset.prod_coe_sort J (fun j => G j (f j))).symm
  have him := integral_map (μ := Measure.infinitePi blockLaw) (φ := Finset.restrict J)
    (f := fun y : (j : J) → BlockIdx j.1 → Sign => ∏ j : J, G j.1 (y j))
    (Finset.measurable_restrict J).aemeasurable hmeasG.aestronglyMeasurable
  rw [hmap] at him
  rw [hcomp, ← him, MeasureTheory.integral_fintype_prod_eq_prod, ← Finset.prod_coe_sort J]
  refine Finset.prod_congr rfl fun ⟨j, hj⟩ _ => ?_
  dsimp [G]
  rw [integral_blockLaw_prod]
  have hne : ((S.filter (fun n => blockOf n = j)).attach.image
      (fun ⟨n, hn⟩ => (⟨n, by
        have hmem := (Finset.mem_filter.mp hn).2
        rw [← hmem]; exact ⟨blockEnd_pred_lt n, blockOf_le n⟩⟩ : BlockIdx j))).Nonempty := by
    rcases Finset.mem_image.mp hj with ⟨n, hn, rfl⟩
    refine ⟨_, Finset.mem_image.mpr ⟨⟨n, Finset.mem_filter.mpr ⟨hn, rfl⟩⟩, Finset.mem_attach _ _, rfl⟩⟩
  split_ifs with hemp <;> first | exact absurd hemp (Finset.ne_empty_iff_nonempty.mpr hne) | rfl

/-- Exact factorization of `∫ ∏ q ∈ D, signVal (p q.1 q.2) ∂(parityLaw k)` across centers `g ∈ F_k`. -/
theorem integral_parityLaw_prod {k : ℕ} (D : Finset (FreeGen k × ℕ+)) :
    ∫ p, (∏ q ∈ D, signVal (p q.1 q.2)) ∂(parityLaw k) =
      ∏ g ∈ D.image Prod.fst,
        ∫ s, (∏ n ∈ (D.filter (fun q => q.1 = g)).image Prod.snd, signVal (s n)) ∂singleCenterLaw := by
  set C := D.image Prod.fst
  let H (g : FreeGen k) (s : ℕ+ → Sign) : ℝ :=
    ∏ n ∈ (D.filter (fun q => q.1 = g)).image Prod.snd, signVal (s n)
  have hrew : ∀ p : FreeGen k → ℕ+ → Sign,
      (∏ q ∈ D, signVal (p q.1 q.2)) = ∏ g ∈ C, H g (p g) := by
    intro p
    rw [← Finset.prod_fiberwise_of_maps_to (g := Prod.fst) (t := C)
      (fun q hq => Finset.mem_image_of_mem _ hq)]
    refine Finset.prod_congr rfl fun g _ => ?_
    dsimp [H]
    rw [Finset.prod_image]
    · refine Finset.prod_congr rfl fun q hq => ?_
      rw [(Finset.mem_filter.mp hq).2]
    · intro q₁ hq₁ q₂ hq₂ h2
      exact Prod.ext ((Finset.mem_filter.mp hq₁).2.trans (Finset.mem_filter.mp hq₂).2.symm) h2
  simp_rw [hrew]
  unfold parityLaw
  have hmap : Measure.map (Finset.restrict C) (Measure.infinitePi (μ := fun _ : FreeGen k => singleCenterLaw)) =
      Measure.pi (fun _ : C => singleCenterLaw) :=
    Measure.infinitePi_map_restrict (μ := fun _ : FreeGen k => singleCenterLaw)
  have hmeasH : Measurable (fun y : (g : C) → ℕ+ → Sign => ∏ g : C, H g.1 (y g)) :=
    Finset.measurable_prod Finset.univ fun g _ =>
      (Finset.measurable_prod _ fun n _ =>
        (measurable_of_countable signVal).comp (measurable_pi_apply n)).comp (measurable_pi_apply g)
  have hcomp : (fun p : FreeGen k → ℕ+ → Sign => ∏ g ∈ C, H g (p g)) =
      fun p => (fun y : (g : C) → ℕ+ → Sign => ∏ g : C, H g.1 (y g)) (Finset.restrict C p) := by
    funext p
    simp only [Finset.restrict_def]
    exact (Finset.prod_coe_sort C (fun g => H g (p g))).symm
  have him := integral_map (μ := Measure.infinitePi (μ := fun _ : FreeGen k => singleCenterLaw))
    (φ := Finset.restrict C) (f := fun y : (g : C) → ℕ+ → Sign => ∏ g : C, H g.1 (y g))
    (Finset.measurable_restrict C).aemeasurable hmeasH.aestronglyMeasurable
  rw [hmap] at him
  rw [hcomp, ← him, MeasureTheory.integral_fintype_prod_eq_prod, ← Finset.prod_coe_sort C]

/-! ### Part 6: Theorem 1(3) — Almost-Sure Oscillation of Full Ordinary Averages -/

/-- The coordinate sign function `f_i(x) = signVal (x (i, 1_G)) ∈ {-1, 1}`. -/
def oscSignFn {k : ℕ} (i : Fin k) (x : SignSpace k) : ℝ :=
  signVal (x (i, 1))

lemma measurable_oscSignFn {k : ℕ} (i : Fin k) : Measurable (oscSignFn i) :=
  (measurable_of_countable signVal).comp (measurable_pi_apply (i, (1 : FreeGen k)))

lemma oscSignFn_mem_pm_one {k : ℕ} (i : Fin k) (x : SignSpace k) :
    oscSignFn i x = 1 ∨ oscSignFn i x = -1 :=
  signVal_mem_pm_one _

lemma prod_oscSignFn_eq_parity {k : ℕ} (n : ℕ) (x : SignSpace k) :
    (∏ i : Fin k, oscSignFn i ((genShift i)^[n] x)) = signVal (parity 1 (n : ℤ) x) := by
  unfold oscSignFn parity
  rw [signVal_sum]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [genShift_iterate_apply, mul_one, one_mul, zpow_natCast]

/-- Harmonic tail sum diverges in `ℝ≥0∞`: `∑' m : ℕ, (2 * (m + 2) : ℝ≥0∞)⁻¹ = ∞`. -/
lemma tsum_half_inv_add_two_eq_top :
    (∑' m : ℕ, ((2 * (m + 2) : ℕ) : ℝ≥0∞)⁻¹) = ∞ := by
  by_contra hne
  have hsum : Summable (fun m : ℕ => ((2 * (m + 2) : ℕ) : ℝ)⁻¹) := by
    have h1 := ENNReal.summable_toReal hne
    refine h1.congr fun m => ?_
    rw [ENNReal.toReal_inv, ENNReal.toReal_natCast]
  have hsum2 : Summable (fun m : ℕ => ((m + 2 : ℕ) : ℝ)⁻¹) := by
    have := hsum.mul_left (2 : ℝ)
    refine this.congr fun m => ?_
    push_cast; field_simp
  have hharm : Summable (fun n : ℕ => (n : ℝ)⁻¹) :=
    (summable_nat_add_iff 2).mp (hsum2.congr fun m => by push_cast; ring)
  exact Real.not_summable_natCast_inv hharm

/-- **Theorem 1(3) (almost-sure oscillation)**: for `f_i(x) = signVal (x (i, 1_G)) ∈ {-1, 1}`,
`limsup_N A_N = 1` and `liminf_N A_N = -1` almost surely under `mu hk`. -/
theorem theorem1_part3_oscillation {k : ℕ} (hk : 2 ≤ k) :
    (∀ i : Fin k, Measurable (oscSignFn i)) ∧
    (∀ i : Fin k, ∀ x : SignSpace k, oscSignFn i x = 1 ∨ oscSignFn i x = -1) ∧
    (∀ᵐ x ∂(mu hk),
      limsup (fun N : ℕ => ordinaryAvgReal genShift N oscSignFn x) atTop = 1) ∧
    (∀ᵐ x ∂(mu hk),
      liminf (fun N : ℕ => ordinaryAvgReal genShift N oscSignFn x) atTop = -1) := by
  refine ⟨measurable_oscSignFn, oscSignFn_mem_pm_one, ?_⟩
  -- Pull back to the block space `Ω_blk := (j : ℕ+) → BlockIdx j → Sign` with `μ_blk := infinitePi blockLaw`!
  let Ω_blk := (j : ℕ+) → BlockIdx j → Sign
  let μ_blk : Measure Ω_blk := Measure.infinitePi blockLaw
  have hmeas_sp : Measurable (fun x : SignSpace k => splitBlocks (parityMap x 1)) :=
    measurable_splitBlocks.comp (Measurable.of_eval fun n => measurable_parity 1 (n : ℤ))
  have hmap_parity : Measure.map (fun x : SignSpace k => splitBlocks (parityMap x 1)) (mu hk) = μ_blk := by
    unfold mu
    rw [Measure.map_map hmeas_sp (measurable_rootRecover hk)]
    have hcomp : (fun x : SignSpace k => splitBlocks (parityMap x 1)) ∘
        (fun pr : (FreeGen k → ℕ+ → Sign) × (RootRetained hk → Sign) => rootRecover hk pr.1 pr.2) =
        (splitBlocks ∘ fun p : FreeGen k → ℕ+ → Sign => p 1) ∘ Prod.fst := by
      funext pr
      simp only [Function.comp_apply, parityMap_rootRecover]
    rw [hcomp, ← Measure.map_map (measurable_splitBlocks.comp (measurable_pi_apply (1 : FreeGen k))) measurable_fst,
      Measure.map_fst_prod, measure_univ, one_smul]
    have h1 : Measure.map (fun p : FreeGen k → ℕ+ → Sign => p 1) (parityLaw k) = singleCenterLaw := by
      unfold parityLaw
      exact Measure.infinitePi_map_eval (μ := fun _ : FreeGen k => singleCenterLaw) (i := (1 : FreeGen k))
    rw [← Measure.map_map measurable_splitBlocks (measurable_pi_apply (1 : FreeGen k)), h1]
    unfold singleCenterLaw
    rw [Measure.map_map measurable_splitBlocks measurable_assembleBlocks]
    simp only [show splitBlocks ∘ assembleBlocks = id from funext splitBlocks_assembleBlocks,
      Measure.map_id]
    rfl
  -- Helper: for target sign `s₀ ∈ {0, 1}`, infinitely many blocks `j ≥ 1` are constant `s₀` a.s. under `μ_blk`.
  have hio_blk : ∀ s₀ : Sign, ∀ᵐ f ∂μ_blk,
      ∃ᶠ m : ℕ in atTop, f ⟨m + 1, Nat.succ_pos m⟩ = fun _ => s₀ := by
    intro s₀
    let idx (m : ℕ) : ℕ+ := ⟨m + 1, Nat.succ_pos m⟩
    have hidx_inj : Function.Injective idx := fun a b h => by
      have hv : (idx a : ℕ) = (idx b : ℕ) := congrArg PNat.val h
      dsimp [idx] at hv; omega
    let E : ℕ → Set Ω_blk := fun m => {f | f (idx m) = fun _ => s₀}
    have hEm : ∀ m, MeasurableSet (E m) := fun m =>
      (measurable_pi_apply (idx m)) (MeasurableSet.singleton _)
    have hind : iIndepSet E μ_blk := by
      rw [ProbabilityTheory.iIndepSet_iff_meas_biInter hEm]
      intro s
      have heval : ∀ m : ℕ, μ_blk (E m) = blockLaw (idx m) {fun _ => s₀} := by
        intro m
        have hmap_j := Measure.infinitePi_map_eval (μ := blockLaw) (i := idx m)
        rw [← hmap_j, Measure.map_apply (measurable_pi_apply (idx m)) (MeasurableSet.singleton _)]
        rfl
      have hinter : (⋂ m ∈ s, E m) =
          Set.pi ((s.image idx : Finset ℕ+) : Set ℕ+) (fun j => ({fun _ => s₀} : Set (BlockIdx j → Sign))) := by
        ext f
        simp only [Set.mem_iInter, E, Set.mem_ofPred_eq]
        constructor
        · intro hf j hj
          rcases Finset.mem_image.mp (Finset.mem_coe.mp hj) with ⟨m, hm, rfl⟩
          exact hf m hm
        · intro hf m hm
          exact hf (idx m) (Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨m, hm, rfl⟩))
      rw [hinter, Measure.infinitePi_pi (μ := blockLaw) (fun j _ => MeasurableSet.singleton _),
        Finset.prod_image (fun a _ b _ h => hidx_inj h)]
      exact Finset.prod_congr rfl fun m _ => (heval m).symm
    have hge : ∀ m : ℕ, ((2 * (m + 2) : ℕ) : ℝ≥0∞)⁻¹ ≤ μ_blk (E m) := by
      intro m
      have heval : μ_blk (E m) = blockLaw (idx m) {fun _ => s₀} := by
        have hmap_j := Measure.infinitePi_map_eval (μ := blockLaw) (i := idx m)
        rw [← hmap_j, Measure.map_apply (measurable_pi_apply (idx m)) (MeasurableSet.singleton _)]
        rfl
      rw [heval]
      unfold blockLaw constSignLaw
      simp only [FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      refine le_trans ?_ le_self_add
      have hdirac : (2⁻¹ : ℝ≥0∞) ≤
          (2⁻¹ : ℝ≥0∞) * Measure.dirac (fun _ : BlockIdx ⟨m + 1, Nat.succ_pos m⟩ => (0 : Sign)) {fun _ => s₀} +
          (2⁻¹ : ℝ≥0∞) * Measure.dirac (fun _ : BlockIdx ⟨m + 1, Nat.succ_pos m⟩ => (1 : Sign)) {fun _ => s₀} := by
        rcases sign_cases s₀ with rfl | rfl
        · rw [Measure.dirac_apply_of_mem (Set.mem_singleton _), mul_one]; exact le_self_add
        · rw [Measure.dirac_apply_of_mem (Set.mem_singleton _), mul_one]; exact le_add_self
      calc ((2 * (m + 2) : ℕ) : ℝ≥0∞)⁻¹
          = (((m + 1 : ℕ) + 1 : ℝ≥0∞)⁻¹) * (2⁻¹ : ℝ≥0∞) := by
            rw [← ENNReal.mul_inv (Or.inl (by positivity)) (Or.inl (by simp))]
            congr 1; push_cast; ring
        _ ≤ (((m + 1 : ℕ) + 1 : ℝ≥0∞)⁻¹) * _ := mul_le_mul' le_rfl hdirac
    have htsum : (∑' m, μ_blk (E m)) = ∞ :=
      eq_top_iff.mpr (tsum_half_inv_add_two_eq_top ▸ tsum_le_tsum hge)
    have hlim1 : μ_blk (limsup E atTop) = 1 :=
      ProbabilityTheory.measure_limsup_eq_one hEm hind htsum
    have hmeas_ls : MeasurableSet (limsup E atTop) := by
      rw [Filter.limsup_eq_iInf_iSup_of_nat]
      exact MeasurableSet.iInter fun n => MeasurableSet.iUnion fun m =>
        MeasurableSet.iUnion fun _ => hEm m
    have hae : ∀ᵐ f ∂μ_blk, f ∈ limsup E atTop := by
      rw [ae_iff]
      change μ_blk (limsup E atTop)ᶜ = 0
      rw [measure_compl hmeas_ls (measure_ne_top _ _), measure_univ, hlim1, tsub_self]
    filter_upwards [hae] with f hf
    simpa [Filter.mem_limsup_iff_frequently_mem, E] using hf
  -- Push `hio_blk` back to `mu hk` via `hmap_parity`!
  have hio_x : ∀ s₀ : Sign, ∀ᵐ x ∂(mu hk),
      ∃ᶠ j : ℕ in atTop, 1 ≤ j ∧ ∀ n : ℕ, blockEnd (j - 1) < n → n ≤ blockEnd j →
        parity 1 (n : ℤ) x = s₀ := by
    intro s₀
    have hae := ae_of_ae_map hmeas_sp.aemeasurable (hmap_parity.symm ▸ hio_blk s₀)
    filter_upwards [hae] with x hx
    rw [Filter.frequently_atTop] at hx ⊢
    intro N
    rcases hx N with ⟨m, hm, hfm⟩
    refine ⟨m + 1, by omega, by omega, fun n h1 h2 => ?_⟩
    have hn_pos : 0 < n := lt_of_le_of_lt (Nat.zero_le _) h1
    have hval := congrFun hfm ⟨⟨n, hn_pos⟩, by simpa using h1, by simpa using h2⟩
    simpa [splitBlocks, parityMap] using hval
  -- Deterministic bound on `ordinaryAvgReal`!
  have hbound : ∀ (x : SignSpace k) (N : ℕ), 1 ≤ N →
      -1 ≤ ordinaryAvgReal genShift N oscSignFn x ∧ ordinaryAvgReal genShift N oscSignFn x ≤ 1 := by
    intro x N hN
    unfold ordinaryAvgReal
    have hNpos : (0 : ℝ) < N := by positivity
    have hcard : (Finset.Icc 1 N).card = N := by simp
    have hle : ∑ n ∈ Finset.Icc 1 N, ∏ i : Fin k, oscSignFn i ((genShift i)^[n] x) ≤ (N : ℝ) := by
      calc ∑ n ∈ Finset.Icc 1 N, ∏ i : Fin k, oscSignFn i ((genShift i)^[n] x)
          ≤ ∑ _n ∈ Finset.Icc 1 N, (1 : ℝ) := Finset.sum_le_sum fun n _ => by
            rw [prod_oscSignFn_eq_parity]
            rcases signVal_mem_pm_one (parity 1 (n : ℤ) x) with h | h <;> linarith
        _ = (N : ℝ) := by simp [hcard]
    have hge : -(N : ℝ) ≤ ∑ n ∈ Finset.Icc 1 N, ∏ i : Fin k, oscSignFn i ((genShift i)^[n] x) := by
      calc -(N : ℝ) = ∑ _n ∈ Finset.Icc 1 N, (-1 : ℝ) := by simp [hcard]
        _ ≤ ∑ n ∈ Finset.Icc 1 N, ∏ i : Fin k, oscSignFn i ((genShift i)^[n] x) :=
            Finset.sum_le_sum fun n _ => by
              rw [prod_oscSignFn_eq_parity]
              rcases signVal_mem_pm_one (parity 1 (n : ℤ) x) with h | h <;> linarith
    constructor
    · rw [le_inv_mul_iff₀ hNpos]; linarith
    · rw [inv_mul_le_iff₀ hNpos]; linarith
  -- Quantitative bound at block endpoint `N = blockEnd j` when block `j` is constant `s₀`:
  have hratio : ∀ j : ℕ, 2 ≤ j → (blockEnd (j - 1) : ℝ) / (blockEnd j : ℝ) ≤ 1 / (j : ℝ) := by
    intro j hj
    have hj0 : j ≠ 0 := by omega
    have hj1 : j - 1 ≠ 0 := by omega
    simp only [blockEnd, hj0, hj1, ↓reduceIte]
    have hfac : j.factorial = j * (j - 1).factorial := by
      cases j with
      | zero => omega
      | succ m => simp [Nat.factorial_succ]
    have hpos : (0 : ℝ) < ((j - 1).factorial : ℝ) := by positivity
    have hjpos : (0 : ℝ) < (j : ℝ) := by positivity
    rw [hfac]
    push_cast
    rw [mul_pow, div_le_div_iff₀ (by positivity) hjpos]
    have hj2 : (j : ℝ) ≤ (j : ℝ) ^ 3 := by
      have hj1' : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast (by omega : 1 ≤ j)
      have hsq : (1 : ℝ) ≤ (j : ℝ) ^ 2 := by nlinarith
      nlinarith [show (j : ℝ) ^ 3 = (j : ℝ) * (j : ℝ) ^ 2 by ring]
    nlinarith [pow_pos hpos 3]
  constructor
  · -- Part (a): `limsup A_N = 1` a.s.
    filter_upwards [hio_x 0] with x hx
    have hbdd_up : IsBoundedUnder (· ≤ ·) atTop (fun N => ordinaryAvgReal genShift N oscSignFn x) :=
      ⟨1, eventually_atTop.mpr ⟨1, fun N hN => (hbound x N hN).2⟩⟩
    have hbdd_lo : IsCoboundedUnder (· ≤ ·) atTop (fun N => ordinaryAvgReal genShift N oscSignFn x) :=
      ⟨-1, fun a ha => by
        rcases (eventually_atTop.mp ha) with ⟨M, hM⟩
        exact le_trans (hbound x (max M 1) (le_max_right _ _)).1 (hM _ (le_max_left _ _))⟩
    apply le_antisymm
    · exact limsup_le_of_le hbdd_lo (eventually_atTop.mpr ⟨1, fun N hN => (hbound x N hN).2⟩)
    · apply le_of_forall_pos_le_add
      intro ε hε
      suffices h1 : 1 - ε ≤ limsup (fun N : ℕ => ordinaryAvgReal genShift N oscSignFn x) atTop by linarith
      apply le_limsup_of_frequently_le ?_ hbdd_up
      rw [Filter.frequently_atTop] at hx ⊢
      intro M
      obtain ⟨K, hK⟩ := exists_nat_gt (2 / ε)
      rcases hx (max (max M K) 2) with ⟨j, hjge, _, hjconst⟩
      have hj2 : 2 ≤ j := le_trans (le_max_right _ _) hjge
      have hjM : M ≤ j := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hjge
      have hjK : K ≤ j := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hjge
      refine ⟨blockEnd j, le_trans hjM (le_blockEnd j), ?_⟩
      -- Compute `ordinaryAvgReal` at `blockEnd j`!
      set N := blockEnd j
      set Nprev := blockEnd (j - 1)
      have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast blockEnd_pos (by omega)
      have hle_prev : Nprev ≤ N := blockEnd_strictMono.monotone (by omega)
      have hsplit : Finset.Icc 1 N = Finset.Icc 1 Nprev ∪ Finset.Ioc Nprev N := by
        ext n; simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_Ioc]; omega
      have hdisj : Disjoint (Finset.Icc 1 Nprev) (Finset.Ioc Nprev N) :=
        Finset.disjoint_left.mpr fun n h1 h2 => by simp at h1 h2; omega
      have hsum_ge : (N : ℝ) - 2 * (Nprev : ℝ) ≤
          ∑ n ∈ Finset.Icc 1 N, ∏ i : Fin k, oscSignFn i ((genShift i)^[n] x) := by
        rw [hsplit, Finset.sum_union hdisj]
        have h1 : -(Nprev : ℝ) ≤ ∑ n ∈ Finset.Icc 1 Nprev, ∏ i : Fin k, oscSignFn i ((genShift i)^[n] x) := by
          calc -(Nprev : ℝ) = ∑ _n ∈ Finset.Icc 1 Nprev, (-1 : ℝ) := by simp
            _ ≤ _ := Finset.sum_le_sum fun n _ => by
              rw [prod_oscSignFn_eq_parity]
              rcases signVal_mem_pm_one _ with h | h <;> linarith
        have h2 : ((N - Nprev : ℕ) : ℝ) = ∑ n ∈ Finset.Ioc Nprev N, ∏ i : Fin k, oscSignFn i ((genShift i)^[n] x) := by
          have hconst : ∀ n ∈ Finset.Ioc Nprev N, (∏ i : Fin k, oscSignFn i ((genShift i)^[n] x)) = 1 := by
            intro n hn
            rw [Finset.mem_Ioc] at hn
            rw [prod_oscSignFn_eq_parity, hjconst n hn.1 hn.2, signVal_zero]
          rw [Finset.sum_congr rfl hconst, Finset.sum_const, Nat.card_Ioc, nsmul_eq_mul, mul_one]
        have hsub : ((N - Nprev : ℕ) : ℝ) = (N : ℝ) - (Nprev : ℝ) := Nat.cast_sub hle_prev
        linarith
      have havg : 1 - 2 * ((Nprev : ℝ) / (N : ℝ)) ≤ ordinaryAvgReal genShift N oscSignFn x := by
        unfold ordinaryAvgReal
        have : (N : ℝ)⁻¹ * ((N : ℝ) - 2 * (Nprev : ℝ)) = 1 - 2 * ((Nprev : ℝ) / (N : ℝ)) := by
          field_simp
        rw [← this]
        exact mul_le_mul_of_nonneg_left hsum_ge (by positivity)
      have hrat := hratio j hj2
      have h2j : 2 * (1 / (j : ℝ)) < ε := by
        have hjpos : (0 : ℝ) < (j : ℝ) := by positivity
        have hKlt : 2 / ε < (j : ℝ) := lt_of_lt_of_le hK (by exact_mod_cast hjK)
        rw [div_lt_iff₀ hε] at hKlt
        rw [mul_one_div, div_lt_iff₀ hjpos]
        linarith
      linarith
  · -- Part (b): `liminf A_N = -1` a.s.
    filter_upwards [hio_x 1] with x hx
    have hbdd_lo : IsBoundedUnder (· ≥ ·) atTop (fun N => ordinaryAvgReal genShift N oscSignFn x) :=
      ⟨-1, eventually_atTop.mpr ⟨1, fun N hN => (hbound x N hN).1⟩⟩
    have hbdd_up : IsCoboundedUnder (· ≥ ·) atTop (fun N => ordinaryAvgReal genShift N oscSignFn x) :=
      ⟨1, fun a ha => by
        rcases (eventually_atTop.mp ha) with ⟨M, hM⟩
        exact le_trans (hM _ (le_max_left _ _)) (hbound x (max M 1) (le_max_right _ _)).2⟩
    apply le_antisymm
    · apply le_of_forall_pos_le_add
      intro ε hε
      apply liminf_le_of_frequently_le ?_ hbdd_lo
      rw [Filter.frequently_atTop] at hx ⊢
      intro M
      obtain ⟨K, hK⟩ := exists_nat_gt (2 / ε)
      rcases hx (max (max M K) 2) with ⟨j, hjge, _, hjconst⟩
      have hj2 : 2 ≤ j := le_trans (le_max_right _ _) hjge
      have hjM : M ≤ j := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hjge
      have hjK : K ≤ j := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hjge
      refine ⟨blockEnd j, le_trans hjM (le_blockEnd j), ?_⟩
      set N := blockEnd j
      set Nprev := blockEnd (j - 1)
      have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast blockEnd_pos (by omega)
      have hle_prev : Nprev ≤ N := blockEnd_strictMono.monotone (by omega)
      have hsplit : Finset.Icc 1 N = Finset.Icc 1 Nprev ∪ Finset.Ioc Nprev N := by
        ext n; simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_Ioc]; omega
      have hdisj : Disjoint (Finset.Icc 1 Nprev) (Finset.Ioc Nprev N) :=
        Finset.disjoint_left.mpr fun n h1 h2 => by simp at h1 h2; omega
      have hsum_le : ∑ n ∈ Finset.Icc 1 N, ∏ i : Fin k, oscSignFn i ((genShift i)^[n] x) ≤
          2 * (Nprev : ℝ) - (N : ℝ) := by
        rw [hsplit, Finset.sum_union hdisj]
        have h1 : ∑ n ∈ Finset.Icc 1 Nprev, ∏ i : Fin k, oscSignFn i ((genShift i)^[n] x) ≤ (Nprev : ℝ) := by
          calc _ ≤ ∑ _n ∈ Finset.Icc 1 Nprev, (1 : ℝ) := Finset.sum_le_sum fun n _ => by
                rw [prod_oscSignFn_eq_parity]
                rcases signVal_mem_pm_one _ with h | h <;> linarith
            _ = (Nprev : ℝ) := by simp
        have h2 : ∑ n ∈ Finset.Ioc Nprev N, ∏ i : Fin k, oscSignFn i ((genShift i)^[n] x) =
            -((N - Nprev : ℕ) : ℝ) := by
          have hconst : ∀ n ∈ Finset.Ioc Nprev N, (∏ i : Fin k, oscSignFn i ((genShift i)^[n] x)) = -1 := by
            intro n hn
            rw [Finset.mem_Ioc] at hn
            rw [prod_oscSignFn_eq_parity, hjconst n hn.1 hn.2, signVal_one]
          rw [Finset.sum_congr rfl hconst, Finset.sum_const, Nat.card_Ioc, nsmul_eq_mul]
          ring
        have hsub : ((N - Nprev : ℕ) : ℝ) = (N : ℝ) - (Nprev : ℝ) := Nat.cast_sub hle_prev
        linarith
      have havg : ordinaryAvgReal genShift N oscSignFn x ≤ -1 + 2 * ((Nprev : ℝ) / (N : ℝ)) := by
        unfold ordinaryAvgReal
        have : (N : ℝ)⁻¹ * (2 * (Nprev : ℝ) - (N : ℝ)) = -1 + 2 * ((Nprev : ℝ) / (N : ℝ)) := by
          field_simp; ring
        rw [← this]
        exact mul_le_mul_of_nonneg_left hsum_le (by positivity)
      have hrat := hratio j hj2
      have h2j : 2 * (1 / (j : ℝ)) < ε := by
        have hjpos : (0 : ℝ) < (j : ℝ) := by positivity
        have hKlt : 2 / ε < (j : ℝ) := lt_of_lt_of_le hK (by exact_mod_cast hjK)
        rw [div_lt_iff₀ hε] at hKlt
        rw [mul_one_div, div_lt_iff₀ hjpos]
        linarith
      linarith
    · exact le_liminf_of_le hbdd_up (eventually_atTop.mpr ⟨1, fun N hN => (hbound x N hN).1⟩)

end FreeGroupErgodic
