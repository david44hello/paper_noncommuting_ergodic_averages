-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FreeGroupErgodic.Defs

/-!
# Lemma 2 — Incidence-Forest Odd-Multiplicity Boundary

Proves Lemma 2: for every `k ≥ 2` and every finite nonempty set
`D : Finset (FreeGen k × ℤ)`, the odd-multiplicity boundary `parityBoundary D` is nonempty
(indeed, some coordinate occurs in exactly one pair of `D`), and therefore
`x ↦ ∏ p ∈ D, signVal (parity p.1 p.2 x)` is a nonconstant character of `SignSpace k`.
Applying this to symmetric differences gives uniqueness of representing sets `D`.
-/

@[expose] public section

open scoped BigOperators

namespace FreeGroupErgodic

/-- A power `(gen i)^d` with `d ≠ 0` has a nonempty reduced word whose letters all have color `i`. -/
lemma zpow_gen_toWord_spec {k : ℕ} (i : Fin k) {d : ℤ} (hd : d ≠ 0) :
    ((gen i) ^ d).toWord ≠ [] ∧ ∀ p ∈ ((gen i) ^ d).toWord, p.1 = i := by
  have hpow : ∀ e : ℤ, ∃ R : List (Fin k × Bool),
      FreeGroup.mk R = (gen i) ^ e ∧ FreeGroup.IsReduced R ∧
      (∀ p ∈ R, p.1 = i) ∧ (e ≠ 0 → R ≠ []) := by
    intro e
    cases e with
    | ofNat m =>
      refine ⟨List.replicate m (i, true), mk_replicate_true i m,
        List.isChain_replicate_of_rel _ (by simp), ?_, ?_⟩
      · intro p hp; rw [List.mem_replicate] at hp; simp [hp.2]
      · intro hm
        have hm0 : m ≠ 0 := by intro h; subst h; exact hm rfl
        simp [hm0]
    | negSucc m =>
      refine ⟨List.replicate (m + 1) (i, false), mk_replicate_false i m,
        List.isChain_replicate_of_rel _ (by simp), ?_, ?_⟩
      · intro p hp; rw [List.mem_replicate] at hp; simp [hp.2]
      · intro _; simp
  rcases hpow d with ⟨R, hRmk, hRred, hRcol, hRne⟩
  have htw : ((gen i) ^ d).toWord = R := by
    rw [← hRmk, FreeGroup.toWord_mk]
    exact FreeGroup.IsReduced.reduce_eq hRred
  rw [htw]
  exact ⟨hRne hd, hRcol⟩

/-- Alternating nonempty powers of generators cannot multiply to `1`. -/
lemma alternating_zpow_prod_spec {k : ℕ} :
    ∀ (m : ℕ) (col : ℕ → Fin k) (exp : ℕ → ℤ),
      (∀ t, col (t + 1) ≠ col t) →
      (∀ t, exp t ≠ 0) →
      let prod : FreeGen k := (List.range (m + 1)).foldl (fun acc t => acc * (gen (col t)) ^ (exp t)) 1
      prod.toWord ≠ [] ∧
      ∃ p, prod.toWord.getLast? = some p ∧ p.1 = col m := by
  intro m col exp hcol hexp
  induction m with
  | zero =>
    dsimp only
    rw [show List.range 1 = [0] from rfl, List.foldl_cons, List.foldl_nil, one_mul]
    have ⟨hne, hmem⟩ := zpow_gen_toWord_spec (col 0) (hexp 0)
    refine ⟨hne, ?_⟩
    cases hlast : ((gen (col 0)) ^ (exp 0)).toWord.getLast? with
    | none => exact absurd (List.getLast?_eq_none_iff.mp hlast) hne
    | some p => exact ⟨p, rfl, hmem p (List.mem_of_getLast? hlast)⟩
  | succ m ih =>
    dsimp only at ih ⊢
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    set pref : FreeGen k := (List.range (m + 1)).foldl (fun acc t => acc * (gen (col t)) ^ (exp t)) 1
    set step : FreeGen k := (gen (col (m + 1))) ^ (exp (m + 1))
    rcases ih with ⟨hpref_ne, p, hp_last, hp_col⟩
    have ⟨hstep_ne, hstep_mem⟩ := zpow_gen_toWord_spec (col (m + 1)) (hexp (m + 1))
    have hcat_red : FreeGroup.IsReduced (pref.toWord ++ step.toWord) := by
      rw [FreeGroup.IsReduced, List.isChain_append]
      refine ⟨FreeGroup.isReduced_toWord, FreeGroup.isReduced_toWord, fun a ha b hb => ?_⟩
      rw [hp_last] at ha
      simp only [Option.mem_def, Option.some.injEq] at ha
      subst ha
      have hb_col : b.1 = col (m + 1) := hstep_mem b (List.mem_of_head? hb)
      intro heq
      have : col (m + 1) = col m := by rw [← hb_col, ← heq, hp_col]
      exact absurd this (hcol m)
    have htw : (pref * step).toWord = pref.toWord ++ step.toWord := by
      have heq : pref * step = FreeGroup.mk (pref.toWord ++ step.toWord) := by
        conv_lhs => rw [← FreeGroup.mk_toWord (x := pref), ← FreeGroup.mk_toWord (x := step)]
        rfl
      rw [heq, FreeGroup.toWord_mk]
      exact FreeGroup.IsReduced.reduce_eq hcat_red
    rw [htw]
    refine ⟨by simp [hpref_ne], ?_⟩
    rw [List.getLast?_append_of_ne_nil _ hstep_ne]
    cases hlast : step.toWord.getLast? with
    | none => exact absurd (List.getLast?_eq_none_iff.mp hlast) hstep_ne
    | some q => exact ⟨q, rfl, hstep_mem q (List.mem_of_getLast? hlast)⟩

/-- Core leaf existence (Lemma 2): in any finite nonempty set `D ⊂ F_k × ℤ` (`k ≥ 2`),
some coordinate occurs in exactly one pair of `D`. -/
lemma exists_unique_coord_of_nonempty {k : ℕ} (hk : 2 ≤ k)
    {D : Finset (FreeGen k × ℤ)} (hD : D.Nonempty) :
    ∃ c ∈ D.biUnion pairCoords, (D.filter (fun p => c ∈ pairCoords p)).card = 1 := by
  classical
  by_contra hnone
  push Not at hnone
  -- Every coordinate in `D.biUnion pairCoords` belongs to at least 2 distinct pairs of `D`.
  have htwo : ∀ p ∈ D, ∀ i : Fin k, ∃ q ∈ D, q ≠ p ∧
      (i, p.1 * (gen i) ^ p.2) ∈ pairCoords q := by
    intro p hp i
    set c : Coord k := (i, p.1 * (gen i) ^ p.2)
    have hc_in_p : c ∈ pairCoords p := Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩
    have hc_in_U : c ∈ D.biUnion pairCoords := Finset.mem_biUnion.mpr ⟨p, hp, hc_in_p⟩
    have hp_in_F : p ∈ D.filter (fun q => c ∈ pairCoords q) := Finset.mem_filter.mpr ⟨hp, hc_in_p⟩
    have hcard_ge1 : 1 ≤ (D.filter (fun q => c ∈ pairCoords q)).card :=
      Finset.card_pos.mpr ⟨p, hp_in_F⟩
    have hcard_ne1 : (D.filter (fun q => c ∈ pairCoords q)).card ≠ 1 := hnone c hc_in_U
    have hcard_gt1 : 1 < (D.filter (fun q => c ∈ pairCoords q)).card := by omega
    rcases Finset.one_lt_card.mp hcard_gt1 with ⟨q₁, hq₁, q₂, hq₂, hne⟩
    by_cases hq1p : q₁ = p
    · rw [Finset.mem_filter] at hq₂
      exact ⟨q₂, hq₂.1, fun h => hne (hq1p.trans h.symm), hq₂.2⟩
    · rw [Finset.mem_filter] at hq₁
      exact ⟨q₁, hq₁.1, hq1p, hq₁.2⟩
  -- Build an infinite non-backtracking walk in `D` with alternating colors.
  let c0 : Fin k := ⟨0, by omega⟩
  let c1 : Fin k := ⟨1, by omega⟩
  have hc01 : c0 ≠ c1 := by intro h; have := congrArg Fin.val h; dsimp [c0, c1] at this; omega
  let nextCol (i : Fin k) : Fin k := if i = c0 then c1 else c0
  have hnextCol : ∀ i : Fin k, nextCol i ≠ i := by
    intro i; dsimp [nextCol]; split_ifs with h
    · rw [h]; exact hc01.symm
    · exact Ne.symm h
  let stepFn : {p : FreeGen k × ℤ // p ∈ D} × Fin k → {p : FreeGen k × ℤ // p ∈ D} × Fin k :=
    fun ⟨⟨p, hp⟩, i⟩ =>
      let h := htwo p hp i
      (⟨Classical.choose h, (Classical.choose_spec h).1⟩, nextCol i)
  let p0 : {p : FreeGen k × ℤ // p ∈ D} := ⟨hD.choose, hD.choose_spec⟩
  let walk : ℕ → {p : FreeGen k × ℤ // p ∈ D} × Fin k := fun t => stepFn^[t] (p0, c0)
  have hwalk_step : ∀ t,
      let cur := walk t
      let nxt := walk (t + 1)
      nxt.1.1 ≠ cur.1.1 ∧
      nxt.2 = nextCol cur.2 ∧
      nxt.1.1.1 = cur.1.1.1 * (gen cur.2) ^ (cur.1.1.2 - nxt.1.1.2) ∧
      cur.1.1.2 - nxt.1.1.2 ≠ 0 := by
    intro t
    have hsucc : walk (t + 1) = stepFn (walk t) := Function.iterate_succ_apply' stepFn t (p0, c0)
    set cur := walk t
    have hspec := Classical.choose_spec (htwo cur.1.1 cur.1.2 cur.2)
    have hnxt1 : (walk (t + 1)).1.1 = Classical.choose (htwo cur.1.1 cur.1.2 cur.2) := by
      rw [hsucc]
    have hnxt2 : (walk (t + 1)).2 = nextCol cur.2 := by rw [hsucc]
    have hmem : (cur.2, cur.1.1.1 * (gen cur.2) ^ cur.1.1.2) ∈ pairCoords (walk (t + 1)).1.1 := by
      rw [hnxt1]; exact hspec.2.2
    rcases Finset.mem_image.mp hmem with ⟨j, _, hj⟩
    have hj_eq : j = cur.2 := congrArg Prod.fst hj
    have hg_eq : (walk (t + 1)).1.1.1 * (gen cur.2) ^ (walk (t + 1)).1.1.2 =
        cur.1.1.1 * (gen cur.2) ^ cur.1.1.2 := by
      have h2 := congrArg Prod.snd hj
      dsimp only at h2
      rwa [hj_eq] at h2
    have hmul : (walk (t + 1)).1.1.1 = cur.1.1.1 * (gen cur.2) ^ (cur.1.1.2 - (walk (t + 1)).1.1.2) := by
      rw [sub_eq_add_neg, zpow_add, ← mul_assoc, ← hg_eq, mul_assoc, ← zpow_add, add_neg_cancel,
        zpow_zero, mul_one]
    have hne_pair : (walk (t + 1)).1.1 ≠ cur.1.1 := by rw [hnxt1]; exact hspec.2.1
    have hne_exp : cur.1.1.2 - (walk (t + 1)).1.1.2 ≠ 0 := by
      intro hzero
      have heq_n : cur.1.1.2 = (walk (t + 1)).1.1.2 := sub_eq_zero.mp hzero
      have heq_g : (walk (t + 1)).1.1.1 = cur.1.1.1 := by rw [hmul, hzero, zpow_zero, mul_one]
      exact hne_pair (Prod.ext heq_g heq_n.symm)
    exact ⟨hne_pair, hnxt2, hmul, hne_exp⟩
  -- For any `a < b`, the group elements `(walk a).1.1.1` and `(walk b).1.1.1` are distinct!
  have hinj : Function.Injective (fun t => (walk t).1) := by
    have hlt_ne : ∀ a b : ℕ, a < b → (walk a).1 ≠ (walk b).1 := by
      intro a b hlt hab
      set m := b - a - 1
      have hb : b = a + (m + 1) := by omega
      let col : ℕ → Fin k := fun r => (walk (a + r)).2
      let exp : ℕ → ℤ := fun r => (walk (a + r)).1.1.2 - (walk (a + r + 1)).1.1.2
      have hcol : ∀ r, col (r + 1) ≠ col r := by
        intro r
        dsimp [col]
        rw [show a + (r + 1) = (a + r) + 1 by omega, (hwalk_step (a + r)).2.1]
        exact hnextCol _
      have hexp : ∀ r, exp r ≠ 0 := fun r => (hwalk_step (a + r)).2.2.2
      have hprod_eq : ∀ d : ℕ,
          (walk (a + d)).1.1.1 = (walk a).1.1.1 *
            (List.range d).foldl (fun acc r => acc * (gen (col r)) ^ (exp r)) 1 := by
        intro d
        induction d with
        | zero => simp
        | succ d ih =>
          rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
            show a + (d + 1) = (a + d) + 1 by omega, (hwalk_step (a + d)).2.2.1, ih, mul_assoc]
      have hgb := hprod_eq (m + 1)
      rw [← hb] at hgb
      have hsame_g : (walk b).1.1.1 = (walk a).1.1.1 := congrArg (fun x => x.1.1) hab.symm
      rw [hsame_g] at hgb
      have hprod_one : (List.range (m + 1)).foldl (fun acc r => acc * (gen (col r)) ^ (exp r)) 1 = 1 :=
        mul_left_cancel (hgb.symm.trans (mul_one _).symm)
      have hne_word := (alternating_zpow_prod_spec m col exp hcol hexp).1
      rw [hprod_one, FreeGroup.toWord_one] at hne_word
      exact hne_word rfl
    intro a b hab
    rcases lt_trichotomy a b with hlt | rfl | hgt
    · exact absurd hab (hlt_ne a b hlt)
    · rfl
    · exact absurd hab.symm (hlt_ne b a hgt)
  have : Finite ℕ := Finite.of_injective _ hinj
  exact not_finite ℕ

/-- **Lemma 2 (nonempty boundary)**: For every `k ≥ 2` and finite nonempty `D ⊂ F_k × ℤ`,
the odd-multiplicity boundary `parityBoundary D` is nonempty. -/
theorem parityBoundary_nonempty {k : ℕ} (hk : 2 ≤ k)
    {D : Finset (FreeGen k × ℤ)} (hD : D.Nonempty) :
    (parityBoundary D).Nonempty := by
  rcases exists_unique_coord_of_nonempty hk hD with ⟨c, hcU, hcard⟩
  refine ⟨c, Finset.mem_filter.mpr ⟨hcU, ?_⟩⟩
  rw [hcard]
  exact odd_one

/-- Product of parities over `D` equals the character `signChar (parityBoundary D)`. -/
lemma prod_signVal_parity_eq_signChar {k : ℕ} (D : Finset (FreeGen k × ℤ)) (x : SignSpace k) :
    ∏ p ∈ D, signVal (parity p.1 p.2 x) = signChar (parityBoundary D) x := by
  classical
  -- Work in `ZMod 2` via `signVal_sum`!
  rw [← signVal_sum]
  unfold signChar
  rw [← signVal_sum]
  congr 1
  -- In `ZMod 2`, `∑ p ∈ D, ∑ i : Fin k, x (i, p.1 * s_i^{p.2}) = ∑ c ∈ parityBoundary D, x c`.
  have hinner : ∀ p : FreeGen k × ℤ, parity p.1 p.2 x = ∑ c ∈ pairCoords p, x c := by
    intro p
    unfold parity pairCoords
    rw [Finset.sum_image]
    intro i _ j _ hij
    exact congrArg Prod.fst hij
  simp_rw [hinner]
  calc ∑ p ∈ D, ∑ c ∈ pairCoords p, x c
      = ∑ p ∈ D, ∑ c ∈ D.biUnion pairCoords, if c ∈ pairCoords p then x c else 0 := by
        refine Finset.sum_congr rfl fun p hp => ?_
        rw [← Finset.sum_filter]
        refine Finset.sum_congr ?_ fun _ _ => rfl
        ext c
        simp only [Finset.mem_filter, Finset.mem_biUnion]
        exact ⟨fun hc => ⟨⟨p, hp, hc⟩, hc⟩, fun h => h.2⟩
    _ = ∑ c ∈ D.biUnion pairCoords, ∑ p ∈ D, if c ∈ pairCoords p then x c else 0 :=
        Finset.sum_comm
    _ = ∑ c ∈ D.biUnion pairCoords, ((D.filter (fun p => c ∈ pairCoords p)).card : ZMod 2) * x c := by
        refine Finset.sum_congr rfl fun c _ => ?_
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    _ = ∑ c ∈ (D.biUnion pairCoords).filter (fun c => Odd (D.filter (fun p => c ∈ pairCoords p)).card),
          x c := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun c _ => ?_
        have h20 : (2 : ZMod 2) = 0 := rfl
        by_cases hodd : Odd (D.filter (fun p => c ∈ pairCoords p)).card
        · have hmod : ((D.filter (fun p => c ∈ pairCoords p)).card : ZMod 2) = 1 := by
            rcases hodd with ⟨m, hm⟩
            rw [hm]; push_cast; rw [h20, zero_mul, zero_add]
          simp [hodd, hmod]
        · have heven : Even (D.filter (fun p => c ∈ pairCoords p)).card :=
            Nat.not_odd_iff_even.mp hodd
          have hmod : ((D.filter (fun p => c ∈ pairCoords p)).card : ZMod 2) = 0 := by
            rcases heven with ⟨m, hm⟩
            rw [hm]; push_cast; rw [← two_mul, h20, zero_mul]
          simp [hodd, hmod]

/-- **Lemma 2 (nonconstant character)**: For every `k ≥ 2` and finite nonempty `D ⊂ F_k × ℤ`,
`x ↦ ∏ p ∈ D, signVal (parity p.1 p.2 x)` is a nonconstant character of `SignSpace k`. -/
theorem lemma2_parity_prod_nonconstant {k : ℕ} (hk : 2 ≤ k)
    {D : Finset (FreeGen k × ℤ)} (hD : D.Nonempty) :
    ∃ x y : SignSpace k,
      (∏ p ∈ D, signVal (parity p.1 p.2 x)) ≠ (∏ p ∈ D, signVal (parity p.1 p.2 y)) := by
  classical
  rcases parityBoundary_nonempty hk hD with ⟨c, hc⟩
  refine ⟨fun _ => 0, fun c' => if c' = c then 1 else 0, ?_⟩
  rw [prod_signVal_parity_eq_signChar, prod_signVal_parity_eq_signChar]
  unfold signChar
  have h1 : (∏ d ∈ parityBoundary D, signVal (0 : Sign)) = 1 := by simp [signVal_zero]
  have h2 : (∏ d ∈ parityBoundary D, signVal (if d = c then (1 : Sign) else 0)) = -1 := by
    rw [Finset.prod_eq_single c]
    · simp [signVal_one]
    · intro d _ hdc; simp [hdc, signVal_zero]
    · intro hnot; exact absurd hc hnot
  rw [h1, h2]
  norm_num

/-- Boundary of a symmetric difference is the symmetric difference of boundaries. -/
lemma parityBoundary_symmDiff {k : ℕ} (D₁ D₂ : Finset (FreeGen k × ℤ)) :
    parityBoundary (symmDiff D₁ D₂) = symmDiff (parityBoundary D₁) (parityBoundary D₂) := by
  classical
  -- Prove by pointwise membership via `ZMod 2` characteristic function!
  ext c
  have h20 : (2 : ZMod 2) = 0 := rfl
  have hmem : ∀ (D : Finset (FreeGen k × ℤ)),
      c ∈ parityBoundary D ↔ ((D.filter (fun p => c ∈ pairCoords p)).card : ZMod 2) = 1 := by
    intro D
    unfold parityBoundary
    rw [Finset.mem_filter]
    constructor
    · rintro ⟨_, ⟨m, hm⟩⟩
      rw [hm]; push_cast; rw [h20, zero_mul, zero_add]
    · intro h1
      have hne0 : (D.filter (fun p => c ∈ pairCoords p)).card ≠ 0 := by
        intro h0; rw [h0] at h1; exact absurd h1 (by decide)
      have hpos : (D.filter (fun p => c ∈ pairCoords p)).Nonempty :=
        Finset.card_pos.mp (Nat.pos_of_ne_zero hne0)
      rcases hpos with ⟨p, hp⟩
      rw [Finset.mem_filter] at hp
      refine ⟨Finset.mem_biUnion.mpr ⟨p, hp.1, hp.2⟩, ?_⟩
      by_contra hnot
      rcases Nat.not_odd_iff_even.mp hnot with ⟨m, hm⟩
      rw [hm] at h1
      have h0 : (((m + m : ℕ) : ZMod 2)) = 0 := by push_cast; rw [← two_mul, h20, zero_mul]
      rw [h0] at h1
      exact absurd h1 (by decide)
  rw [hmem, Finset.mem_symmDiff, hmem, hmem]
  have hfilter : (symmDiff D₁ D₂).filter (fun p => c ∈ pairCoords p) =
      symmDiff (D₁.filter (fun p => c ∈ pairCoords p)) (D₂.filter (fun p => c ∈ pairCoords p)) := by
    ext p; simp [Finset.mem_symmDiff]; tauto
  rw [hfilter]
  set F₁ := D₁.filter (fun p => c ∈ pairCoords p)
  set F₂ := D₂.filter (fun p => c ∈ pairCoords p)
  have hcard : (symmDiff F₁ F₂).card + 2 * (F₁ ∩ F₂).card = F₁.card + F₂.card := by
    have hdisj : Disjoint (F₁ \ F₂) (F₂ \ F₁) :=
      Finset.disjoint_left.mpr fun x hx1 hx2 => (Finset.mem_sdiff.mp hx1).2 (Finset.mem_sdiff.mp hx2).1
    have h1 : (symmDiff F₁ F₂).card = (F₁ \ F₂).card + (F₂ \ F₁).card := by
      rw [symmDiff_def, Finset.card_union_of_disjoint hdisj]
    have h2 : (F₁ \ F₂).card + (F₁ ∩ F₂).card = F₁.card := Finset.card_sdiff_add_card_inter F₁ F₂
    have h3 : (F₂ \ F₁).card + (F₂ ∩ F₁).card = F₂.card := Finset.card_sdiff_add_card_inter F₂ F₁
    rw [Finset.inter_comm] at h3
    omega
  have hmod : ((symmDiff F₁ F₂).card : ZMod 2) = (F₁.card : ZMod 2) + (F₂.card : ZMod 2) := by
    have h := congrArg (fun n : ℕ => (n : ZMod 2)) hcard
    push_cast at h
    rw [h20, zero_mul, add_zero] at h
    exact h
  rw [hmod]
  rcases sign_cases (F₁.card : ZMod 2) with ha | ha <;> rcases sign_cases (F₂.card : ZMod 2) with hb | hb <;>
    simp [ha, hb, sign_one_add_one]

/-- Uniqueness of the representing set `D` (immediate corollary of Lemma 2). -/
theorem parityBoundary_injective {k : ℕ} (hk : 2 ≤ k) :
    Function.Injective (parityBoundary (k := k)) := by
  intro D₁ D₂ h
  by_contra hne
  have hsd : (symmDiff D₁ D₂).Nonempty := by
    rw [← Finset.ne_empty_iff_nonempty]
    intro hemp
    exact hne (symmDiff_eq_bot.mp hemp)
  have hne_b := parityBoundary_nonempty hk hsd
  rw [parityBoundary_symmDiff, h, symmDiff_self] at hne_b
  exact Finset.not_nonempty_empty hne_b

end FreeGroupErgodic
