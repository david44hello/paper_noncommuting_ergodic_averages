-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FreeGroupErgodic.MainDefs
public import Mathlib.GroupTheory.FreeGroup.Reduce
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.PNat.Basic
public import Mathlib.Topology.Instances.ZMod

/-!
# Core Construction Definitions

*Pointwise divergence despite mixing of all orders and norm convergence of multiple ergodic
averages.*

This file contains all definitions used in the paper's statements:
- The free group `FreeGen k := FreeGroup (Fin k)` on `k` generators `gen i := FreeGroup.of i`.
- The compact sign group `SignSpace k := (Fin k × FreeGen k) → ZMod 2`, its left shift action
  `shiftAct`, inverse generator maps `genShift i x = shiftAct (gen i)⁻¹ x`, parities `parity g n`,
  and odd-multiplicity boundary `parityBoundary D`.
- The block parity law `parityLaw k` (blocks `N_j = (j!)^3`, trigger probability `1 / (j + 1)`).
- The explicit root-tree continuous group isomorphism `rootRecover` / `rootSplit`, which constructs
  the probability measure `mu k` on `SignSpace k` with Haar conditional law on each parity coset.
- The dynamical predicates: `IsMeasurePreservingAction`, `IsMixingAllOrders`, `IsBernoulliAction`,
  `IsBernoulliTransform`, `IsProbWeights`, `weightedAvg`, `ordinaryAvg`, `ordinaryAvgReal`,
  and `subtupleAvg`.
-/

@[expose] public section

open MeasureTheory Filter Topology
open scoped ENNReal BigOperators

namespace FreeGroupErgodic

/-! ### Signs and Free Group Coordinates -/

/-- Additive model of the sign group `{-1, 1}` as `ZMod 2` (`0 ↦ +1`, `1 ↦ -1`). -/
abbrev Sign : Type := ZMod 2

/-- Real sign value: `0 ↦ 1`, `1 ↦ -1`. -/
def signVal (s : Sign) : ℝ := if s = 0 then 1 else -1

/-- Complex sign value: `0 ↦ 1`, `1 ↦ -1`. -/
def signValC (s : Sign) : ℂ := if s = 0 then 1 else -1

lemma sign_cases (s : Sign) : s = 0 ∨ s = 1 := by
  fin_cases s
  · left; rfl
  · right; rfl

lemma sign_one_ne_zero : (1 : Sign) ≠ 0 := by decide
lemma sign_one_add_one : (1 : Sign) + 1 = 0 := by decide

lemma signVal_zero : signVal 0 = 1 := rfl
lemma signVal_one : signVal 1 = -1 := by simp [signVal]
lemma signVal_add (a b : Sign) : signVal (a + b) = signVal a * signVal b := by
  rcases sign_cases a with rfl | rfl <;> rcases sign_cases b with rfl | rfl <;>
    simp [signVal, sign_one_add_one]

lemma signValC_add (a b : Sign) : signValC (a + b) = signValC a * signValC b := by
  rcases sign_cases a with rfl | rfl <;> rcases sign_cases b with rfl | rfl <;>
    simp [signValC, sign_one_add_one]

lemma signVal_sum {ι : Type*} (s : Finset ι) (f : ι → Sign) :
    signVal (∑ i ∈ s, f i) = ∏ i ∈ s, signVal (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [signVal_zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha, signVal_add, ih]

lemma abs_signVal (s : Sign) : |signVal s| = 1 := by
  rcases sign_cases s with rfl | rfl <;> simp [signVal]

lemma signVal_sq (s : Sign) : signVal s ^ 2 = 1 := by
  rcases sign_cases s with rfl | rfl <;> simp [signVal]

lemma signVal_mem_pm_one (s : Sign) : signVal s = 1 ∨ signVal s = -1 := by
  rcases sign_cases s with rfl | rfl <;> simp [signVal]

/-- Coordinate index `(i, g) ∈ {1, ..., k} × F_k`. -/
abbrev Coord (k : ℕ) : Type := Fin k × FreeGen k

/-- The compact sign product space `X = {-1, 1}^{{1,...,k} × F_k}`. -/
abbrev SignSpace (k : ℕ) : Type := Coord k → Sign

instance instCountableFreeGen (k : ℕ) : Countable (FreeGen k) :=
  Function.Injective.countable (f := FreeGroup.toWord) (fun a b h => by
    rw [← FreeGroup.mk_toWord (x := a), h, FreeGroup.mk_toWord])

instance instStandardBorelSignSpace (k : ℕ) : StandardBorelSpace (SignSpace k) := by
  have : DiscreteTopology Sign := inferInstance
  have : PolishSpace Sign := inferInstance
  have : BorelSpace Sign := ⟨le_antisymm (fun s _ =>
    MeasurableSpace.measurableSet_generateFrom (isOpen_discrete s)) le_top⟩
  have : Countable (Coord k) := inferInstance
  have : PolishSpace (SignSpace k) := inferInstance
  have : BorelSpace (SignSpace k) := Pi.borelSpace
  exact inferInstance

/-- Left shift action `(a • x)_{i, g} = x_{i, a⁻¹ g}` of `F_k` on `SignSpace k`. -/
def shiftAct {k : ℕ} (a : FreeGen k) (x : SignSpace k) : SignSpace k :=
  fun c => x (c.1, a⁻¹ * c.2)

/-- The `i`-th inverse generator transformation `S_i x = s_i⁻¹ • x`. -/
def genShift {k : ℕ} (i : Fin k) (x : SignSpace k) : SignSpace k :=
  shiftAct (gen i)⁻¹ x

lemma shiftAct_one {k : ℕ} (x : SignSpace k) : shiftAct (1 : FreeGen k) x = x := by
  ext c; simp [shiftAct]

lemma shiftAct_mul {k : ℕ} (a b : FreeGen k) (x : SignSpace k) :
    shiftAct (a * b) x = shiftAct a (shiftAct b x) := by
  ext c; simp [shiftAct, mul_assoc]

lemma genShift_apply {k : ℕ} (i : Fin k) (x : SignSpace k) (c : Coord k) :
    genShift i x c = x (c.1, gen i * c.2) := by
  simp [genShift, shiftAct]

lemma genShift_iterate_apply {k : ℕ} (i : Fin k) (n : ℕ) (x : SignSpace k) (c : Coord k) :
    (genShift i)^[n] x c = x (c.1, (gen i) ^ n * c.2) := by
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply, ih, genShift_apply]
    congr 2
    rw [pow_succ', mul_assoc]

/-- The parity `P_{g, n}(x) = ∑_{i=1}^k x_{i, g s_i^n}` in `ZMod 2` (product of signs in `{-1, 1}`). -/
def parity {k : ℕ} (g : FreeGen k) (n : ℤ) (x : SignSpace k) : Sign :=
  ∑ i : Fin k, x (i, g * (gen i) ^ n)

/-- The positive-index parity map `π : X → {-1, 1}^{F_k × ℕ_+}`. -/
def parityMap {k : ℕ} (x : SignSpace k) : FreeGen k → ℕ+ → Sign :=
  fun g n => parity g (n : ℤ) x

/-- Sign monomial character `χ_A(x) = ∏_{c ∈ A} signVal (x c)`. -/
def signChar {k : ℕ} (A : Finset (Coord k)) (x : SignSpace k) : ℝ :=
  ∏ c ∈ A, signVal (x c)

/-- The `k` coordinates appearing in the parity `P_{g, n}`. -/
def pairCoords {k : ℕ} (p : FreeGen k × ℤ) : Finset (Coord k) :=
  Finset.univ.image (fun i : Fin k => (i, p.1 * (gen i) ^ p.2))

/-- The odd-multiplicity boundary `∂D` of a finite set of pairs `D ⊂ F_k × ℤ`. -/
def parityBoundary {k : ℕ} (D : Finset (FreeGen k × ℤ)) : Finset (Coord k) :=
  (D.biUnion pairCoords).filter (fun c => Odd (D.filter (fun p => c ∈ pairCoords p)).card)

/-! ### Block Structure and Parity Law (Section 3) -/

/-- Block endpoints `N_0 = 0`, `N_j = (j!)^3` for `j ≥ 1`. -/
def blockEnd (j : ℕ) : ℕ :=
  if j = 0 then 0 else (j.factorial) ^ 3

lemma blockEnd_zero : blockEnd 0 = 0 := rfl

lemma blockEnd_pos {j : ℕ} (hj : 1 ≤ j) : 0 < blockEnd j := by
  have hj0 : j ≠ 0 := by omega
  simp only [blockEnd, hj0, ↓reduceIte]
  positivity

lemma blockEnd_strictMono : StrictMono blockEnd := by
  intro a b hab
  induction hab with
  | refl =>
    by_cases ha : a = 0
    · subst ha; simp [blockEnd]
    · simp only [blockEnd, ha, Nat.succ_ne_zero, ↓reduceIte]
      have hfac : a.factorial < (a + 1).factorial := by
        rw [Nat.factorial_succ]
        have hpos : 0 < a.factorial := Nat.factorial_pos a
        have ha1 : 1 < a + 1 := by omega
        exact lt_mul_of_one_lt_left hpos ha1
      exact Nat.pow_lt_pow_left hfac (by norm_num)
  | @step m hm ih =>
    have hstep : blockEnd m < blockEnd (m + 1) := by
      by_cases hm0 : m = 0
      · subst hm0; simp [blockEnd]
      · simp only [blockEnd, hm0, Nat.succ_ne_zero, ↓reduceIte]
        have hfac : m.factorial < (m + 1).factorial := by
          rw [Nat.factorial_succ]
          exact lt_mul_of_one_lt_left (Nat.factorial_pos m) (by omega)
        exact Nat.pow_lt_pow_left hfac (by norm_num)
    exact lt_trans ih hstep

lemma le_blockEnd (n : ℕ) : n ≤ blockEnd n := by
  induction n with
  | zero => simp [blockEnd]
  | succ m ih =>
    exact Nat.succ_le_of_lt (lt_of_le_of_lt ih (blockEnd_strictMono (Nat.lt_succ_self m)))

/-- The block index `j ∈ ℕ_+` containing `n ∈ ℕ_+`, so `N_{j-1} < n ≤ N_j`. -/
def blockOf (n : ℕ+) : ℕ+ :=
  ⟨Nat.find (⟨(n : ℕ), le_blockEnd n⟩ : ∃ j : ℕ, (n : ℕ) ≤ blockEnd j), by
    have hle := Nat.find_spec (⟨(n : ℕ), le_blockEnd n⟩ : ∃ j : ℕ, (n : ℕ) ≤ blockEnd j)
    by_contra h0
    have hzero : Nat.find (⟨(n : ℕ), le_blockEnd n⟩ : ∃ j : ℕ, (n : ℕ) ≤ blockEnd j) = 0 := by omega
    rw [hzero, blockEnd_zero] at hle
    exact absurd hle (not_le_of_gt n.pos)⟩

lemma blockOf_le (n : ℕ+) : (n : ℕ) ≤ blockEnd (blockOf n : ℕ) :=
  Nat.find_spec (⟨(n : ℕ), le_blockEnd n⟩ : ∃ j : ℕ, (n : ℕ) ≤ blockEnd j)

lemma blockEnd_pred_lt (n : ℕ+) : blockEnd ((blockOf n : ℕ) - 1) < (n : ℕ) := by
  have hlt : (blockOf n : ℕ) - 1 < (blockOf n : ℕ) := Nat.sub_lt (blockOf n).pos (by norm_num)
  have hnot := Nat.find_min (⟨(n : ℕ), le_blockEnd n⟩ : ∃ j : ℕ, (n : ℕ) ≤ blockEnd j) hlt
  omega

/-- Indices in block `I_j = (N_{j-1}, N_j] ∩ ℕ_+`. -/
abbrev BlockIdx (j : ℕ+) : Type :=
  {n : ℕ+ // blockEnd ((j : ℕ) - 1) < (n : ℕ) ∧ (n : ℕ) ≤ blockEnd (j : ℕ)}

noncomputable instance instFintypeBlockIdx (j : ℕ+) : Fintype (BlockIdx j) :=
  Fintype.ofInjective
    (fun x : BlockIdx j => (⟨(x.1 : ℕ), Nat.lt_succ_of_le x.2.2⟩ : Fin (blockEnd j + 1)))
    (fun a b h => by
      apply Subtype.ext
      apply PNat.eq
      exact congrArg Fin.val h)

/-- Fair coin probability measure on `Sign = ZMod 2`. -/
noncomputable def fairCoin : Measure Sign :=
  (2⁻¹ : ℝ≥0∞) • Measure.dirac 0 + (2⁻¹ : ℝ≥0∞) • Measure.dirac 1

instance instIsProbabilityFairCoin : IsProbabilityMeasure fairCoin := by
  constructor
  simp only [fairCoin, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply,
    Measure.dirac_apply_of_mem (Set.mem_univ _), smul_eq_mul, mul_one]
  rw [← two_mul, ENNReal.mul_inv_cancel (by norm_num) (by norm_num)]

/-- Product of independent fair coin measures on `I → Sign`. -/
noncomputable def fairProd (I : Type*) : Measure (I → Sign) :=
  Measure.infinitePi (fun _ : I => fairCoin)

instance instIsProbabilityFairProd (I : Type*) : IsProbabilityMeasure (fairProd I) := by
  unfold fairProd; infer_instance

/-- Law of a single constant fair sign on `I → Sign`. -/
noncomputable def constSignLaw (I : Type*) : Measure (I → Sign) :=
  (2⁻¹ : ℝ≥0∞) • Measure.dirac (fun _ : I => (0 : Sign)) +
  (2⁻¹ : ℝ≥0∞) • Measure.dirac (fun _ : I => (1 : Sign))

instance instIsProbabilityConstSignLaw (I : Type*) : IsProbabilityMeasure (constSignLaw I) := by
  constructor
  simp only [constSignLaw, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply,
    Measure.dirac_apply_of_mem (Set.mem_univ _), smul_eq_mul, mul_one]
  rw [← two_mul, ENNReal.mul_inv_cancel (by norm_num) (by norm_num)]

/-- Law on block `I_j`: probability `1 / (j + 1)` constant fair sign, `j / (j + 1)` i.i.d. fair signs. -/
noncomputable def blockLaw (j : ℕ+) : Measure (BlockIdx j → Sign) :=
  (((j : ℕ) + 1 : ℝ≥0∞)⁻¹) • constSignLaw (BlockIdx j) +
  (((j : ℕ) : ℝ≥0∞) / ((j : ℕ) + 1 : ℝ≥0∞)) • fairProd (BlockIdx j)

instance instIsProbabilityBlockLaw (j : ℕ+) : IsProbabilityMeasure (blockLaw j) := by
  constructor
  simp only [blockLaw, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply,
    measure_univ, smul_eq_mul, mul_one]
  have hne0 : ((j : ℕ) + 1 : ℝ≥0∞) ≠ 0 := by positivity
  have hneTop : ((j : ℕ) + 1 : ℝ≥0∞) ≠ ⊤ := by simp
  rw [div_eq_mul_inv, show (((j : ℕ) + 1 : ℝ≥0∞)⁻¹) = 1 * (((j : ℕ) + 1 : ℝ≥0∞)⁻¹) from (one_mul _).symm]
  simp only [one_mul]
  rw [show (((j : ℕ) + 1 : ℝ≥0∞)⁻¹) + ((j : ℕ) : ℝ≥0∞) * (((j : ℕ) + 1 : ℝ≥0∞)⁻¹) =
      (1 + ((j : ℕ) : ℝ≥0∞)) * (((j : ℕ) + 1 : ℝ≥0∞)⁻¹) by rw [add_mul, one_mul],
    add_comm (1 : ℝ≥0∞), ENNReal.mul_inv_cancel hne0 hneTop]

/-- Assemble blockwise functions `(j : ℕ+) → BlockIdx j → Sign` into `ℕ+ → Sign`. -/
def assembleBlocks (f : (j : ℕ+) → BlockIdx j → Sign) : ℕ+ → Sign :=
  fun n => f (blockOf n) ⟨n, blockEnd_pred_lt n, blockOf_le n⟩

/-- Split `ℕ+ → Sign` into blockwise functions. -/
def splitBlocks (p : ℕ+ → Sign) : (j : ℕ+) → BlockIdx j → Sign :=
  fun _ b => p b.1

lemma blockOf_eq_of_mem {j : ℕ+} {n : ℕ+}
    (h1 : blockEnd ((j : ℕ) - 1) < (n : ℕ)) (h2 : (n : ℕ) ≤ blockEnd (j : ℕ)) :
    blockOf n = j := by
  apply PNat.eq
  have hle : (blockOf n : ℕ) ≤ (j : ℕ) := Nat.find_min' _ h2
  by_contra hne
  have hlt : (blockOf n : ℕ) < (j : ℕ) := lt_of_le_of_ne hle hne
  have hlepred : (blockOf n : ℕ) ≤ (j : ℕ) - 1 := by omega
  have hmono : blockEnd (blockOf n : ℕ) ≤ blockEnd ((j : ℕ) - 1) :=
    blockEnd_strictMono.monotone hlepred
  exact absurd (le_trans (blockOf_le n) hmono) (not_le_of_gt h1)

lemma assembleBlocks_splitBlocks (p : ℕ+ → Sign) : assembleBlocks (splitBlocks p) = p := by
  ext n; rfl

lemma splitBlocks_assembleBlocks (f : (j : ℕ+) → BlockIdx j → Sign) :
    splitBlocks (assembleBlocks f) = f := by
  funext j b
  simp only [splitBlocks, assembleBlocks]
  have hbj : blockOf b.1 = j := blockOf_eq_of_mem b.2.1 b.2.2
  have haux : ∀ (j' : ℕ+) (h : j' = j) (h1 : blockEnd ((j' : ℕ) - 1) < (b.1 : ℕ))
      (h2 : (b.1 : ℕ) ≤ blockEnd (j' : ℕ)),
      f j' ⟨b.1, h1, h2⟩ = f j b := by
    rintro _ rfl _ _; rfl
  exact haux (blockOf b.1) hbj (blockEnd_pred_lt b.1) (blockOf_le b.1)

lemma measurable_assembleBlocks : Measurable assembleBlocks := by
  refine Measurable.of_eval fun n => ?_
  exact (measurable_pi_apply _).comp (measurable_pi_apply (blockOf n))

lemma measurable_splitBlocks : Measurable splitBlocks := by
  refine Measurable.of_eval fun j => Measurable.of_eval fun b => ?_
  exact measurable_pi_apply b.1

/-- Law of the parity sequence `(P_{g, n})_{n ≥ 1}` at a single center `g`. -/
noncomputable def singleCenterLaw : Measure (ℕ+ → Sign) :=
  Measure.map assembleBlocks (Measure.infinitePi blockLaw)

instance instIsProbabilitySingleCenterLaw : IsProbabilityMeasure singleCenterLaw := by
  constructor
  rw [singleCenterLaw, Measure.map_apply measurable_assembleBlocks MeasurableSet.univ,
    Set.preimage_univ, measure_univ]

/-- Full parity law `ν` on `FreeGen k → ℕ+ → Sign`, i.i.d. across centers `g ∈ F_k`. -/
noncomputable def parityLaw (k : ℕ) : Measure (FreeGen k → ℕ+ → Sign) :=
  Measure.infinitePi (fun _ : FreeGen k => singleCenterLaw)

instance instIsProbabilityParityLaw (k : ℕ) : IsProbabilityMeasure (parityLaw k) := by
  unfold parityLaw; infer_instance

/-! ### Explicit Root-Tree Coordinates and the Measure `μ_k` -/

/-- Number of maximal monochromatic runs (color blocks) in a reduced word. -/
def runCount {k : ℕ} : List (Fin k × Bool) → ℕ
  | [] => 0
  | [_] => 1
  | a :: b :: rest => (if a.1 = b.1 then 0 else 1) + runCount (b :: rest)

/-- Drop the trailing monochromatic run of color `i` from a list of letters. -/
def dropTrailingColor {k : ℕ} (i : Fin k) (l : List (Fin k × Bool)) : List (Fin k × Bool) :=
  (l.reverse.dropWhile (fun p => p.1 == i)).reverse

/-- Designated child color `i₀(g)` at center `g` for the tree rooted at `1_G` (`k ≥ 2`). -/
def rootChildColor {k : ℕ} (hk : 2 ≤ k) (g : FreeGen k) : Fin k :=
  match g.toWord.getLast? with
  | none => ⟨0, by omega⟩
  | some p => if p.1 = ⟨0, by omega⟩ then ⟨1, by omega⟩ else ⟨0, by omega⟩

lemma rootChildColor_ne_last {k : ℕ} (hk : 2 ≤ k) {g : FreeGen k} {p : Fin k × Bool}
    (hp : g.toWord.getLast? = some p) : rootChildColor hk g ≠ p.1 := by
  unfold rootChildColor
  rw [hp]
  by_cases h0 : p.1 = ⟨0, by omega⟩
  · simp [h0, Fin.ext_iff]
  · simp [h0, Ne.symm h0]

/-- Canonical omitted coordinate `(i₀(g), g s_{i₀(g)}^n)` at `(g, n) ∈ F_k × ℕ_+`. -/
def rootOmitCoord {k : ℕ} (hk : 2 ≤ k) (g : FreeGen k) (n : ℕ+) : Coord k :=
  (rootChildColor hk g, g * (gen (rootChildColor hk g)) ^ (n : ℤ))

/-- Helper: extract `(g, n)` if `c` is of the form `rootOmitCoord hk g n`. -/
def rootOmitPreimage {k : ℕ} (hk : 2 ≤ k) (c : Coord k) : Option (FreeGen k × ℕ+) :=
  let rev := c.2.toWord.reverse
  let trail := rev.takeWhile (fun p => p.1 == c.1)
  let base := FreeGroup.mk (rev.dropWhile (fun p => p.1 == c.1)).reverse
  if hpos : 0 < trail.length then
    if trail.all (fun p => p.2) && rootChildColor hk base == c.1 then
      some (base, ⟨trail.length, hpos⟩)
    else
      none
  else
    none

/-- Measure of tree depth of a coordinate `c = (i, u)`: `runCount (dropTrailingColor i u.toWord)`. -/
def coordDepth {k : ℕ} (c : Coord k) : ℕ :=
  runCount (dropTrailingColor c.1 c.2.toWord)

/-- Set of retained coordinates for the root-tree isomorphism. -/
def RootRetained {k : ℕ} (hk : 2 ≤ k) : Type :=
  {c : Coord k // rootOmitPreimage hk c = none}

/-- Auxiliary list lemma: `dropWhile` on a non-empty list whose head satisfies `p` strictly reduces `runCount`. -/
lemma runCount_reverse_eq {k : ℕ} : ∀ l : List (Fin k × Bool), runCount l.reverse = runCount l := by
  intro l
  have h1 : ∀ (a : Fin k × Bool) (t : List (Fin k × Bool)),
      runCount (t ++ [a]) = runCount t +
        match t.getLast? with
        | none => 1
        | some b => if b.1 = a.1 then 0 else 1 := by
    intro a t
    induction t with
    | nil => simp [runCount]
    | cons x xs ih =>
      cases xs with
      | nil =>
        simp [runCount, eq_comm]; omega
      | cons y ys =>
        simp only [List.cons_append, runCount, List.getLast?_cons_cons] at ih ⊢
        omega
  induction l with
  | nil => rfl
  | cons x xs ih =>
    rw [List.reverse_cons, h1, ih]
    cases xs with
    | nil => simp [runCount]
    | cons y ys =>
      simp only [runCount, List.reverse_cons, List.getLast?_concat]
      by_cases hxy : x.1 = y.1
      · simp [hxy]
      · simp [hxy, Ne.symm hxy]; omega

lemma runCount_dropWhile_le {k : ℕ} (i : Fin k) :
    ∀ l : List (Fin k × Bool), runCount (l.dropWhile (fun p => p.1 == i)) ≤ runCount l := by
  intro l
  induction l with
  | nil => simp [runCount]
  | cons x xs ih =>
    by_cases hx : x.1 = i
    · simp only [List.dropWhile_cons, hx, beq_self_eq_true, ↓reduceIte]
      cases xs with
      | nil => simp [runCount]
      | cons y ys =>
        calc runCount ((y :: ys).dropWhile (fun p => p.1 == i))
            ≤ runCount (y :: ys) := ih
          _ ≤ (if x.1 = y.1 then 0 else 1) + runCount (y :: ys) := Nat.le_add_left _ _
    · have hbeq : (x.1 == i) = false := beq_false_of_ne hx
      simp [hbeq]

lemma runCount_dropWhile_lt {k : ℕ} (i : Fin k) :
    ∀ l : List (Fin k × Bool), (∃ p, l.head? = some p ∧ p.1 = i) →
      runCount (l.dropWhile (fun p => p.1 == i)) < runCount l := by
  intro l hl
  induction l with
  | nil => simp at hl
  | cons x xs ih =>
    rcases hl with ⟨p, hp, hpi⟩
    simp only [List.head?_cons, Option.some.injEq] at hp
    subst hp
    simp only [List.dropWhile_cons, hpi, beq_self_eq_true, ↓reduceIte]
    cases xs with
    | nil => simp [runCount]
    | cons y ys =>
      by_cases hy : y.1 = i
      · have hlt := ih ⟨y, rfl, hy⟩
        simp only [runCount, hpi, hy, ↓reduceIte, zero_add]
        exact hlt
      · have hbeq : (y.1 == i) = false := beq_false_of_ne hy
        have hne : x.1 ≠ y.1 := by rw [hpi]; exact Ne.symm hy
        simp only [List.dropWhile_cons, hbeq, Bool.false_eq_true, ↓reduceIte, runCount, hne]
        omega

lemma runCount_dropTrailingColor_le {k : ℕ} (i : Fin k) (l : List (Fin k × Bool)) :
    runCount (dropTrailingColor i l) ≤ runCount l := by
  unfold dropTrailingColor
  rw [runCount_reverse_eq, ← runCount_reverse_eq l]
  exact runCount_dropWhile_le i l.reverse

lemma runCount_dropTrailingColor_lt {k : ℕ} (i : Fin k) (l : List (Fin k × Bool))
    {p : Fin k × Bool} (hp : l.getLast? = some p) (hpi : p.1 = i) :
    runCount (dropTrailingColor i l) < runCount l := by
  unfold dropTrailingColor
  rw [runCount_reverse_eq, ← runCount_reverse_eq l]
  apply runCount_dropWhile_lt i l.reverse
  refine ⟨p, ?_, hpi⟩
  rw [List.head?_reverse, hp]

lemma dropTrailingColor_idempotent_append {k : ℕ} (i : Fin k) (l : List (Fin k × Bool))
    (m : List (Fin k × Bool)) (hm : ∀ p ∈ m, p.1 = i) :
    dropTrailingColor i (l ++ m) = dropTrailingColor i l := by
  unfold dropTrailingColor
  rw [List.reverse_append]
  congr 1
  have haux : ∀ (r : List (Fin k × Bool)), (∀ p ∈ r, p.1 = i) →
      (r ++ l.reverse).dropWhile (fun p => p.1 == i) = l.reverse.dropWhile (fun p => p.1 == i) := by
    intro r hr
    induction r with
    | nil => rfl
    | cons x xs ih =>
      have hx : x.1 = i := hr x (by simp)
      simp only [List.cons_append, List.dropWhile_cons, hx, beq_self_eq_true, ↓reduceIte]
      exact ih (fun p hp => hr p (by simp [hp]))
  exact haux m.reverse (fun p hp => hm p (by simpa using hp))

lemma dropTrailingColor_eq_self {k : ℕ} (i : Fin k) (l : List (Fin k × Bool))
    (hne : ∀ p, l.getLast? = some p → p.1 ≠ i) :
    dropTrailingColor i l = l := by
  unfold dropTrailingColor
  cases hrev : l.reverse with
  | nil =>
    have hnil : l = [] := List.reverse_eq_nil_iff.mp hrev
    simp [hnil]
  | cons x xs =>
    have hx : x.1 ≠ i := hne x (by rw [← List.head?_reverse, hrev]; rfl)
    have hbeq : (x.1 == i) = false := beq_false_of_ne hx
    simp only [List.dropWhile_cons, hbeq, Bool.false_eq_true, ↓reduceIte]
    rw [← hrev, List.reverse_reverse]

/-- Reduced word of `FreeGroup.mk (dropTrailingColor i l)` equals `dropTrailingColor i l` when `l` is reduced. -/
lemma isReduced_dropTrailingColor {k : ℕ} (i : Fin k) {l : List (Fin k × Bool)}
    (hl : FreeGroup.IsReduced l) : FreeGroup.IsReduced (dropTrailingColor i l) := by
  unfold dropTrailingColor
  have hsub : (l.reverse.dropWhile (fun p => p.1 == i)).reverse <+: l := by
    have hsuf : l.reverse.dropWhile (fun p => p.1 == i) <:+ l.reverse := List.dropWhile_suffix _
    rw [← List.reverse_prefix, List.reverse_reverse] at hsuf
    exact hsuf
  rcases hsub with ⟨t, ht⟩
  rw [← ht] at hl
  exact List.IsChain.left_of_append hl

lemma mk_replicate_true {k : ℕ} (j : Fin k) (d : ℕ) :
    FreeGroup.mk (List.replicate d (j, true)) = (gen j) ^ (d : ℤ) := by
  rw [zpow_natCast]
  induction d with
  | zero => simp [FreeGroup.one_eq_mk]
  | succ d ih =>
    rw [List.replicate_succ,
      show FreeGroup.mk ((j, true) :: List.replicate d (j, true)) =
        FreeGroup.mk [(j, true)] * FreeGroup.mk (List.replicate d (j, true)) from rfl,
      ih, pow_succ']
    rfl

lemma mem_takeWhile_prop {α : Type*} {p : α → Bool} {l : List α} {x : α}
    (hx : x ∈ l.takeWhile p) : p x = true := by
  induction l with
  | nil => simp at hx
  | cons y ys ih =>
    rw [List.takeWhile_cons] at hx
    cases hpy : p y with
    | false => simp [hpy] at hx
    | true =>
      simp only [hpy, ↓reduceIte, List.mem_cons] at hx
      rcases hx with rfl | hx'
      · exact hpy
      · exact ih hx'

lemma mk_replicate_false {k : ℕ} (j : Fin k) (d : ℕ) :
    FreeGroup.mk (List.replicate (d + 1) (j, false)) = (gen j) ^ (Int.negSucc d) := by
  induction d with
  | zero =>
    change FreeGroup.mk [(j, false)] = (gen j) ^ (-1 : ℤ)
    rw [zpow_neg_one]
    change FreeGroup.mk [(j, false)] = (FreeGroup.mk [(j, true)])⁻¹
    rw [FreeGroup.inv_mk]
    rfl
  | succ d ih =>
    rw [List.replicate_succ,
      show FreeGroup.mk ((j, false) :: List.replicate (d + 1) (j, false)) =
        FreeGroup.mk [(j, false)] * FreeGroup.mk (List.replicate (d + 1) (j, false)) from rfl,
      ih]
    have h1 : FreeGroup.mk [(j, false)] = (gen j) ^ (-1 : ℤ) := by
      rw [zpow_neg_one]
      change FreeGroup.mk [(j, false)] = (FreeGroup.mk [(j, true)])⁻¹
      rw [FreeGroup.inv_mk]; rfl
    rw [h1, ← zpow_add]
    congr 1
    omega

lemma runCount_toWord_mul_gen_zpow_le {k : ℕ} (g : FreeGen k) (j : Fin k) (n : ℤ) :
    runCount (dropTrailingColor j (g * (gen j) ^ n).toWord) ≤ runCount (dropTrailingColor j g.toWord) := by
  have hred_base : FreeGroup.IsReduced (dropTrailingColor j g.toWord) :=
    isReduced_dropTrailingColor j FreeGroup.isReduced_toWord
  let rev := g.toWord.reverse
  let trail := (rev.takeWhile (fun p => p.1 == j)).reverse
  let baseL := dropTrailingColor j g.toWord
  have hsplit : baseL ++ trail = g.toWord := by
    dsimp [baseL, trail, dropTrailingColor, rev]
    rw [← List.reverse_append, List.takeWhile_append_dropWhile, List.reverse_reverse]
  have htrail_col : ∀ p ∈ trail, p.1 = j := by
    intro p hp
    have hp' : p ∈ rev.takeWhile (fun q => q.1 == j) := by simpa [trail] using hp
    exact beq_iff_eq.mp (mem_takeWhile_prop (p := fun q : Fin k × Bool => q.1 == j) hp')
  have hbase_last : ∀ p, baseL.getLast? = some p → p.1 ≠ j := by
    intro p hp
    dsimp [baseL, dropTrailingColor] at hp
    rw [List.getLast?_reverse] at hp
    have hfalse := List.head?_dropWhile_not (p := fun q : Fin k × Bool => q.1 == j) (l := g.toWord.reverse)
    rw [hp] at hfalse
    simpa using hfalse
  have hmk_pow : ∀ L : List (Fin k × Bool), (∀ p ∈ L, p.1 = j) →
      ∃ e : ℤ, FreeGroup.mk L = (gen j) ^ e := by
    intro L hL
    induction L with
    | nil => exact ⟨0, by simp [FreeGroup.one_eq_mk]⟩
    | cons p ps ih =>
      rcases ih (fun q hq => hL q (by simp [hq])) with ⟨e, he⟩
      have hpj : p.1 = j := hL p (by simp)
      have hcons : FreeGroup.mk (p :: ps) = FreeGroup.mk [p] * FreeGroup.mk ps := rfl
      rw [hcons, he]
      rcases p with ⟨col, b⟩
      dsimp only at hpj
      subst hpj
      cases b with
      | true =>
        refine ⟨1 + e, ?_⟩
        rw [zpow_add, zpow_one]; rfl
      | false =>
        refine ⟨-1 + e, ?_⟩
        rw [zpow_add, zpow_neg_one]
        have hinv : FreeGroup.mk [(col, false)] = (gen col)⁻¹ := by
          change FreeGroup.mk [(col, false)] = (FreeGroup.mk [(col, true)])⁻¹
          rw [FreeGroup.inv_mk]; rfl
        rw [hinv]
  rcases hmk_pow trail htrail_col with ⟨m, hm⟩
  have hg_eq : g = FreeGroup.mk baseL * (gen j) ^ m := by
    calc g = FreeGroup.mk g.toWord := (FreeGroup.mk_toWord).symm
      _ = FreeGroup.mk (baseL ++ trail) := by rw [hsplit]
      _ = FreeGroup.mk baseL * FreeGroup.mk trail := rfl
      _ = FreeGroup.mk baseL * (gen j) ^ m := by rw [hm]
  have hmul : g * (gen j) ^ n = FreeGroup.mk baseL * (gen j) ^ (m + n) := by
    rw [hg_eq, mul_assoc, ← zpow_add]
  have hpow_word : ∀ e : ℤ, ∃ R : List (Fin k × Bool),
      FreeGroup.mk R = (gen j) ^ e ∧ FreeGroup.IsReduced R ∧ (∀ p ∈ R, p.1 = j) := by
    intro e
    cases e with
    | ofNat d =>
      refine ⟨List.replicate d (j, true), mk_replicate_true j d,
        List.isChain_replicate_of_rel _ (by simp), ?_⟩
      intro p hp; rw [List.mem_replicate] at hp; simp [hp.2]
    | negSucc d =>
      refine ⟨List.replicate (d + 1) (j, false), mk_replicate_false j d,
        List.isChain_replicate_of_rel _ (by simp), ?_⟩
      intro p hp; rw [List.mem_replicate] at hp; simp [hp.2]
  rcases hpow_word (m + n) with ⟨R, hRmk, hRred, hRcol⟩
  have hcat_red : FreeGroup.IsReduced (baseL ++ R) := by
    rw [FreeGroup.IsReduced, List.isChain_append]
    refine ⟨hred_base, hRred, fun a ha b hb => ?_⟩
    have ha_ne : a.1 ≠ j := hbase_last a ha
    have hb_eq : b.1 = j := hRcol b (List.mem_of_head? hb)
    intro heq
    exact absurd (heq.trans hb_eq) ha_ne
  have htoWord : (g * (gen j) ^ n).toWord = baseL ++ R := by
    rw [hmul, ← hRmk]
    change (FreeGroup.mk (baseL ++ R)).toWord = baseL ++ R
    rw [FreeGroup.toWord_mk]
    exact FreeGroup.IsReduced.reduce_eq hcat_red
  rw [htoWord, dropTrailingColor_idempotent_append j baseL R hRcol,
    dropTrailingColor_eq_self j baseL hbase_last]

lemma toWord_mul_gen_zpow_of_ne_last {k : ℕ} (g : FreeGen k) (j : Fin k) (n : ℕ+)
    (hne : ∀ p, g.toWord.getLast? = some p → p.1 ≠ j) :
    (g * (gen j) ^ (n : ℤ)).toWord = g.toWord ++ List.replicate (n : ℕ) (j, true) := by
  have hpow : (gen j) ^ (n : ℤ) = FreeGroup.mk (List.replicate (n : ℕ) (j, true)) :=
    (mk_replicate_true j (n : ℕ)).symm
  have hcat_red : FreeGroup.IsReduced (g.toWord ++ List.replicate (n : ℕ) (j, true)) := by
    rw [FreeGroup.IsReduced, List.isChain_append]
    refine ⟨FreeGroup.isReduced_toWord, List.isChain_replicate_of_rel _ (by simp), fun a ha b hb => ?_⟩
    have ha_ne : a.1 ≠ j := hne a ha
    have hb_eq : b.1 = j := by
      have hmem := List.mem_of_head? hb
      rw [List.mem_replicate] at hmem
      simp [hmem.2]
    intro heq
    exact absurd (heq.trans hb_eq) ha_ne
  have heq : g * (gen j) ^ (n : ℤ) = FreeGroup.mk (g.toWord ++ List.replicate (n : ℕ) (j, true)) := by
    conv_lhs => rw [hpow, ← FreeGroup.mk_toWord (x := g)]
    rfl
  rw [heq, FreeGroup.toWord_mk]
  exact FreeGroup.IsReduced.reduce_eq hcat_red

lemma rootOmitPreimage_some_iff {k : ℕ} (hk : 2 ≤ k) (c : Coord k) (g : FreeGen k) (n : ℕ+) :
    rootOmitPreimage hk c = some (g, n) ↔
      c = rootOmitCoord hk g n := by
  constructor
  · intro h
    unfold rootOmitPreimage at h
    dsimp only at h
    split_ifs at h with hpos hcond
    simp only [Option.some.injEq] at h
    have hg : FreeGroup.mk (c.2.toWord.reverse.dropWhile (fun p => p.1 == c.1)).reverse = g :=
      congrArg Prod.fst h
    have hn : (⟨(c.2.toWord.reverse.takeWhile (fun p => p.1 == c.1)).length, hpos⟩ : ℕ+) = n :=
      congrArg Prod.snd h
    simp only [Bool.and_eq_true, List.all_eq_true, beq_iff_eq] at hcond
    rcases hcond with ⟨hall, hcol⟩
    set rev := c.2.toWord.reverse
    set trail := rev.takeWhile (fun p => p.1 == c.1)
    set baseL := (rev.dropWhile (fun p => p.1 == c.1)).reverse
    have hsplit : baseL ++ trail.reverse = c.2.toWord := by
      dsimp [baseL, trail, rev]
      rw [← List.reverse_append, List.takeWhile_append_dropWhile, List.reverse_reverse]
    have htrail_eq : trail.reverse = List.replicate (n : ℕ) (c.1, true) := by
      apply List.eq_replicate_iff.mpr
      refine ⟨by rw [List.length_reverse]; exact congrArg PNat.val hn, fun p hp => ?_⟩
      have hp' : p ∈ trail := by simpa using hp
      have h1 : p.1 = c.1 := beq_iff_eq.mp (mem_takeWhile_prop (p := fun q : Fin k × Bool => q.1 == c.1) hp')
      have h2 : p.2 = true := hall p hp'
      exact Prod.ext h1 h2
    have hpow : FreeGroup.mk (List.replicate (n : ℕ) (c.1, true)) = (gen c.1) ^ (n : ℤ) :=
      mk_replicate_true c.1 (n : ℕ)
    have hc2 : c.2 = g * (gen c.1) ^ (n : ℤ) := by
      rw [← hg, ← hpow, ← htrail_eq]
      calc c.2 = FreeGroup.mk c.2.toWord := (FreeGroup.mk_toWord).symm
        _ = FreeGroup.mk (baseL ++ trail.reverse) := by rw [hsplit]
        _ = FreeGroup.mk baseL * FreeGroup.mk trail.reverse := rfl
    rw [hg] at hcol
    unfold rootOmitCoord
    exact Prod.ext hcol.symm (by rw [hc2, hcol])
  · intro hc
    subst hc
    unfold rootOmitCoord rootOmitPreimage
    dsimp only
    have hne : ∀ p, g.toWord.getLast? = some p → p.1 ≠ rootChildColor hk g :=
      fun p hp => (rootChildColor_ne_last hk hp).symm
    have hw := toWord_mul_gen_zpow_of_ne_last g (rootChildColor hk g) n hne
    rw [hw, List.reverse_append, List.reverse_replicate]
    set i := rootChildColor hk g with hi
    have htake : (List.replicate (n : ℕ) (i, true) ++ g.toWord.reverse).takeWhile (fun p => p.1 == i) =
        List.replicate (n : ℕ) (i, true) := by
      have haux : ∀ d : ℕ, (List.replicate d (i, true) ++ g.toWord.reverse).takeWhile (fun p => p.1 == i) =
          List.replicate d (i, true) := by
        intro d
        induction d with
        | zero =>
          cases hrev : g.toWord.reverse with
          | nil => rfl
          | cons x xs =>
            have hx : x.1 ≠ i := hne x (by rw [← List.head?_reverse, hrev]; rfl)
            simp [beq_false_of_ne hx]
        | succ d ih =>
          rw [List.replicate_succ, List.cons_append, List.takeWhile_cons]
          simp [ih]
      exact haux (n : ℕ)
    have hdrop : (List.replicate (n : ℕ) (i, true) ++ g.toWord.reverse).dropWhile (fun p => p.1 == i) =
        g.toWord.reverse := by
      have haux : ∀ d : ℕ, (List.replicate d (i, true) ++ g.toWord.reverse).dropWhile (fun p => p.1 == i) =
          g.toWord.reverse := by
        intro d
        induction d with
        | zero =>
          cases hrev : g.toWord.reverse with
          | nil => rfl
          | cons x xs =>
            have hx : x.1 ≠ i := hne x (by rw [← List.head?_reverse, hrev]; rfl)
            simp [beq_false_of_ne hx]
        | succ d ih =>
          rw [List.replicate_succ, List.cons_append, List.dropWhile_cons]
          simp [ih]
      exact haux (n : ℕ)
    rw [htake, hdrop, List.reverse_reverse, FreeGroup.mk_toWord, List.length_replicate]
    have hpos : 0 < (n : ℕ) := n.pos
    have hall : (List.replicate (n : ℕ) (i, true)).all (fun p => p.2) = true := by
      rw [List.all_eq_true]; intro p hp; rw [List.mem_replicate] at hp; simp [hp.2]
    have hbeqi : (rootChildColor hk g == i) = true := by rw [← hi]; simp
    simp only [hpos, ↓reduceDIte, hall, Bool.true_and, hbeqi, ↓reduceIte, Option.some.injEq]
    exact Prod.ext rfl (PNat.eq rfl)

lemma coordDepth_rootOmitCoord {k : ℕ} (hk : 2 ≤ k) (g : FreeGen k) (n : ℕ+) :
    coordDepth (rootOmitCoord hk g n) = runCount g.toWord := by
  unfold coordDepth rootOmitCoord
  dsimp only
  have hne : ∀ p, g.toWord.getLast? = some p → p.1 ≠ rootChildColor hk g :=
    fun p hp => (rootChildColor_ne_last hk hp).symm
  rw [toWord_mul_gen_zpow_of_ne_last g (rootChildColor hk g) n hne,
    dropTrailingColor_idempotent_append _ _ _ (fun p hp => by rw [List.mem_replicate] at hp; simp [hp.2]),
    dropTrailingColor_eq_self _ _ hne]

/-- Two-level termination weight for `rootRecover`. -/
def rootRank {k : ℕ} (hk : 2 ≤ k) (c : Coord k) : ℕ :=
  2 * coordDepth c + if (rootOmitPreimage hk c).isSome then 1 else 0

lemma rootRank_lt_of_ne {k : ℕ} (hk : 2 ≤ k) {c : Coord k} {g : FreeGen k} {n : ℕ+}
    (hpre : rootOmitPreimage hk c = some (g, n)) {j : Fin k} (hj : j ≠ c.1) :
    rootRank hk (j, g * (gen j) ^ (n : ℤ)) < rootRank hk c := by
  have hc : c = rootOmitCoord hk g n := (rootOmitPreimage_some_iff hk c g n).mp hpre
  have hdep_c : coordDepth c = runCount g.toWord := by rw [hc, coordDepth_rootOmitCoord]
  have hrank_c : rootRank hk c = 2 * runCount g.toWord + 1 := by
    unfold rootRank; rw [hdep_c, hpre]; rfl
  rw [hrank_c]
  by_cases hlast : ∃ p, g.toWord.getLast? = some p ∧ p.1 = j
  · rcases hlast with ⟨p, hp, hpi⟩
    have hlt1 : coordDepth (j, g * (gen j) ^ (n : ℤ)) ≤ runCount (dropTrailingColor j g.toWord) :=
      runCount_toWord_mul_gen_zpow_le g j (n : ℤ)
    have hlt2 : runCount (dropTrailingColor j g.toWord) < runCount g.toWord :=
      runCount_dropTrailingColor_lt j g.toWord hp hpi
    unfold rootRank
    split_ifs <;> omega
  · have hlast' : ∀ p, g.toWord.getLast? = some p → p.1 ≠ j := fun p hp heq => hlast ⟨p, hp, heq⟩
    have hle : coordDepth (j, g * (gen j) ^ (n : ℤ)) ≤ runCount g.toWord :=
      le_trans (runCount_toWord_mul_gen_zpow_le g j (n : ℤ)) (runCount_dropTrailingColor_le j g.toWord)
    have hpre_none : rootOmitPreimage hk (j, g * (gen j) ^ (n : ℤ)) = none := by
      cases hq : rootOmitPreimage hk (j, g * (gen j) ^ (n : ℤ)) with
      | none => rfl
      | some gn =>
        rcases gn with ⟨g', n'⟩
        have heq := (rootOmitPreimage_some_iff hk _ g' n').mp hq
        unfold rootOmitCoord at heq
        have hj' : j = rootChildColor hk g' := congrArg Prod.fst heq
        have hmul' : g * (gen j) ^ (n : ℤ) = g' * (gen (rootChildColor hk g')) ^ (n' : ℤ) :=
          congrArg Prod.snd heq
        rw [← hj'] at hmul'
        have hlast2 : ∀ p, g'.toWord.getLast? = some p → p.1 ≠ j := fun p hp => by
          rw [hj']; exact (rootChildColor_ne_last hk hp).symm
        have hw1 := toWord_mul_gen_zpow_of_ne_last g j n hlast'
        have hw2 := toWord_mul_gen_zpow_of_ne_last g' j n' hlast2
        have hweq : g.toWord ++ List.replicate (n : ℕ) (j, true) =
            g'.toWord ++ List.replicate (n' : ℕ) (j, true) := by
          rw [← hw1, ← hw2, hmul']
        have hdrop1 : dropTrailingColor j (g.toWord ++ List.replicate (n : ℕ) (j, true)) = g.toWord := by
          rw [dropTrailingColor_idempotent_append _ _ _ (fun p hp => by rw [List.mem_replicate] at hp; simp [hp.2]),
            dropTrailingColor_eq_self _ _ hlast']
        have hdrop2 : dropTrailingColor j (g'.toWord ++ List.replicate (n' : ℕ) (j, true)) = g'.toWord := by
          rw [dropTrailingColor_idempotent_append _ _ _ (fun p hp => by rw [List.mem_replicate] at hp; simp [hp.2]),
            dropTrailingColor_eq_self _ _ hlast2]
        have hgeq : g = g' := by
          have htw : g.toWord = g'.toWord := by rw [← hdrop1, hweq, hdrop2]
          rw [← FreeGroup.mk_toWord (x := g), htw, FreeGroup.mk_toWord]
        subst hgeq
        have hci : c.1 = rootChildColor hk g := by rw [hc]; rfl
        exact absurd (hj'.trans hci.symm) hj
    unfold rootRank
    rw [hpre_none]
    simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte, add_zero]
    omega

/-- Explicit recursive recovery of `x : SignSpace k` from parities `p` and retained signs `r`. -/
def rootRecover {k : ℕ} (hk : 2 ≤ k) (p : FreeGen k → ℕ+ → Sign) (r : RootRetained hk → Sign)
    (c : Coord k) : Sign :=
  match hpre : rootOmitPreimage hk c with
  | none => r ⟨c, hpre⟩
  | some (g, n) =>
    p g n + ∑ j : Fin k, if hj : j = c.1 then 0 else
      have _ : rootRank hk (j, g * (gen j) ^ (n : ℤ)) < rootRank hk c :=
        rootRank_lt_of_ne hk hpre hj
      rootRecover hk p r (j, g * (gen j) ^ (n : ℤ))
termination_by rootRank hk c

/-- Splitting `x : SignSpace k` into positive parities and retained signs. -/
def rootSplit {k : ℕ} (hk : 2 ≤ k) (x : SignSpace k) :
    (FreeGen k → ℕ+ → Sign) × (RootRetained hk → Sign) :=
  (parityMap x, fun c => x c.1)

lemma measurable_rootRecover_coord {k : ℕ} (hk : 2 ≤ k) (c : Coord k) :
    Measurable (fun pr : (FreeGen k → ℕ+ → Sign) × (RootRetained hk → Sign) =>
      rootRecover hk pr.1 pr.2 c) := by
  induction hr : rootRank hk c using Nat.strong_induction_on generalizing c with
  | _ m ih =>
    unfold rootRecover
    split
    · rename_i hpre
      exact (measurable_pi_apply _).comp measurable_snd
    · rename_i g n hpre
      let Ω := (FreeGen k → ℕ+ → Sign) × (RootRetained hk → Sign)
      have hadd : ∀ (f₁ f₂ : Ω → Sign),
          Measurable f₁ → Measurable f₂ → Measurable (fun a => f₁ a + f₂ a) :=
        fun f₁ f₂ hf₁ hf₂ =>
          (measurable_of_countable (fun pq : Sign × Sign => pq.1 + pq.2)).comp (hf₁.prodMk hf₂)
      have hsum : ∀ (s : Finset (Fin k)) (F : Fin k → Ω → Sign),
          (∀ j ∈ s, Measurable (F j)) → Measurable (fun a => ∑ j ∈ s, F j a) := by
        intro s F hF
        classical
        induction s using Finset.induction_on with
        | empty => simp
        | insert a s ha ih =>
          have hstep : (fun x => ∑ j ∈ insert a s, F j x) =
              fun x => F a x + ∑ j ∈ s, F j x := by
            funext x; exact Finset.sum_insert ha
          rw [hstep]
          exact hadd _ _ (hF a (Finset.mem_insert_self a s))
            (ih fun j hj => hF j (Finset.mem_insert_of_mem hj))
      refine hadd _ _ (show Measurable (fun pr : Ω => pr.1 g n) from
        (measurable_pi_apply (a := n)).comp ((measurable_pi_apply (a := g)).comp measurable_fst)) ?_
      refine hsum Finset.univ _ fun j _ => ?_
      by_cases hj : j = c.1
      · simp only [hj, ↓reduceDIte]; exact measurable_const
      · simp only [hj, ↓reduceDIte]
        have hlt : rootRank hk (j, g * (gen j) ^ (n : ℤ)) < m := by
          rw [← hr]; exact rootRank_lt_of_ne hk hpre hj
        exact ih _ hlt _ rfl

lemma measurable_rootRecover {k : ℕ} (hk : 2 ≤ k) :
    Measurable (fun pr : (FreeGen k → ℕ+ → Sign) × (RootRetained hk → Sign) =>
      rootRecover hk pr.1 pr.2) :=
  Measurable.of_eval fun c => measurable_rootRecover_coord hk c

/-- The probability measure `μ_k` on `SignSpace k`, pushing forward `parityLaw k ⊗ fairProd`
along the explicit root-tree isomorphism `rootRecover`. -/
noncomputable def mu {k : ℕ} (hk : 2 ≤ k) : Measure (SignSpace k) :=
  Measure.map (fun pr => rootRecover hk pr.1 pr.2)
    ((parityLaw k).prod (fairProd (RootRetained hk)))

instance instIsProbabilityMu {k : ℕ} (hk : 2 ≤ k) : IsProbabilityMeasure (mu hk) := by
  constructor
  rw [mu, Measure.map_apply (measurable_rootRecover hk) MeasurableSet.univ,
    Set.preimage_univ, measure_univ]

/-- Non-vacuous witness for `k = 2`: `SignSpace 2` is a `StandardBorelSpace`, `mu` is a
probability measure, and the two generators `gen 0 ≠ gen 1` are distinct nonidentity elements. -/
lemma witness_k2_nonvacuous :
    (mu (k := 2) (by omega)) Set.univ = 1 ∧
    gen (k := 2) ⟨0, by omega⟩ ≠ gen (k := 2) ⟨1, by omega⟩ ∧
    gen (k := 2) ⟨0, by omega⟩ ≠ 1 := by
  refine ⟨measure_univ, ?_, ?_⟩
  · intro h
    have h0 := FreeGroup.of_injective h
    exact absurd (congrArg Fin.val h0) (by decide)
  · intro h
    have hw := congrArg FreeGroup.toWord h
    simp [gen, FreeGroup.toWord_of, FreeGroup.toWord_one] at hw

end FreeGroupErgodic
