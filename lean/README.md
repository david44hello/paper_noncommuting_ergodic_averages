<!-- LIVE-LINKS-START -->
**Checked by two separate proof checkers: Lean 4 and nanoda. Statement compared with Comparator.**

**Partial formalization of version 1 of the paper.** This folder proves **Theorem 1.2** (the free-group Bernoulli action of Sections 6 and 7, `FreeGroupErgodic.theorem1_main`; 1 unconditional compared declaration) together with its supporting free-group results unconditionally in Lean 4 (`v4.37.1`) using only Lean's three standard axioms, with no external results assumed, no custom axioms, and no external computer checks. **Missing results:** **Theorem 1.1** (the general noncomplete commutation graph and right-angled Artin group $G_\Gamma$ construction of Sections 3–5, including the single-noncommuting-pair case $F_2 \times \mathbb{Z}^{k-2}$, Proposition 4.2, and the uniform $\max_{v \in \mathcal{V}_N}$ almost-everywhere convergence bound of Section 5) is **not formalized in Lean**.

| Check | What it tells the reader | Result |
| --- | --- | --- |
| Lean 4 | Lean's kernel checked the proof of Theorem 1.2 and all supporting free-group lemmas and propositions (v4.37.1). | Passed |
| nanoda | An independent proof checker accepted the exported proofs. | Passed |
| Comparator | The proved Theorem 1.2 (`FreeGroupErgodic.theorem1_main`) matches its separate Lean statement in `RegistryChallenge.lean`. | Passed |

Blog & proof news: https://mathpreprints.org/u/davegoel/lean/repo/paper_noncommuting_ergodic_averages/
<!-- LIVE-LINKS-END -->

# One Noncommuting Pair Can Make Multiple Ergodic Averages Diverge Almost Everywhere Despite Mixing of All Orders and Norm Convergence

Theorem numbers as in version 1 of the paper.

The paper's link and release details are on the [front page of this repository](https://github.com/david44hello/paper_noncommuting_ergodic_averages).

Dave Goel

## What Is Formalized and What Is Not

Version 1 of the paper contains two main theorems: **Theorem 1.1** (general noncomplete commutation graphs $\Gamma$ and faithful actions of right-angled Artin groups $G_\Gamma$, Sections 3–5) and **Theorem 1.2** (the free-group $F_k$ Bernoulli action, Sections 6–7). This folder formalizes **Theorem 1.2** and its supporting free-group results in Lean 4 (`v4.37.1`) using Mathlib alone, with no third-party Lean libraries outside Mathlib:

- **Formalized — Theorem 1.2 (`FreeGroupErgodic.theorem1_main`, 1 unconditional compared declaration, no custom axioms, no external hypotheses, no own steps assumed):** For every integer `k >= 2`, constructs a standard probability space `(X, mu)` and a measure-preserving left action of the free group `F_k` on generators `s_1, ..., s_k` (with `S_i x = s_i^{-1} x`) such that: (a) the action is mixing of every order, every nonidentity element acts as a Bernoulli transformation, and every nonempty proper coordinate subgroup acts as a Bernoulli shift; (b) ordinary and asymptotically diffuse weighted multiple ergodic averages converge in `L^2(mu)` to the product of the integrals for all bounded Borel-measurable complex `k`-tuples (which immediately yields any nonempty subset `J` of `{1, ..., k}` by setting `f_i = 1` for `i ∉ J`), and for every nonempty proper subset `J` the ordinary subtuple averages converge `mu`-almost everywhere to `∏_{i ∈ J} ∫ f_i dmu`; (c) there exist `{-1, 1}`-valued Borel-measurable functions `f_1, ..., f_k` whose full ordinary averages satisfy `limsup_N A_N = 1` and `liminf_N A_N = -1` almost everywhere.
- **Not formalized — Theorem 1.1 and Sections 3–5:** **Theorem 1.1** (faithful actions of right-angled Artin groups $G_\Gamma$ for arbitrary noncomplete commutation graphs $\Gamma$, including the single-noncommuting-pair case $F_2 \times \mathbb{Z}^{k-2}$), the general-$G_\Gamma$ case of Lemma 3.1, abstract Proposition 3.2 and Lemma 3.3, Section 4 (Remark 4.1 and Proposition 4.2, the priority/competition law), and Section 5 (Proposition 5.1, Lemma 5.2, and the uniform $\max_{v \in \mathcal{V}_N}$ almost-everywhere convergence bound for $\log|\mathcal{V}_N| = o(N)$) are **not formalized in Lean**.
- **Scope notes on supporting library results:** Equation (3.1) and Lemma 6.2 are proved in the library for the explicit free-group measure `mu hk` built from the Section 6 block parity law rather than for a general prescribed parity law. Theorem 1.2 is unaffected and holds unconditionally for every `k >= 2`.

## Statement Map (Version 1 Numbering)

Note on preserved internal names: the Lean declaration names, `RegistryChallenge.lean` comments, and `CLAIM_MAP.tsv` retain the standalone numbering of the free-group formalization (`Theorem 1`, `Lemma 2`, `Equation (1)`, `Proposition 3`, `Corollary 4`, `Lemma 5`, `Proposition 6`, `Proposition 7`), mapped directly to version 1's numbering below.

| Version 1 result | Standalone name in `CLAIM_MAP.tsv` | Lean declaration | Comparator | Summary |
| --- | --- | --- | --- | --- |
| **Theorem 1.2** | Theorem 1 | `FreeGroupErgodic.theorem1_main` | Yes (`RegistryChallenge.lean`) | Full unconditional statement of Theorem 1.2 for every `k >= 2` (`L^2` convergence stated for all bounded `k`-tuples, specializing to any nonempty `J` by setting `f_i = 1` for `i ∉ J`). |
| Lemma 3.1 (free-group case) | Lemma 2 | `FreeGroupErgodic.lemma2_parity_prod_nonconstant` | Library only | Odd-multiplicity boundary nonempty, parity product equals `signChar (parityBoundary D)` and is nonconstant, and `parityBoundary` is injective on `F_k x Z`. |
| Equation (3.1) (for `mu hk`) | Equation (1) | `FreeGroupErgodic.eq1_integral_signChar_boundary` | Library only | Exact moment formula for every sign character `signChar A` under the free-group measure `mu hk` (`eq1_integral_signChar_boundary` and `eq1_integral_signChar_other`). |
| Proposition 6.1 (mixing & weighted `L^2`) | Proposition 3 & Corollary 4 | `FreeGroupErgodic.prop3_mixing_all_orders`, `FreeGroupErgodic.cor4_weighted_L2_convergence` | Library only (included in Theorem 1.2) | Mixing of every order and weighted `L^2(mu hk)` convergence for all bounded `k`-tuples and asymptotically diffuse probability weights. |
| Lemma 6.2 (for `mu hk`) | Lemma 5 | `FreeGroupErgodic.lemma5_subtree_bernoulli` | Library only | Subtree criterion for Bernoulli shift restriction on `(SignSpace k, mu hk)`. |
| Proposition 6.3 | Proposition 6 | `FreeGroupErgodic.prop6_proper_subgroup_bernoulli`, `FreeGroupErgodic.prop6_cyclic_bernoulli_of_ge_three` | Library only (included in Theorem 1.2) | Bernoulli shift action of every proper coordinate subgroup (`k >= 2`), and for `k >= 3` every nonidentity element of `F_k` acts as a Bernoulli transformation. |
| Lemma 6.4 (proper subgroups of `F_k`) | Section 4 proper subtuples | `FreeGroupErgodic.proper_subtuple_ae_convergence` | Library only (included in Theorem 1.2) | Almost-everywhere convergence of ordinary subtuple averages for every proper subset `J` of `{1, ..., k}` and bounded Borel-measurable complex functions. |
| Proposition 7.1 | Proposition 7 | `FreeGroupErgodic.prop7_two_gen_bernoulli` | Library only (included in Theorem 1.2) | For `k = 2`, every nonidentity element of `F_2` acts as a Bernoulli transformation on `(SignSpace 2, mu hk2)`. |

Comparator checks Theorem 1.2 (`FreeGroupErgodic.theorem1_main`) directly against the standalone Mathlib-only specification [RegistryChallenge.lean](RegistryChallenge.lean). All free-group results above are exported by [FreeGroupErgodic/Paper/Statements.lean](FreeGroupErgodic/Paper/Statements.lean) and depend only on Lean's three standard axioms as checked by [PrintAxioms.lean](PrintAxioms.lean). See [CLAIM_MAP.tsv](CLAIM_MAP.tsv) for the preserved standalone claim table and [WHAT_TO_READ.md](WHAT_TO_READ.md) for the proof guide and module map.

## Verification

Install Lean 4 (`v4.37.1`) via `elan` and run from this directory:

```bash
lake build && lake env lean PrintAxioms.lean && lake --no-cache comparator
```

Expected output: `lake build` succeeds with zero errors and zero `sorry` in `FreeGroupErgodic` and `RegistrySolution`; `PrintAxioms.lean` lists only Lean's three standard axioms for every theorem; and `lake --no-cache comparator` ends with `Your solution is okay!`.

## Rights

Copyright (C) Dave Goel 2026–now. All rights reserved. See `../LICENSE`.
