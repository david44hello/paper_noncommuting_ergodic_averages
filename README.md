# One Noncommuting Pair Can Make Multiple Ergodic Averages Diverge Almost Everywhere Despite Mixing of All Orders and Norm Convergence

**Author:** Dave Goel ([ORCID 0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Version:** `v1` (2026-12-30)  
**Permanent record:** https://mathpreprints.org/VSJQZ.RBSDS  
**Preprint (Zenodo, v1):** https://doi.org/10.5281/zenodo.25773886  
**All versions (Zenodo):** https://doi.org/10.5281/zenodo.25773885

## Abstract

For every k ≥ 2 we construct probability-preserving automorphisms S_1, …, S_k with exactly one noncommuting pair and the following properties. The action of the group they generate is mixing of all orders. For all bounded functions f_1, …, f_k the averages over 1 ≤ n ≤ N of the products f_1(S_1^n x) ⋯ f_k(S_k^n x) converge in L² to the product of the integrals, and the same holds for every sequence of probability weights whose largest atom tends to zero. For every nonempty proper subset of the maps the ordinary averages converge almost everywhere for all bounded functions. Yet for one k-tuple of functions with values ±1 the full ordinary averages have upper limit 1 and lower limit −1 almost everywhere. So neither mixing of all orders nor norm convergence for all bounded functions forces pointwise convergence once a single commutation is missing. More generally, we realize every noncomplete commutation graph by a faithful action of its right-angled Artin group with these properties. For the free group on k generators we construct a second action that is mixing of all orders, with the same convergence in L² and the same convergence and divergence of the ordinary averages. In it every nonidentity element is a Bernoulli transformation, and every nonempty proper subset of the generators generates a Bernoulli action.

## Lean 4 verification

**Partial formalization of version 1 of the paper.**

- **Lean 4 source:** https://github.com/david44hello/paper_noncommuting_ergodic_averages/tree/main/lean
- **Scope:** Proves **Theorem 1.2** (the free-group `F_k` Bernoulli action of Sections 6 and 7, `FreeGroupErgodic.theorem1_main`; 1 unconditional compared declaration) together with its supporting free-group results unconditionally in Lean 4 (`v4.37.1`) using Mathlib alone, checked by Lean 4, `nanoda`, and `lake comparator` with no custom axioms, no external results assumed, and no external computer checks.
- **Not formalized:** **Theorem 1.1** (the general noncomplete commutation graph and right-angled Artin group `G_Γ` construction of Sections 3–5, including the single-noncommuting-pair case `F_2 × ℤ^{k-2}`, Remark 4.1 and Proposition 4.2, and Section 5) is **not formalized in Lean**. See [`lean/README.md`](lean/README.md) and [`lean/WHAT_TO_READ.md`](lean/WHAT_TO_READ.md) for the statement map and verification commands.

## Contents

- `paper/noncommuting_ergodic_averages_v1.pdf`: the paper (v1, 12 pages).
- `paper/noncommuting_ergodic_averages_v1.tex`: its LaTeX source.
- `lean/`: partial Lean 4 formalization covering Theorem 1.2 and Sections 6–7.
- `LICENSE`: copyright and license terms.
- `SHA256SUMS`: checksums of the files.

## License

- The paper (`paper/`), Lean formalization (`lean/`), and documentation: Copyright (C) Dave Goel 2026–now. All rights reserved. See [`LICENSE`](LICENSE).

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v1`** — [`timestamps/v1/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_noncommuting_ergodic_averages/blob/main/timestamps/v1/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v1/SHA256SUMS.txt`](https://github.com/david44hello/paper_noncommuting_ergodic_averages/blob/main/timestamps/v1/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-30 01:48:06 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #982237** (`2026-12-30 01:50:25 UTC`)
- **`lean_v1`** — [`timestamps/lean_v1/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_noncommuting_ergodic_averages/blob/main/timestamps/lean_v1/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/lean_v1/SHA256SUMS.txt`](https://github.com/david44hello/paper_noncommuting_ergodic_averages/blob/main/timestamps/lean_v1/SHA256SUMS.txt) (23 files: `lean/`) | RFC 3161 (DigiCert): `2026-12-30 02:03:11 UTC` (verified) | Bitcoin (OpenTimestamps): Pending Bitcoin confirmation (submitted `2026-12-30 02:03 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
