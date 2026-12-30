-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FreeGroupErgodic.MainTheorem
public import FreeGroupErgodic.SubtupleAE
public import FreeGroupErgodic.TwoGenBernoulli

/-!
# Public Statements Interface

Unified entry point exporting all numbered results of
*Pointwise divergence despite mixing of all orders and norm convergence of multiple ergodic
averages* (version 1):
- **Theorem 1** (`FreeGroupErgodic.theorem1_main`, also compared via `RegistryChallenge.lean`)
- **Lemma 2** (`FreeGroupErgodic.lemma2_parity_prod_nonconstant`,
  `FreeGroupErgodic.parityBoundary_nonempty`, `FreeGroupErgodic.parityBoundary_injective`)
- **Equation (1)** (`FreeGroupErgodic.eq1_integral_signChar_boundary`,
  `FreeGroupErgodic.eq1_integral_signChar_other`)
- **Proposition 3** (`FreeGroupErgodic.prop3_mixing_all_orders`)
- **Corollary 4** (`FreeGroupErgodic.cor4_weighted_L2_convergence`)
- **Lemma 5** (`FreeGroupErgodic.lemma5_subtree_bernoulli`)
- **Proposition 6** (`FreeGroupErgodic.prop6_proper_subgroup_bernoulli`,
  `FreeGroupErgodic.prop6_cyclic_bernoulli_of_ge_three`)
- **Section 4 Proper Subtuple A.E. Convergence** (`FreeGroupErgodic.proper_subtuple_ae_convergence`)
- **Proposition 7** (`FreeGroupErgodic.prop7_two_gen_bernoulli`)
-/
