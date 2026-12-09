# Verified DR4-PQ: Cryptanalysis of Obscura-PQ Algorand Lattice Ring Privacy (arXiv:2608.22645v1), Four-Splitting Module DualRing Repair & Lean 4 Formalization [Preliminary Work]

> [!WARNING]
> **Status: unreviewed preliminary analysis.** This work has not been peer reviewed, and the original authors have not yet been contacted. The findings, attack models, and benchmark figures may contain errors or overstatements; the C11 baselines are mostly our own reimplementation of the original scheme, and the Lean proofs cover simplified algebraic models, not the full protocol. Corrections from the original authors and the community are welcome via GitHub issues.


[![Lean CI](https://github.com/Tongji708A/verified-dr4-pq/actions/workflows/lean_action_ci.yml/badge.svg?branch=main)](https://github.com/Tongji708A/verified-dr4-pq/actions/workflows/lean_action_ci.yml)

> [!WARNING]
> **Preliminary Work Status Notice**: This repository hosts **preliminary academic research work** (December 2026), including an **unrefereed preliminary working manuscript** ([`paper/DR4-PQ-Preliminary-Draft.pdf`](paper/DR4-PQ-Preliminary-Draft.pdf)), reproducible native C11 lattice linkable ring-signature cryptanalysis and benchmark code ([`experiments/dr4_pq_eval.c`](experiments/dr4_pq_eval.c)), and mechanized Lean 4.31.0 formal proofs ([`VerifiedDR4PQ/`](VerifiedDR4PQ)). All theoretical analyses, protocol specifications, and empirical measurements represent ongoing preliminary research that has **not yet undergone peer review** and may be revised in subsequent versions.

> [!NOTE]
> **Mandatory Disclaimer & Original Authors' Rights Notice**: All rights, intellectual property, protocol designs, any applicable patent rights, and academic credit for external baseline constructions analyzed in this repository—specifically *Obscura-PQ: Post-Quantum Privacy-Preserving Protocol for the Algorand Blockchain Using Lattice-Based Linkable Ring Signatures* ([arXiv:2608.22645v1](https://arxiv.org/abs/2608.22645)) by Navid Azimi—belong **exclusively to their respective original authors and rightsholders**. This repository is an independent, non-commercial academic effort provided strictly **"AS IS"**, without warranty of any kind, express or implied, for academic research and educational verification only; it claims no ownership, endorsement, affiliation, or license over any external work, and is not intended for production financial or smart-contract deployment without independent security review.

---

## Preliminary Working Paper & Reproducible Artifacts

- **Preliminary Manuscript PDF**: [**`paper/DR4-PQ-Preliminary-Draft.pdf`**](paper/DR4-PQ-Preliminary-Draft.pdf) — *Four-Splitting Module DualRing for Post-Quantum Blockchain Privacy via Zero-Divisor Double-Spend Cryptanalysis* by Hao Xu (College of Electronic and Information Engineering, Tongji University, December 2026, Preliminary Working Draft).
- **LaTeX Source & Vector Figures**: [`paper/main.tex`](paper/main.tex), [`paper/refs.bib`](paper/refs.bib), [`paper/figures/fig_dr4_pq_eval.pdf`](paper/figures/fig_dr4_pq_eval.pdf).
- **Self-Contained Native C11 `Obscura-PQ` Cryptanalysis & `DR4-PQ` 4-Splitting Module DualRing Benchmark Suite**: [`experiments/dr4_pq_eval.c`](experiments/dr4_pq_eval.c) and [`experiments/benchmark_results.json`](experiments/benchmark_results.json) (compiled via `clang 22.1.4 -O3 -std=c11`).
- **Zero-`sorry` Lean 4.31.0 Formalization**: [`VerifiedDR4PQ/`](VerifiedDR4PQ) (`28` machine-checked declarations pinned to `Lean 4.31.0` + `mathlib v4.31.0`, audited in [`VerifiedDR4PQ/Audit/Axioms.lean`](VerifiedDR4PQ/Audit/Axioms.lean)).

---

## What Problems Were Identified in `arXiv:2608.22645v1` (`Obscura-PQ`) & How We Improved Them in `DR4-PQ`

While mechanizing the linkability, unforgeability, and smart-contract verification claims of `Obscura-PQ` ([arXiv:2608.22645v1](https://arxiv.org/abs/2608.22645)), we uncovered **four algebraic, statistical, and smart-contract pipeline vulnerabilities**, and constructed **`DR4-PQ`** (*Four-Splitting Module-Lattice DualRing*) to resolve all four while expanding Algorand single-box ring capacity by **`35.9×`**:

1. **`ATK-1` — `6.29`-Million-Way Zero-Divisor Infinite Double-Spend & Complete Pool Drain on One Honest Coin (Refutes `Theorem 4`, `Corollary 2`, and `Remark 1`)**:
   - **Problem in `Obscura-PQ`**: Over `R_q = Z_12289[X]/(X^512 + 1) ~= F_12289^512`, full linear splitting causes every random sparse ternary challenge `chi_pi` (`w = 48`) to vanish at any target NTT coordinate `j*` with non-negligible probability `1/12,289`. Perturbing a single NTT coordinate of an honest coin's serial number `sn_hat^(j*, delta) = sn_hat_hon + delta * e_j* (mod 12289)` yields **`512 * 12,288 = 6,291,456` distinct valid nullifiers** (and `12289^512 - 1` total ring perturbations) for **one single deposit**. Grinding mask randomness off-chain until `chi_hat_pi[j*] == 0 (mod 12289)` annihilates `chi_hat_pi (*) delta * e_j* = 0` while preserving honest response norms! Across `100` honest coins (`5` forged extra withdrawals each), our C11 exploit achieved **`500/500` (`100.0%`) verified double-spends** with **`500/500` (`100.0%`) distinct SHA-256 nullifiers** in **`12481.25` mean Fiat–Shamir queries** (**`975.50` ms** per extra withdrawal on one CPU core). Forking-Lemma rewinding in `Theorem 4` fails because both forked transcripts lie in the `1/12,289`-dense zero-divisor locus `chi_hat_pi[j*] = chi'_hat_pi[j*] = 0 => barChi_hat[j*] = 0`.
   - **Improvement in `DR4-PQ`**: Selects the **4-splitting prime `q = 4,194,329 = 2^22 + 25`** (`gcd(q - 1, 1024) = 8`, `ord_1024(q) = 128`) so `X^512 + 1` splits into **4 irreducible degree-128 factors** of norm `q^128`. By Parseval + AM–GM (`four_split_algebraic_norm_excludes_zero_divisors`), every nonzero challenge or challenge difference (`||barChi||_2^2 <= 192`) satisfies `1 <= |N(barChi)| <= 36,864^128 < 4,194,329^128 = q^128`, guaranteeing **100% unconditional invertibility (`barChi in R_q^x`)** (`500/500` verified via exact `F_q[X]` polynomial GCD; **`0/500` zero-divisor double-spends**).

2. **`ATK-2` — `O(1)` Refutation of Ring-SIS (`Assumption 1` = `0.0` Bits) & Unverified Zero-Subspace Deposit Forgery (Refutes `Assumption 1`, Vacates `Theorem 2` & `Lemma 2`)**:
   - **Problem in `Obscura-PQ`**: Setting per-response squared-norm bound `beta^2 = 4.2e9` (`beta ~= 64,807.4 > 5.27 * q`, `2 * beta ~= 129,615 > 10.54 * q`) places the trivial deterministic lattice vector `f* = (q, 0, 0)` strictly inside the acceptance ball (`||f*||_2^2 = 151,019,521 < beta^2 / 27.8`), solving `Assumption 1` in `O(1)` time (`0.0` bits of Ring-SIS security; `500/500` shifted-opening collisions `k + q * e_0`). Furthermore, single-ring `(n=512, q=12289, eta=2)` provides only `92.9` classical / `84.3` quantum bits of Ring-LWE, and `deposit` accepts arbitrary raw `NTT(C)` without an opening proof, letting `deposit(NTT(C) = 0)` withdraw with zero secret key (`500/500`).
   - **Improvement in `DR4-PQ`**: Instantiates **module rank `k_mod = 2`** with `sigma_y = 14,000`, `beta_tot = 869,074`, and **`B_SIS = 1,740,148 < q = 4,194,329`** (`B_SIS < q / 2.41`, blocking `500/500` shifted-`q` openings, with native 64-bit safety `q^2 < 2^44 < 2^64`), achieving **`131.1` classical / `119.0` quantum bits of Module-LWE** and **`150.7` classical / `136.7` quantum bits of Module-SIS**, independent secret error `e` (standard-model Module-LWE), verified deposits, and exact `barChi^-1` linkability even in rings containing arbitrary malicious decoys (`dr4_invertible_fork_forces_unique_serial_number_with_malicious_decoys`).

3. **`ATK-3` — Omitted Gaussian Rejection Tail Asymmetry & Quadratic Norm Bias (Violates `Section 7.3` Zero-Knowledge & `Theorem 3` Signer Ambiguity)**:
   - **Problem in `Obscura-PQ`**: Section 7.3 omits Lyubashevsky's Gaussian ratio test, clipping true-signer norms to `<= beta^2` while leaving decoy responses unconditioned (`Delta_TV > 0`) and leaving quadratic shift bias `E[||y + v||_2^2] = E[||y||_2^2] + ||v||_2^2` (`SNR Z ~= sqrt(3 n M w) / varsigma` in full-key-exposure Signer Ambiguity).
   - **Improvement in `DR4-PQ`**: Implements a 62-bit exact CDT discrete Gaussian sampler (`sigma_y = 14,000`) with **full joint Lyubashevsky rejection sampling** (`M = 1.905`, empirical mean **`1.940` attempts**, `500/500` honest completeness), making responses statistically independent of `(k, s, e, pi)`.

4. **`ATK-4` — Deterministic `"p" || sn*` Box-Squatting & `0.001`-ALGO Phase-0 Context-Poisoning Censorship (`1,828r×` Fee Griefing)**:
   - **Problem in `Obscura-PQ`**: Table 3 keys transient withdrawal boxes deterministically by `sn*` (`"p" || sn*`, `"s" || sn*`) and omits sender checks on `prep_ntt`. Pre-allocating `"p" || sn*` blocks `init_proof` (`500/500`), while racing `prep_ntt(phase = 0)` with poisoned `mu_adv != mu_hon` costs `0.001` ALGO and guarantees closure revert after the victim wastes `1,828r` inner opcode-budget fees (`500/500`).
   - **Improvement in `DR4-PQ`**: Scopes transient pipeline box keys as **`("p", funder, nonce)`** (`funder = tx.sender`), gates every `prep_phase` call on `tx.sender == box.funder`, and touches global `"n" || sn*` only atomically upon verified payout (`500/500 = 100.0%` censorship resistance).

---

## What We Accomplished & Native C11 Benchmark Summary

| Metric / Ring Configuration | Baseline `Obscura-PQ` (`arXiv:2608.22645v1`) | Proposed `DR4-PQ` |
|---|---:|---:|
| Zero-Divisor Extra Double-Spends (`ATK-1`, `100` coins × `5`) | `500 / 500` (`100.0%` pool drain, `0.98` s/forge) | `0 / 500` (`0.0%`, `100%` invertible `barChi`) |
| Lattice Hardness (Ring/Module-SIS & Quantum LWE) | `0.0` bits SIS (`(q,0,0)` `< beta`) / `84.3` bits q-LWE | `150.7` bits c-SIS (`136.7` q-SIS) / `119.0` bits q-LWE |
| Algorand Single-`32 KiB`-Box Maximum Ring Size `r_max` | `r_max = 10` (`32,128` B; overflows `r >= 11`) | **`r_max = 359`** (`32,736` B; **`35.9×` larger ring**) |
| Signature Size & Box Payload at `r = 10` | `30,752` B sig / `32,128` B box | **`7,232` B sig (`4.25×` smaller)** / `10,400` B box |
| Signature Size & Box Payload at `r = 256` | `786,464` B sig / `795,712` B box (overflow) | **`15,104` B sig** / **`26,144` B box (fits 1 box!)** |
| Single-Core Native C11 Sign / Verify Time (`r = 10` / `r = 256`) | `0.889` / `0.474` ms (`r=10`; N/A at `r=256`) | `2.168` / `0.838` ms (`r=10`); `22.70` / `8.99` ms (`r=256`) |

### Lean 4.31.0 Mechanized Declaration Map (`28` Zero-`sorry` Theorems)

| Module Focus | Key Declarations | File |
|---|---|---|
| Full linear splitting (`q = 12289`), `6,291,456` single-slot distinct nullifiers per honest coin, zero-slot perturbation annihilation (`chi_pi * delta e_j* = 0`), Forking-Lemma rewinding collapse (`barChi[j*] = 0`), and pool-drain accounting | `obscura_full_splitting_and_single_slot_pool_count`, `forged_sn_injective_across_slots_and_deltas`, `forged_sn_ne_honest_sn`, `zero_slot_challenge_annihilates_perturbation`, `atk1_honest_coin_infinite_double_spend_verifies`, `forking_lemma_challenge_difference_annihilates_delta_sn`, `single_coin_multi_nullifier_drains_pool` | [`ZeroDivisorInfiniteDoubleSpendAttack.lean`](VerifiedDR4PQ/ZeroDivisorInfiniteDoubleSpendAttack.lean) |
| `O(1)` deterministic Ring-SIS break `f* = (q, 0, 0)` with `q^2 = 151,019,521 < beta^2 / 27.8`, non-unique short integer openings `k + q e_0` below `beta^2`, vacuity of Theorem 2 (`Adv^SIS = 1`), unverified zero-subspace deposit forgery, and `2 beta < q` law | `obscura_q_sq_strictly_below_beta_sq`, `trivial_q_vector_breaks_obscura_ring_sis_assumption`, `integer_opening_non_unique_below_verifier_beta`, `sis_reduction_vacuous_when_norm_exceeds_modulus`, `unverified_zero_subspace_deposit_trivially_opens`, `malicious_decoy_bypasses_all_honest_ring_hypothesis`, `non_trivial_sis_requires_two_beta_lt_q` | [`VacuousRingSISAndMaliciousDecoyAttack.lean`](VerifiedDR4PQ/VacuousRingSISAndMaliciousDecoyAttack.lean) |
| Quadratic norm inflation under omitted Gaussian rejection, multi-spend linear secret-key isolation, asymmetric decoy vs. true-index tail support leak (`Delta_TV > 0`), deterministic `"p" || sn*` box squatting, and `1,828r`-fee phase-0 context-poisoning DoS | `symmetric_mask_unrejected_norm_inflation`, `nonzero_secret_shift_strictly_inflates_symmetric_norm`, `multi_spend_challenge_weighted_key_isolation`, `unconditioned_decoy_support_asymmetry`, `deterministic_nullifier_box_squatting_blocks_init_proof`, `permissionless_phase0_context_poisoning_forces_closure_abort`, `phase_poisoning_fee_amplification_bound` | [`UnrejectedResponseKeyLeakageAndPipelineDoS.lean`](VerifiedDR4PQ/UnrejectedResponseKeyLeakageAndPipelineDoS.lean) |
| `DR4-PQ` 4-splitting arithmetic (`q = 4,194,329`, `q^2 < 2^64`, `B_SIS < q / 2.41`), Lyubashevsky–Seiler algebraic norm invertibility (`|N(barChi)| < q^128`), DualRing single-response completeness, exact `barChi^-1` linkability with malicious decoys, standard-model Module-LWE hiding, funder-scoped pipeline isolation, and `35.9x` (`r_max = 359`) single-box AVM capacity | `dr4_modulus_splitting_64bit_and_sis_separation`, `four_split_algebraic_norm_excludes_zero_divisors`, `dr4_dualring_single_response_completeness`, `dr4_invertible_fork_forces_unique_serial_number_with_malicious_decoys`, `independent_error_decouples_commitment_and_serial_number`, `funder_scoped_pipeline_prevents_squatting_and_phase_poisoning`, `dr4_algorand_single_box_ring_capacity_and_compression` | [`FourSplitDualRingModuleRepair.lean`](VerifiedDR4PQ/FourSplitDualRingModuleRepair.lean) |

---

## Open Problems Encountered During Verification & Our Solutions

1. **Kernel Exponentiation & Unary `ZMod` Thresholds in 512-Dimensional Cyclotomic Norm Proofs ([`FourSplitDualRingModuleRepair.lean`](VerifiedDR4PQ/FourSplitDualRingModuleRepair.lean) & [`VacuousRingSISAndMaliciousDecoyAttack.lean`](VerifiedDR4PQ/VacuousRingSISAndMaliciousDecoyAttack.lean))**:
   - **Open Problem During Verification**: Directly evaluating `192 ^ 512` exceeds Lean 4's default `exponentiation.threshold = 256`, while `decide` on `(12289 : ZMod 12289) = 0` triggers expensive unary reduction in `Fin 12289`.
   - **Our Solution**: Factor `512 = 2 * 256` symbolically via `pow_mul` (`192^512 = (192^2)^256 = 36,864^256 < 4,194,329^256 = (q^128)^2`) without raising `exponentiation.threshold`, and discharge modular vanishing in `O(1)` via `ZMod.natCast_self 12289`.
2. **Proving One-More Linkability Without Assuming All Ring Decoys Are Honestly Generated (`FourSplitDualRingModuleRepair.lean`)**:
   - **Open Problem During Verification**: Prior ring-signature reductions (including Theorem 4 of `arXiv:2608.22645v1`) assume *every* commitment in the ring possesses a short opening, which fails on permissionless smart contracts when attackers submit unverified decoy commitments.
   - **Our Solution**: In DualRing sum-of-challenges signing, rewinding exclusively at the target coin index `pi` while holding decoy seeds `{c_i}_{i != pi}` fixed cancels all decoy commitments `sum_{i != pi} chi_i C_i` identically regardless of how `C_i` was formed (`dr4_invertible_fork_forces_unique_serial_number_with_malicious_decoys`).

---

## Verification Guarantees & Build Instructions

- **Zero `sorry` / `admit` / custom `axiom` / `unsafe` / `native_decide`**: Audited by [`VerifiedDR4PQ/Audit/Axioms.lean`](VerifiedDR4PQ/Audit/Axioms.lean).
- **Build & Audit**:
  ```bash
  lake build
  lake env lean VerifiedDR4PQ/Audit/Axioms.lean
  ```
