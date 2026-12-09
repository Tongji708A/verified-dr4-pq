# Verified DR4-PQ: Notes on Proof and Specification Gaps in Obscura-PQ (`arXiv:2608.22645v1`) and a Candidate Module-Lattice Repair [Preliminary Work]

> [!WARNING]
> **Status: unreviewed preliminary analysis.** This work has not been peer reviewed, and the original authors have not yet been contacted. The findings, attack models, and benchmark figures may contain errors or overstatements; the C11 baselines are mostly our own reimplementation of the original scheme, and the Lean proofs cover simplified algebraic models, not the full protocol. Corrections from the original authors and the community are welcome via GitHub issues.

[![Lean CI](https://github.com/Tongji708A/verified-dr4-pq/actions/workflows/lean_action_ci.yml/badge.svg?branch=main)](https://github.com/Tongji708A/verified-dr4-pq/actions/workflows/lean_action_ci.yml)

> [!NOTE]
> **Disclaimer & Original Authors' Rights Notice**: All rights, intellectual property, protocol designs, any applicable patent rights, and academic credit for external baseline constructions analyzed in this repository—specifically *Obscura-PQ: Post-Quantum Privacy-Preserving Protocol for the Algorand Blockchain Using Lattice-Based Linkable Ring Signatures* ([`arXiv:2608.22645v1`](https://arxiv.org/abs/2608.22645)) by Navid Azimi—belong **exclusively to their respective original author and rightsholders**. This repository is an independent, non-commercial academic effort by Hao Xu (College of Electronic and Information Engineering, Tongji University, `hxu@tongji.edu.cn`), provided strictly **"AS IS"**, without warranty of any kind, express or implied, for academic research and educational discussion only. It claims no ownership, endorsement, affiliation, or license over any external work, and is not intended for production financial or smart-contract deployment.

---

## Overview

*Obscura-PQ* ([`arXiv:2608.22645v1`](https://arxiv.org/abs/2608.22645)) is a post-quantum fixed-denomination privacy-pool protocol for Algorand built over the fully splitting Falcon-512 cyclotomic ring $\mathcal{R}_q = \mathbb{Z}_{12289}[X]/(X^{512}+1)$ so that an on-chain phase machine can verify commitment-and-serial-number linkable ring signatures directly in the number-theoretic transform ($\mathsf{NTT}$) domain.

This repository archives an unrefereed preliminary technical note ([`paper/DR4-PQ-Preliminary-Draft.pdf`](paper/DR4-PQ-Preliminary-Draft.pdf)), a standalone local C11 reimplementation and simulation suite ([`experiments/dr4_pq_eval.c`](experiments/dr4_pq_eval.c)), and simplified Lean 4.31.0 algebraic lemmas ([`VerifiedDR4PQ/`](VerifiedDR4PQ)). Following a second review of our initial December 2026 draft, several claims were narrowed or withdrawn, author-disclosed prototype trade-offs were explicitly credited to Azimi, and the experimental and formal-verification scope labels were tightened as summarized below.

### Repository Contents

- **Revised Preliminary Manuscript**: [`paper/DR4-PQ-Preliminary-Draft.pdf`](paper/DR4-PQ-Preliminary-Draft.pdf) (*Notes on Proof and Specification Gaps in Obscura-PQ: A Preliminary Analysis and Candidate Module-Lattice Repair*), LaTeX source [`paper/main.tex`](paper/main.tex), bibliography [`paper/refs.bib`](paper/refs.bib), and vector figure [`paper/figures/fig_dr4_pq_eval.pdf`](paper/figures/fig_dr4_pq_eval.pdf).
- **Local C11 Simulation & Plotting Scripts**: [`experiments/dr4_pq_eval.c`](experiments/dr4_pq_eval.c), [`experiments/plot_dr4_pq.py`](experiments/plot_dr4_pq.py), and [`experiments/benchmark_results.json`](experiments/benchmark_results.json).
- **Simplified Lean 4.31.0 Algebraic Modules**: [`VerifiedDR4PQ/`](VerifiedDR4PQ) (`28` zero-`sorry` declarations over `Lean 4.31.0` and `mathlib v4.31.0`, axiom-checked in [`VerifiedDR4PQ/Audit/Axioms.lean`](VerifiedDR4PQ/Audit/Axioms.lean)).

---

## Claim Status After Second Review

| Claim | Status after second review | True scope |
|---|---|---|
| `ATK-1` (Zero-divisor serial-number perturbation) | **Narrowed (initially overstated)** | Over $\mathbb{Z}_{12289}[X]/(X^{512}+1) \cong \mathbb{F}_{12289}^{512}$, single-slot $\mathsf{NTT}$ perturbations of an honest coin's serial number yield a finite set of $512 \times 12{,}288 = 6{,}291{,}456$ distinct candidate serial numbers. Conditioning off-chain mask selection on $\hat{\chi}_\pi[j^*] \equiv 0 \pmod{12289}$ ($\Pr \approx 1/12{,}289$) annihilates the perturbation in the verifier's serial-number relation and invalidates the conditional-probability inference in Theorem 4 (Linkability), Corollary 2, and Case 2 of Theorem 2 (`arXiv:2608.22645v1`). "Infinite double spending" and live pool-drain claims are removed: each trial evaluates $r$ chain hashes (`11,716.0` mean candidate trials and `46,864.0` chain hashes at $r = 4$), and our C11 harness tests an in-memory verifier without live Algorand TestNet settlement. |
| `ATK-2` (Ring-SIS extraction domain under $2\beta > q$) | **Narrowed (initially overstated)** | In Theorem 2 of `arXiv:2608.22645v1`, raw signed response differences satisfy $\|\bar{z}\|_2 \le 2\beta \approx 129{,}615 > 10.54 q$, leaving an unresolved gap between integer-polynomial differences (where $(q,0,0)$ has norm $q < \beta$) and nonzero witnesses in $\mathcal{R}_q^3$ (where $q$-multiples vanish modulo $q$ and centered ring syzygies $(a_4 \bmod^\pm q, 0, -a_1 \bmod^\pm q)$ have expected norm $\approx 113{,}521 < 2\beta$). Honest coin commitment binding over $[-2,2]^{512}$ ($B \approx 157 \ll q$) is **not** broken, and Azimi already noted in Section 8.3 and Remark 1 that $(\eta, \varsigma, \beta, w)$ were not calibrated to a concrete bit-security target. |
| `ATK-2a` (Shifted $k + q\mathbf{e}_0$ opening collision) | **Withdrawn (refuted)** | Adding $q$ to an integer representative leaves the ring element $k + q\mathbf{e}_0 \equiv k \pmod q$ in $\mathcal{R}_q$ unchanged, lies outside the $[-2,2]^{512}$ coin-generation domain, and produces the identical serial number $\mathsf{sn} \in \mathcal{R}_q$. It is not a commitment-binding collision or forgery, and is retained only as background on integer lifts in Theorem 2. |
| `ATK-2b` (Unverified `deposit` admission vs. Definition 2) | **Narrowed (initially overstated)** | `deposit` checks the `20.101 ALGO` payment and commitment-box uniqueness without an opening proof, so ledger membership alone does not enforce Definition 2's condition (i) that every ring member is an honest, uncorrupted coin (`arXiv:2608.22645v1`, Appendix A.5, l. 1189). However, self-funding $\hat{C} = \mathbf{0}$ (admitted at most once) does not steal honest funds or win Definition 2's game, and Azimi explicitly noted mixed-ring limitations in Remark 1. |
| `ATK-3` (Prototype norm-bound-only Gaussian sampler) | **Narrowed & credited to original author** | Azimi explicitly disclosed in Section 8.3, the proof of Theorem 1, and Remark 1 of `arXiv:2608.22645v1` that while Section 4.4 specifies Lyubashevsky's Gaussian acceptance ratio $\rho$, the prototype uses a norm-bound-only check and leaves decoys unconditioned at signing time. Moreover, `Verify` enforces $\|z_{x,i}\|^2 \le \beta^2$ across all ring indices, and multi-spend / key-exposure correlation lies outside Definition 3's single-challenge uncorrupted game. |
| `ATK-4` / `ATK-4a` / `ATK-4b` (Permissionless pipeline liveness) | **Narrowed & credited to original author** | Azimi explicitly disclosed in Section 6.3, Section 8.3, and the `Obscura-PQ` `README` that permissionless `prep_ntt` calls and $\mathsf{sn}^*$-keyed boxes allow transport-box squatting and first-phase racing without endangering fund safety. Contrary to the initial draft's `0.001 ALGO` figure, `init_proof` squatting locks at least `2.1751 ALGO` in refundable minimum-balance funding at $r = 1$ (cleared only by the recorded funder), while phase-0 racing requires `250` inner OpUp calls (at least `0.250 ALGO` in inner fees plus outer transaction fees) and advances `"v"||sn*` from `0` to `1`. |

---

## Candidate Repair (`DR4-PQ`) and Actual Artifact Scope

### 1. Candidate Construction (`DR4-PQ`)

As a candidate design explored in Section IV of the manuscript, `DR4-PQ` replaces the fully splitting modulus with the four-splitting prime $q = 4{,}194{,}329 = 2^{22} + 25$ ($\gcd(q-1, 1024) = 8$, $\mathrm{ord}_{1024}(q) = 128$) over $\mathcal{R}_q = \mathbb{Z}_q[X]/(X^{512}+1)$ at module rank $k_{\mathrm{mod}} = 2$:
- **Challenge-Difference Invertibility**: $X^{512}+1$ splits into four irreducible degree-$128$ factors of norm $q^{128}$. Every weight-$48$ ternary challenge and nonzero challenge difference satisfies $1 \le |N(f)| \le 36{,}864^{128} < q^{128}$ and is invertible in $\mathcal{R}_q^\times$ (Lemma 1).
- **Honest-Coin Extraction & Rejection Sampling**: With independent short secrets $(\mathbf{k}, \mathbf{s}, \mathbf{e}) \in [-2,2]^{6\times 512}$, $62$-bit CDT discrete Gaussian masks ($\sigma_y = 14{,}000$), acceptance bound $\beta_{\mathrm{tot}} = 869{,}074$, and Lyubashevsky rejection parameter $M = 1.905$ ($2^{-100}$ statistical distance), forked DualRing transcripts at an honest coin index $\pi$ extract witnesses below $1{,}748{,}791 < q / 2.39$ and uniquely pin $\mathsf{sn} = \mathbf{A}_3 \mathbf{k} + \mathbf{e}$ (Proposition 2).
- **Single-Box Compression & Scoped Keys**: DualRing single-response signatures occupy $6{,}912 + 32r$ bytes, and lossless $23$-bit packing of $\mathsf{sn} \in \mathbb{Z}_{4194329}^{1024}$ ($2{,}944$ bytes) plus a $32$-byte funder header, responses, ring digests, and seeds occupies $9{,}888 + 64r$ bytes, fitting up to $r_{\max} = 357$ ring members in one $32{,}768$-byte box while scoping transient pipeline keys by `("p", funder, nonce)`.
- **Open Limitations**: Proposition 2 covers honestly generated coins (or forks landing on an honest coin); full MatRiCT-style balance security for forks landing on adversarially crafted deposits would additionally require an exact-opening deposit proof or larger modulus, and multi-phase AVM TEAL opcode costs for degree-$128$ slot arithmetic have not yet been benchmarked on Algorand TestNet.

### 2. What the Local C11 Harness (`experiments/dr4_pq_eval.c`) Actually Measures

Because the public `Obscura-PQ` repository snapshot omits `core/` and `contract/`, `dr4_pq_eval.c` is an **independent local C11 reimplementation** of the Section 4 equations of `arXiv:2608.22645v1` (with the prototype norm-bound-only sampler from Section 8.3) alongside an in-memory implementation of candidate `DR4-PQ`. It executes no Algorand transactions or TEAL bytecode. On $500$ seeded trials ($r = 4$):
- **Baseline `Obscura-PQ`**: `100/100` honest signature verifications; `500/500` verifying extra signatures and `500/500` distinct SHA-256 nullifiers across `500` distinct target $\mathsf{NTT}$ slots (`100` honest coins $\times$ `5` slots) in `11,716.00` mean candidate trials (`46,863.98` chain hashes, `229,503.59` total SHA-256 block calls, `914.94 ms` per extra signature on one core); `473/500` unconditioned random challenges and `478/500` random nonzero differences invertible across all $512$ slots (vs. `0/500` when conditioned on an `ATK-1` zero slot).
- **Candidate `DR4-PQ`**: `500/500` honest completeness (`1.900` mean rejection attempts); `500/500` four-slot extended-GCD invertibility over $\mathbb{F}_{4194329}[X]/(X^{128}-r_s)$ for random $\chi$ and $\chi - \chi'$; `500/500` norm-bound rejections of $+q$-shifted responses and perturbed serial numbers under the unmutated signing context; single-core verification latency from `0.617 ms` ($r = 2$) and `0.882 ms` ($r = 10$) to `8.711 ms` ($r = 256$).

### 3. What the Lean 4.31.0 Modules (`VerifiedDR4PQ/`) Actually Check

The `28` zero-`sorry` declarations in [`VerifiedDR4PQ/`](VerifiedDR4PQ) prove **simplified finite algebraic identities, integer norm inequalities, and abstract struct/injectivity facts** (depending only on `propext`, `Classical.choice`, and `Quot.sound`), rather than random-oracle security reductions, Gaussian sampling distributions, or AVM contract state transitions. Historical module filenames and theorem identifiers are kept intact to preserve CI compatibility:
- [`ZeroDivisorInfiniteDoubleSpendAttack.lean`](VerifiedDR4PQ/ZeroDivisorInfiniteDoubleSpendAttack.lean): Checks `(2 * 512) | (12289 - 1)`, the finite count `512 * 12288 = 6,291,456`, single-slot perturbation injectivity over `(ZMod q)^n`, pointwise annihilation `chi jStar = 0 -> chi * delta e_{j*} = 0` in the linear verification relations, simultaneous zero-slot vanishing of `chi1 - chi2`, and `poolBalance < M * netPayout -> 0 < M`.
- [`VacuousRingSISAndMaliciousDecoyAttack.lean`](VerifiedDR4PQ/VacuousRingSISAndMaliciousDecoyAttack.lean): Checks `12289^2 = 151,019,521 < 4.2e9`, modular vanishing of `(12289 : ZMod 12289)`, integer-lift norm inequality `l2Sq(k + 12289 e_0) < 4.2e9` for `k in [-2,2]^512` (`integer_opening_non_unique_below_verifier_beta`, corresponding to Theorem 2 integer lifts after withdrawing `ATK-2a` as an attack claim), zero-input vanishing of linear relations, `barChi * (barChi^-1 * x) = x` in `ZMod q`, and `twoBeta < q -> twoBeta^2 < q^2`.
- [`UnrejectedResponseKeyLeakageAndPipelineDoS.lean`](VerifiedDR4PQ/UnrejectedResponseKeyLeakageAndPipelineDoS.lean): Checks `||y + v||^2 + ||-y + v||^2 = 2||y||^2 + 2||v||^2`, linear sum expansion, `normSq pi <= betaSq < normSq j -> j != pi`, reflexive equality on `DeterministicBoxKey`, injective-function inequality `muAdv != muHon -> H muAdv p != H muHon p`, and the pure integer inequality `1 <= r -> 1828 <= 1828 * r` (`phase_poisoning_fee_amplification_bound`, which does not reflect actual `250`-OpUp phase-0 caller fees).
- [`FourSplitDualRingModuleRepair.lean`](VerifiedDR4PQ/FourSplitDualRingModuleRepair.lean): Checks `gcd(4194328, 1024) = 8`, `4194329^2 < 2^64`, `dr4BSIS < dr4Q`, the norm-power inequality `normAbs^2 <= l2Sq^512 & l2Sq <= 192 -> normAbs < 4194329^128` (assuming the Parseval/AM–GM bound as an explicit hypothesis), commutative-ring DualRing relation identities, `sn = a3 * k + e` under assumed `u * (chi1 pi - chi2 pi) = 1` and honest-index binding, additive masking, `ScopedPipelineKey` inequality, and the initial $22$-bit header arithmetic `9760 + 64 * 359 <= 32768` (`dr4_algorand_single_box_ring_capacity_and_compression`; lossless $23$-bit packing for $q = 2^{22}+25$ uses `9888 + 64 * r`, giving $r_{\max} = 357$).

---

## Revision Note (Changes From the Initial December 2026 Draft)

1. **Neutral Retitling & Tone**: Retitled neutrally to *Notes on Proof and Specification Gaps in Obscura-PQ: A Preliminary Analysis and Candidate Module-Lattice Repair* and replaced sensational phrasing with calm technical scope descriptions.
2. **Claim Withdrawals & Narrowings**: Withdrew `ATK-2a` completely; narrowed `ATK-1` to finite $6{,}291{,}456$ single-slot candidate serial numbers in a local C11 reimplementation with full chain-hash and SHA-256 block accounting across $500$ distinct $\mathsf{NTT}$ slots; narrowed `ATK-2` and `ATK-2b` to Theorem 2's witness-domain / $2\beta > q$ extraction gap and line 1189's deposit-admission bridge; and explicitly credited Azimi's prior disclosures of the prototype sampler (`ATK-3`) and permissionless pipeline liveness (`ATK-4`), correcting Algorand costs to `2.1751 ALGO` refundable MBR ($r = 1$) for `init_proof` squatting and `>= 0.251 ALGO` (`250` inner OpUps plus outer fees) for phase-0 racing.
3. **Citation, Harness, & Repair Corrections**: Removed non-existent references (`Section 7.3`, `"OBS_ERR"`, `"OBS_NULL"`, `"OBS_FS"`) and fixed Table 2 vs. Table 3 citations; updated `dr4_pq_eval.c` to apply `NTT` to `H_ring` public parameters, removed trivial/unmeasured defense counters and fixed a mutated-context check; updated `DR4-PQ` transport-box sizing to lossless $23$-bit $\mathsf{sn}$ packing (`9,888 + 64r` B, $r_{\max} = 357$) and calibrated rejection statistical distance at $M = 1.905$ to $2^{-100}$.

---

## Build & Reproduction Instructions

- **Lean 4.31.0 Algebraic Checks**:
  ```bash
  lake build
  lake env lean VerifiedDR4PQ/Audit/Axioms.lean
  ```
- **Local C11 Benchmark & Figure Generation**:
  ```bash
  clang -O3 -std=c11 experiments/dr4_pq_eval.c -lm -o dr4_pq_eval
  ./dr4_pq_eval experiments/benchmark_results.json
  python3 experiments/plot_dr4_pq.py
  ```
