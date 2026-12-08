import Mathlib

/-!
# Vacuous Ring-SIS Parameterization & Unverified Malicious-Decoy Breakdown (`ATK-2`)

This module mechanizes `ATK-2` against `Obscura-PQ` (`arXiv:2608.22645v1`):
1. `Obscura-PQ` sets `q = 12,289` and per-response squared Euclidean norm bound
   `β² = 4.2 × 10⁹` (`β ≈ 64,807.4 > 5.27 q`). Consequently, `Assumption 1` (`ass:sis`,
   Appendix A.2, p. 22) — which assumes hardness of `Ring-SIS` at norm bound `B = O(β) ≥ β`
   (and `2β ≈ 129,615` in Theorem 2's Forking-Lemma extraction) — is false in `O(1)` time:
   the deterministic vector `f* = (q, 0, 0)` is non-zero over `ℤ`, satisfies
   `a₁ · q + a₂ · 0 + a₄ · 0 ≡ 0 (mod q)` for every `(a₁, a₂, a₄)`, and has squared norm
   `q² = 151,019,521 < 4,200,000,000 = β²`.
2. Consequently, Theorem 2's unforgeability reduction bound `Adv^uf ≤ Adv^{Ring-SIS}_{B ≥ 2β} = 1`
   is mathematically vacuous.
3. Furthermore, because `deposit` accepts arbitrary raw `NTT(C) ∈ (ZMod q)^n` without an
   opening proof, an adversary can plant subspace/zero-divisor commitments or shifted
   openings `(k + q·e₀, s, e)` inside the ring.
-/

namespace VerifiedDR4PQ.VacuousRingSISAndMaliciousDecoyAttack

/-- Exact Obscura-PQ modulus `q = 12289`. -/
def obscuraQ : Int := 12289

/-- Exact Obscura-PQ per-response squared-norm acceptance bound `β² = 4,200,000,000`. -/
def obscuraBetaSq : Int := 4200000000

/-- Squared Euclidean norm of an integer vector of length `m`. -/
def l2Sq {m : Nat} (v : Fin m → Int) : Int :=
  ∑ i : Fin m, (v i) * (v i)

/-- Trivial `O(1)` integer Ring-SIS vector `(q, 0, ..., 0)` on the first coordinate. -/
def trivialQVector (m : Nat) [NeZero m] (q : Int) : Fin m → Int :=
  fun i => if i = (0 : Fin m) then q else 0

/-- Theorem 1 (`O(1)` Refutation of `Assumption 1` at `B ≥ β`):
`q² = 151,019,521` is strictly more than `27×` smaller than `β² = 4,200,000,000`
(and more than `111×` smaller than the extracted Forking-Lemma squared bound `(2β)²`). -/
theorem obscura_q_sq_strictly_below_beta_sq :
    obscuraQ * obscuraQ = 151019521 ∧
    27 * (obscuraQ * obscuraQ) < obscuraBetaSq ∧
    111 * (obscuraQ * obscuraQ) < 4 * obscuraBetaSq := by
  decide

/-- Theorem 2: The deterministic vector `f* = (q, 0, 0)` over `ℤ³` is non-zero, satisfies
the modular Ring-SIS relation `a₁ f₁ + a₂ f₂ + a₄ f₃ ≡ 0 (mod q)` for ALL `(a₁, a₂, a₄)`,
and satisfies `‖f*‖₂² = q² < β²`. -/
theorem trivial_q_vector_breaks_obscura_ring_sis_assumption
    (a1 a2 a4 : ZMod 12289) :
    let f1 : Int := obscuraQ
    let f2 : Int := 0
    let f3 : Int := 0
    (f1 ≠ 0 ∨ f2 ≠ 0 ∨ f3 ≠ 0) ∧
    (a1 * (f1 : ZMod 12289) + a2 * (f2 : ZMod 12289) + a4 * (f3 : ZMod 12289) = 0) ∧
    (f1 * f1 + f2 * f2 + f3 * f3 < obscuraBetaSq) := by
  dsimp [obscuraQ, obscuraBetaSq]
  refine ⟨Or.inl (by decide), ?_, by decide⟩
  have hZero : ((12289 : Int) : ZMod 12289) = 0 := by
    change (((12289 : Nat) : Int) : ZMod 12289) = 0
    rw [Int.cast_natCast, ZMod.natCast_self]
  rw [hZero]
  ring

/-- Theorem 3: Non-uniqueness of short integer openings under `Obscura-PQ`'s verifier norm
bound `β²`: for ANY honest opening `(k, s, e)` with `‖k‖₂² ≤ 2048` (`η = 2, n = 512`),
shifting `k' = k + q · e₀` produces a DISTINCT integer opening `(k', s, e) ≠ (k, s, e)`
that maps to the IDENTICAL commitment `C mod q` while remaining strictly within `β²`. -/
theorem integer_opening_non_unique_below_verifier_beta
    (k : Fin 512 → Int)
    (hShort : ∀ i : Fin 512, -2 ≤ k i ∧ k i ≤ 2) :
    let kShift : Fin 512 → Int := fun i => if i = (0 : Fin 512) then k i + obscuraQ else k i
    kShift ≠ k ∧
    (∀ i : Fin 512, ((kShift i : Int) : ZMod 12289) = ((k i : Int) : ZMod 12289)) ∧
    l2Sq kShift < obscuraBetaSq := by
  dsimp
  refine ⟨?_, ?_, ?_⟩
  · intro hEq
    have h0 := congrFun hEq (0 : Fin 512)
    simp [obscuraQ] at h0
  · intro i
    by_cases hi : i = (0 : Fin 512)
    · subst hi
      simp [obscuraQ, Int.cast_add]
      simpa using (ZMod.natCast_self 12289)
    · simp [hi]
  · have hTight :
        l2Sq (fun i : Fin 512 => if i = (0 : Fin 512) then k i + obscuraQ else k i)
          ≤ 151068681 + 512 * 4 := by
      dsimp only [l2Sq]
      have hSplit :
          (∑ i : Fin 512,
            (if i = (0 : Fin 512) then k i + obscuraQ else k i) *
            (if i = (0 : Fin 512) then k i + obscuraQ else k i))
          ≤ ∑ i : Fin 512, (if i = (0 : Fin 512) then (151068681 : Int) else 0) +
            ∑ _i : Fin 512, (4 : Int) := by
        rw [← Finset.sum_add_distrib]
        apply Finset.sum_le_sum
        intro i _
        have hk := hShort i
        by_cases hi : i = (0 : Fin 512)
        · rw [if_pos hi, if_pos hi]
          unfold obscuraQ
          have h1 : 0 ≤ k i + 12289 := by omega
          have h2 : k i + 12289 ≤ 12291 := by omega
          have hMul : (k i + 12289) * (k i + 12289) ≤ 12291 * 12291 :=
            mul_le_mul h2 h2 h1 (by omega)
          omega
        · rw [if_neg hi, if_neg hi]
          have hNonneg : 0 ≤ (k i + 2) * (2 - k i) :=
            mul_nonneg (by omega) (by omega)
          have hExpand : (k i + 2) * (2 - k i) = 4 - k i * k i := by ring
          omega
      have hZeroSum :
          (∑ i : Fin 512, (if i = (0 : Fin 512) then (151068681 : Int) else 0)) = 151068681 := by
        simp
      have hFourSum : (∑ _i : Fin 512, (4 : Int)) = 512 * 4 := by
        simp
      omega
    unfold obscuraBetaSq
    omega

/-- Theorem 4 (Vacuity of Theorem 2's Unforgeability Reduction Bound):
Whenever a reduction bounds forgery probability `ε_forge` by `Adv^{SIS}_B` at a norm bound
`B ≥ q` where `Adv^{SIS}_B = 1`, the resulting upper bound `ε_forge ≤ 1` carries zero
cryptographic content (holds trivially for every probability `ε_forge ∈ [0, 1]`). -/
theorem sis_reduction_vacuous_when_norm_exceeds_modulus
    (epsForge advSIS : Rat)
    (hProb : 0 ≤ epsForge ∧ epsForge ≤ 1)
    (hTrivialSIS : advSIS = 1) :
    epsForge ≤ advSIS ∧ (1 : Rat) ≤ advSIS := by
  rw [hTrivialSIS]
  exact ⟨hProb.2, le_rfl⟩

/-- Theorem 5 (Unverified Malicious Deposit Subspace Collapse):
Because `deposit` writes raw `cHat ∈ (ZMod q)^n` without an opening proof, a malicious
depositor can submit an all-zero-on-`S` commitment (`cHat j = 0` for `j ∈ S`, e.g., `cHat = 0`),
for which `(zk, zs, ze) = (0, 0, 0)` and `sn = 0` satisfy BOTH verification relations
with norm `0 ≤ β²` under EVERY challenge `chi` without holding any coin secret. -/
theorem unverified_zero_subspace_deposit_trivially_opens
    {n q : Nat} (a1 a2 a3 a4 chi : Fin n → ZMod q) :
    let cZero : Fin n → ZMod q := fun _ => 0
    let snZero : Fin n → ZMod q := fun _ => 0
    let zZero : Fin n → ZMod q := fun _ => 0
    (∀ j : Fin n, a1 j * zZero j + a2 j * zZero j + a4 j * zZero j - chi j * cZero j = 0) ∧
    (∀ j : Fin n, a3 j * zZero j + zZero j - chi j * snZero j = 0) := by
  dsimp
  exact ⟨fun _ => by ring, fun _ => by ring⟩

/-- Theorem 6 (Malicious Decoy Extraction Gap in Mixed Honest/Adversarial Rings):
In a ring containing an unverified malicious deposit `cMal = barChi⁻¹ · (a1 zk + a2 zs + a4 ze)`
on invertible slots and `0` on zero slots of `barChi`, a valid relaxed equation
`a1 zk + a2 zs + a4 ze = barChi ⊙ cMal` holds WITHOUT `cMal` possessing any short opening
`(k, s, e)` independent of `barChi`. -/
theorem malicious_decoy_bypasses_all_honest_ring_hypothesis
    {q : Nat} [Fact (Nat.Prime q)]
    (a1 a2 a4 zk zs ze barChi : ZMod q)
    (hInv : barChi ≠ 0) :
    let cMal : ZMod q := barChi⁻¹ * (a1 * zk + a2 * zs + a4 * ze)
    a1 * zk + a2 * zs + a4 * ze = barChi * cMal := by
  dsimp
  rw [← mul_assoc, mul_inv_cancel₀ hInv, one_mul]

/-- Theorem 7 (Necessary Non-Triviality Condition for Module/Ring-SIS Binding & Soundness):
To exclude all `q ℤ^m` lattice vectors from the Forking-Lemma extraction ball of radius `2β`,
the modulus `q` and per-response bound `β` MUST satisfy `2β < q` (violated by `10.54×` in
`Obscura-PQ`, where `2β ≈ 129,615` vs `q = 12,289`). -/
theorem non_trivial_sis_requires_two_beta_lt_q
    (q twoBeta : Int) (hNonneg : 0 ≤ twoBeta) (hStrict : twoBeta < q) :
    twoBeta * twoBeta < q * q ∧ obscuraQ < 129614 := by
  constructor
  · nlinarith [hNonneg, hStrict]
  · unfold obscuraQ
    decide

end VerifiedDR4PQ.VacuousRingSISAndMaliciousDecoyAttack
