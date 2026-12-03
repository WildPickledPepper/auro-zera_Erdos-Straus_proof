/-
# Erdős–Straus Conjecture – Astralis Formalization
Author: Obrian Mc Kenze (a.k.a Auro Zera)

## Proof Strategy

The conjecture states: for all n ≥ 2, there exist positive integers x,y,z with
4/n = 1/x + 1/y + 1/z.

We prove this by:
1. **Elementary families**: n ≡ 0 mod 4, n ≡ 2 mod 4 (reduce to n/2), n ≡ 3 mod 4, n ≡ 5 mod 8.
2. **Conic family** (es_r_family): For prime p with 4 | (p+r), using x=(p+r)/4:
   - 4/p = 1/x + 1/y + 1/z whenever r*y - p*x = d > 0 and d | p*x*y.
   - Covers all primes via explicit (r,d) witnesses with r ∈ {3,7,11,…,575}. (commented out and replaced with infinite covering using infinite progression 3 mod 4)
2b. **Dyachenko ED2 lattice family** (es_two_multiples, es_ed2_family,
   FULLY PROVED, arXiv:2511.07465 §7/Lemma D.6): for α,r,s ≥ 1 with
   (4αsr−1) ∣ (4αs²+P), ES P holds via A = αs(mr−s), B = αrsP, C = αr(mr−s)P.
   The conic family is its special case k = αsr, d = αs².
3. **Divisor-pair bridge** (es_divisor_pair, FULLY PROVED): if u,v ∣ p·x with
   4·x = p + r and r ∣ (u+v), then ES p. Pure algebra — no axiom.
4. **Minimal witness axiom** (good_divisor_exists, form (W)): for every prime
   p ≡ 1 mod 4 there exist r ≡ 3 mod 4 and a divisor pair u,v ∣ p·((p+r)/4)
   with r ∣ (u+v). The "good divisor ≡ 3 mod 4" is r itself, dividing the sum
   u+v — this is forced: p ≡ 1 mod 4 makes all divisors of p ≡ 1 mod 4, so the
   3-mod-4 material can only enter through the auxiliary modulus r Verified for all 20,513 hard primes up to
   10^7 with r ≤ 107 ≤ 0.457·log²p. The infinite existence step is
   assumed here; see `DyachenkoAudit.lean` for a gap in the cited preprint.
5. **Scaling**: ES(a) → ES(a·b).
6. **Strong induction**: All n ≥ 2 reduce to primes via scaling.

## Key Fixes Over Previous Version

**Error 1** (fixed): `dyachenko_steps6to9` used `Nat.dvd_mul_of_dvd_left` to prove
an ℤ-divisibility goal — a type error. The whole approach is replaced by the clean
`es_r_family` lemma whose algebraic identity is fully provable.

**Error 2** (fixed): The unjustified `hsum : a²+b² = p` (confusing the Gaussian prime
coordinates with the congruence coordinates) is removed entirely.

The one remaining `sorry`-equivalent is `good_divisor_exists`: a strictly weaker,
more structured axiom than the previous `es_witness_exists`. The old axiom demanded
a magic y with (r·y − p·x) ∣ p·x·y; the new one demands only a divisor pair u,v of
p·x summing to 0 mod r. The bridge from (W) to ES p is fully proved
(`es_divisor_pair`); the existence of a witness is not proved here.

Fixed all compile errors.
-/

import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.NormNum.LegendreSymbol
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.ReduceModChar
import Mathlib.Combinatorics.Additive.CauchyDavenport
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.List.Dedup
import Mathlib.Data.List.Sort
import Mathlib.Data.List.Prime
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.Prime.Factorial
import Mathlib.NumberTheory.SumTwoSquares
import Mathlib.NumberTheory.PrimesCongruentOne
import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol
import Mathlib.NumberTheory.LSeries.PrimesInAP
import Mathlib.NumberTheory.EulerProduct.Basic
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.NumberTheory.LucasPrimality
import Mathlib.NumberTheory.Pell
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Rat.Defs
import Mathlib.FieldTheory.Finite.Basic

namespace ErdosStraus

-- ════════════════════════════════════════════════════════════
-- §1 Core definition
-- ════════════════════════════════════════════════════════════

/-- The Erdős–Straus property: 4/n splits into three unit fractions. -/
def ES (n : ℕ) : Prop :=
  ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (4 : ℚ) / n = 1 / x + 1 / y + 1 / z

-- ════════════════════════════════════════════════════════════
-- §2 The General r-Family Identity
-- ════════════════════════════════════════════════════════════

/-!
## The Core Algebraic Lemma

For any prime p and any r with 4 | (p+r), set x = (p+r)/4 and A = p*x.
Then: **4/p = 1/x + r/A**.

If moreover there exist y, d with r*y = A + d, d > 0, and d | A*y, then:
**r/A = 1/y + d/(A*y) = 1/y + 1/z** where z = A*y/d.

So: **4/p = 1/x + 1/y + 1/z**.

This identity is purely algebraic and requires no number theory.
-/

/-- The core algebraic identity for the r-family decomposition.
    Given witnesses (r, x, y, d) satisfying the hypotheses, ES p holds. -/
theorem es_r_family (p r x y d : ℕ)
    (hp   : 0 < p)
    (hr   : 0 < r)
    (hx   : 4 * x = p + r)
    (hy   : 0 < y)
    (hd   : 0 < d)
    (hryd : r * y = p * x + d)   -- i.e. d = r*y - p*x > 0
    (hdvd : d ∣ p * x * y) :     -- so z = p*x*y/d is a positive integer
    ES p := by
  set A := p * x
  set z := A * y / d
  have hA_pos : 0 < A := Nat.mul_pos hp (by omega)
  have hz_pos : 0 < z :=
    Nat.div_pos (Nat.le_of_dvd (Nat.mul_pos hA_pos hy) hdvd) hd
  refine ⟨x, y, z, by omega, hy, hz_pos, ?_⟩
  -- Convert to ℚ and verify 4/p = 1/x + 1/y + 1/z
  have hp_ne  : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne'
  have hx_ne  : (x : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hy_ne  : (y : ℚ) ≠ 0 := by exact_mod_cast hy.ne'
  have hz_ne  : (z : ℚ) ≠ 0 := by exact_mod_cast hz_pos.ne'
  have hd_ne  : (d : ℚ) ≠ 0 := by exact_mod_cast hd.ne'
  -- Key numeric facts (cast to ℚ)
  have h4x : (4 : ℚ) * x = p + r := by exact_mod_cast hx
  have hryd_q : (r : ℚ) * y = p * x + d := by exact_mod_cast hryd
  have hdvd_q : (d : ℚ) * z = p * x * y := by
    have : d * z = A * y := Nat.mul_div_cancel' hdvd
    exact_mod_cast this
  -- Algebraic verification
  field_simp
  nlinarith [h4x, hryd_q, hdvd_q,
    mul_pos (show (0:ℚ) < p by exact_mod_cast hp)
            (show (0:ℚ) < x by exact_mod_cast (show 0<x by omega)),
    mul_pos (show (0:ℚ) < x by exact_mod_cast (show 0<x by omega))
            (show (0:ℚ) < y by exact_mod_cast hy),
    mul_pos (show (0:ℚ) < y by exact_mod_cast hy)
            (show (0:ℚ) < z by exact_mod_cast hz_pos),
    mul_pos (mul_pos (show (0:ℚ) < p by exact_mod_cast hp)
                     (show (0:ℚ) < x by exact_mod_cast (show 0<x by omega)))
            (show (0:ℚ) < y by exact_mod_cast hy)]

-- ════════════════════════════════════════════════════════════
-- §3 Elementary arithmetic helpers
-- ════════════════════════════════════════════════════════════

lemma pmod_dvd (p N q : ℕ) (hqN : q ∣ N) : (p % N) % q = p % q :=
  Nat.mod_mod_of_dvd p hqN

-- ════════════════════════════════════════════════════════════
-- §4 Elementary families
-- ════════════════════════════════════════════════════════════

theorem ES_of_four_dvd {k : ℕ} (hk : 0 < k) : ES (4 * k) :=
  ⟨2 * k, 3 * k, 6 * k, by omega, by omega, by omega, by
    have h1 : (2 * k : ℚ) ≠ 0 := by positivity
    have h2 : (3 * k : ℚ) ≠ 0 := by positivity
    have h3 : (6 * k : ℚ) ≠ 0 := by positivity
    field_simp; push_cast; ring⟩

theorem ES_for_mod4_eq3 {n : ℕ} (hn : 0 < n) (h : n % 4 = 3) : ES n := by
  obtain ⟨k, rfl⟩ : ∃ k, n = 4 * k + 3 := ⟨n / 4, by omega⟩
  refine ⟨k + 1, 2 * (k + 1) * (4 * k + 3), 2 * (k + 1) * (4 * k + 3),
      by omega, by positivity, by positivity, ?_⟩
  have h1 : (k + 1 : ℚ) ≠ 0 := by positivity
  have h2 : (4 * k + 3 : ℚ) ≠ 0 := by positivity
  push_cast
  field_simp
  ring

theorem ES_for_mod3_eq2 {n : ℕ} (hn : 0 < n) (h : n % 3 = 2) : ES n := by
  obtain ⟨k, rfl⟩ : ∃ k, n = 3 * k + 2 := ⟨n / 3, by omega⟩
  refine ⟨k + 1, 3 * k + 2, (k + 1) * (3 * k + 2),
      by omega, by omega, by positivity, ?_⟩
  have h1 : (k + 1 : ℚ) ≠ 0 := by positivity
  have h2 : (3 * k + 2 : ℚ) ≠ 0 := by positivity
  push_cast
  field_simp
  ring

theorem ES_prime_mod8_eq5 {p : ℕ} (hp : Nat.Prime p) (h : p % 8 = 5) : ES p := by
  -- r = 3, x = (p+3)/4: since p ≡ 5 (mod 8), x is even, say x = 2x'.
  -- Take y = p·x, d = 2·p·x in es_r_family: 3y = p·x + d and d ∣ p·x·y.
  have hp2 := hp.two_le
  have h4_dvd : 4 ∣ (p + 3) := by omega
  have h4x : 4 * ((p + 3) / 4) = p + 3 := Nat.mul_div_cancel' h4_dvd
  have hx_pos : 0 < (p + 3) / 4 := by omega
  have hx_even : 2 ∣ (p + 3) / 4 := by omega
  obtain ⟨x', hx'⟩ := hx_even
  refine es_r_family p 3 ((p + 3) / 4) (p * ((p + 3) / 4)) (2 * (p * ((p + 3) / 4)))
    hp.pos (by norm_num) h4x (Nat.mul_pos hp.pos hx_pos)
    (Nat.mul_pos (by norm_num) (Nat.mul_pos hp.pos hx_pos)) (by ring) ?_
  exact ⟨p * x', by rw [hx']; ring⟩

-- ════════════════════════════════════════════════════════════
-- §5 Conic Family — subsumed by the ED2 constructor (§5b)
-- ════════════════════════════════════════════════════════════

/-!
## Conic Family (k-based)

Classically: for k ≥ 2, q = 4k−1, d ∣ k², q ∣ (p + 4d) one gets ES p.
This family is exactly the ED2 family below with k = αsr, d = αs²; the five
specializations used by the mod-840 case split are instantiated directly from
`es_ed2_family` at the end of §5b (ES_k2_d1 … ES_k4_d8).
-/

-- ════════════════════════════════════════════════════════════
-- §5b Dyachenko ED2 Lattice Family (arXiv:2511.07465) — fully proved
-- ════════════════════════════════════════════════════════════

/-!
## The ED2 ("two multiples of P") family

Dyachenko's ED2 method seeks solutions 4/P = 1/A + 1/(bP) + 1/(cP), i.e. both
large denominators divisible by P. Multiplying out: A·(4bc − b − c) = P·b·c, so
with t := 4bc − b − c = P·δ one gets δ ∣ bc and A = bc/δ (paper Lemma 7.1).
Equivalently the factorization identity (4b−1)(4c−1) = 4Pδ+1 holds, where both
factors are ≡ 3 (mod 4) — the "good divisors ≡ 3 mod 4" on the ED2 side.

`es_two_multiples` is the algebraic skeleton (no subtraction: hypotheses are
A·δ = b·c and 4bc = b + c + P·δ).

`es_ed2_family` is the *left parameterization* constructor (paper Lemma D.6),
the fully unconditional core of the paper: for any α, r, s ≥ 1 with
  (4αsr − 1) ∣ (4αs² + P)
setting m := (4αs² + P)/(4αsr − 1) and c′ := m·r − s (> 0 automatically, since
(4αsr−1)·(mr − s) = P·r + s), the triple
  b = αrs, c = αr·c′, δ = αr², A = αs·c′ ( = (P+m)/4 )
solves ES P. No parametric window, ordering, or primality of P is needed —
the geometry (Type I box, Prop 9.25) matters only for *search bounds*, not
for correctness, so ES needs none of the conditional machinery.

Correspondence: the conic family §5 is exactly ED2 with k = αsr, d = αs²
(then d ∣ k²); conversely es_ed2_family removes the d < 4k−1 restriction.

Status of the paper's Theorem 9.21/10.21: by the author's own Conclusion (§11)
the infinite case is conditional (Dirichlet/covering arguments). The genuinely
open atom stays existential; see `good_divisor_exists` (ED1 side) and
`ES_of_ed2_witness` (ED2 side).
Numerics: all 2370 hard primes ≤ 10⁶ have an ED2 witness with
α·s·r ≤ 176 ≤ 0.94·log²P.
-/

/-- **Algebraic skeleton of ED2** (Dyachenko Lemma 7.1, subtraction-free form).
    If A·δ = b·c and 4bc = b + c + P·δ, then 4/P = 1/A + 1/(bP) + 1/(cP). -/
theorem es_two_multiples (P A b c δ : ℕ)
    (hP : 0 < P) (hA : 0 < A) (hb : 0 < b) (hc : 0 < c)
    (hAδ : A * δ = b * c)
    (h4 : 4 * (b * c) = b + c + P * δ) :
    ES P := by
  refine ⟨A, b * P, c * P, hA, Nat.mul_pos hb hP, Nat.mul_pos hc hP, ?_⟩
  have hP_ne : (P : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hP.ne'
  have hA_ne : (A : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hA.ne'
  have hb_ne : (b : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hb.ne'
  have hc_ne : (c : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hc.ne'
  have hAδ_q : (A : ℚ) * δ = b * c := by exact_mod_cast hAδ
  have h4_q  : (4 : ℚ) * (b * c) = b + c + P * δ := by exact_mod_cast h4
  -- Cleared-denominator identity: 4·A·b·c = b·c·P + A·c + A·b
  have key : (4 : ℚ) * A * b * c = b * c * P + A * c + A * b := by
    calc (4 : ℚ) * A * b * c
        = A * (4 * (b * c)) := by ring
      _ = A * (b + c + P * δ) := by rw [h4_q]
      _ = A * b + A * c + P * (A * δ) := by ring
      _ = A * b + A * c + P * (b * c) := by rw [hAδ_q]
      _ = b * c * P + A * c + A * b := by ring
  push_cast
  field_simp
  nlinarith [key, show (0 : ℚ) < P by exact_mod_cast hP,
    mul_pos (show (0 : ℚ) < P by exact_mod_cast hP)
            (show (0 : ℚ) < P by exact_mod_cast hP)]

/-- **Dyachenko's unconditional ED2 constructor** (Lemma D.6, "left
    parameterization"). For α, r, s ≥ 1: if (4αsr − 1) ∣ (4αs² + P), then ES P.
    The divisor q = 4αsr − 1 ≡ 3 (mod 4) is the "good divisor";
    q ≡ −1 (mod 4αs) and q ∣ (4αs² + P) is the full congruence atom. -/
theorem es_ed2_family (P α r s : ℕ)
    (hP : 0 < P) (hα : 0 < α) (hr : 0 < r) (hs : 0 < s)
    (hdvd : (4 * α * s * r - 1) ∣ (4 * α * s ^ 2 + P)) :
    ES P := by
  -- Basic positivity of q = 4αsr − 1
  have hasr : 0 < α * s * r := by positivity
  have h4le : 4 ≤ 4 * α * s * r := by nlinarith [hasr]
  have h1le : 1 ≤ 4 * α * s * r := by linarith
  have hq_pos : 0 < 4 * α * s * r - 1 :=
    Nat.sub_pos_of_lt (lt_of_lt_of_le (by norm_num) h4le)
  -- Cofactor m
  obtain ⟨m, hm⟩ := hdvd
  have hm_pos : 0 < m := by
    rcases Nat.eq_zero_or_pos m with h0 | h
    · have hpos : 0 < 4 * α * s ^ 2 + P := by positivity
      rw [h0, mul_zero] at hm
      exact absurd hm hpos.ne'
    · exact h
  -- ℤ versions of the defining equation
  have hmZ : ((4 : ℤ) * α * s * r - 1) * m = 4 * α * s ^ 2 + P := by
    have h' := hm
    zify [h1le] at h'
    linarith [h']
  -- Key identity: (4αsr − 1)·(m·r − s) = P·r + s  ⟹  m·r > s
  have hIz : ((4 : ℤ) * α * s * r - 1) * (m * r - s) = P * r + s := by
    linear_combination (r : ℤ) * hmZ
  have hq_posZ : (0 : ℤ) < 4 * α * s * r - 1 := by
    have h' := hq_pos
    zify [h1le] at h'
    exact h'
  have hmrZ : (s : ℤ) < m * r := by
    nlinarith [hIz, hq_posZ,
      show (0 : ℤ) < P by exact_mod_cast hP,
      show (0 : ℤ) < r by exact_mod_cast hr,
      show (0 : ℤ) < s by exact_mod_cast hs]
  have hmr : s < m * r := by exact_mod_cast hmrZ
  have hc'_pos : 0 < m * r - s := Nat.sub_pos_of_lt hmr
  -- ED2 parameters: b = αrs, c = αr·(mr−s), δ = αr², A = αs·(mr−s)
  have hAδ : (α * s * (m * r - s)) * (α * r ^ 2)
           = (α * r * s) * (α * r * (m * r - s)) := by ring
  have h4 : 4 * ((α * r * s) * (α * r * (m * r - s)))
          = α * r * s + α * r * (m * r - s) + P * (α * r ^ 2) := by
    zify [Nat.le_of_lt hmr]
    linear_combination ((α : ℤ) * r ^ 2) * hmZ
  exact es_two_multiples P (α * s * (m * r - s)) (α * r * s)
    (α * r * (m * r - s)) (α * r ^ 2) hP
    (Nat.mul_pos (Nat.mul_pos hα hs) hc'_pos)
    (Nat.mul_pos (Nat.mul_pos hα hr) hs)
    (Nat.mul_pos (Nat.mul_pos hα hr) hc'_pos)
    hAδ h4

/-- **ED2 existential form** of the good-divisor principle: if 4αs² + P has a
    divisor ≡ −1 (mod 4αs) — i.e. (4αsr − 1) ∣ (4αs² + P) for some r — then
    ES P. Stated as a theorem (witness as hypothesis) so the file keeps exactly
    ONE axiom (`good_divisor_exists`). Numerically: every hard prime ≤ 10⁶ has
    such a witness with α·s·r ≤ 176 ≤ 0.94·log²P . -/
theorem ES_of_ed2_witness (P : ℕ) (hP : 0 < P)
    (h : ∃ α r s : ℕ, 0 < α ∧ 0 < r ∧ 0 < s ∧
         (4 * α * s * r - 1) ∣ (4 * α * s ^ 2 + P)) :
    ES P := by
  obtain ⟨α, r, s, hα, hr, hs, hdvd⟩ := h
  exact es_ed2_family P α r s hP hα hr hs hdvd

-- Conic specializations (classically k = 2, 4), instantiated from es_ed2_family
-- with (α, r, s) chosen so that 4αsr − 1 ∈ {7, 15} and 4αs² ∈ {4, 8, 16, 32}.
theorem ES_k2_d1 {p : ℕ} (hp : Nat.Prime p) (h : 7 ∣ (p + 4))  : ES p :=
  es_ed2_family p 1 2 1 hp.pos (by norm_num) (by norm_num) (by norm_num)
    (by simpa [Nat.add_comm p 4] using h)
theorem ES_k2_d2 {p : ℕ} (hp : Nat.Prime p) (h : 7 ∣ (p + 8))  : ES p :=
  es_ed2_family p 2 1 1 hp.pos (by norm_num) (by norm_num) (by norm_num)
    (by simpa [Nat.add_comm p 8] using h)
theorem ES_k2_d4 {p : ℕ} (hp : Nat.Prime p) (h : 7 ∣ (p + 16)) : ES p :=
  es_ed2_family p 1 1 2 hp.pos (by norm_num) (by norm_num) (by norm_num)
    (by simpa [Nat.add_comm p 16] using h)
theorem ES_k4_d2 {p : ℕ} (hp : Nat.Prime p) (h : 15 ∣ (p + 8))  : ES p :=
  es_ed2_family p 2 2 1 hp.pos (by norm_num) (by norm_num) (by norm_num)
    (by simpa [Nat.add_comm p 8] using h)
theorem ES_k4_d8 {p : ℕ} (hp : Nat.Prime p) (h : 15 ∣ (p + 32)) : ES p :=
  es_ed2_family p 2 1 2 hp.pos (by norm_num) (by norm_num) (by norm_num)
    (by simpa [Nat.add_comm p 32] using h)

-- ════════════════════════════════════════════════════════════
-- §5c The Rigidity Cascade (anti-witness structure)
-- ════════════════════════════════════════════════════════════

/-!
## Divisor-adaptive families and the rigidity of exceptional primes

Schinzel's obstruction forbids covering the hard residue classes (squares mod
840) by any FIXED finite family of congruence identities. It does NOT forbid
*divisor-adaptive* constructions, where the modulus q is read off from the
factorization of a number depending on P. The theorems below are exactly such
constructions (s = 1 slice of the ED2 family):

  q ∣ (P + 4α) and q ≡ −1 (mod 4α)  ⟹  ES P.

Contrapositive (`not_ES_rigidity`): an exceptional prime P forces, for EVERY
α ≥ 1, that P + 4α has NO divisor ≡ −1 (mod 4α); already at α = 1 this means
**every prime factor of P + 4 is ≡ 1 (mod 4)** — a density ~ C/√(log) rarity.
Stacking α = 1, 2, 3, … gives a cascade of simultaneous multiplicative
constraints.
The remaining analytic gap is exactly: "these constraints cannot all hold".
-/

/-- **Shift-divisor family** (ED2 with s = 1): if q ∣ (P + 4α) and
    q ≡ −1 (mod 4α), then ES P. The modulus q is divisor-adaptive, so
    Schinzel's obstruction does not apply to this family. -/
theorem ES_of_shift_divisor (P α q : ℕ)
    (hP : 0 < P) (hα : 0 < α)
    (hq : q ∣ (P + 4 * α)) (hres : q % (4 * α) = 4 * α - 1) :
    ES P := by
  -- Decompose q = 4·α·r − 1 with r = q/(4α) + 1
  set r := q / (4 * α) + 1 with hr_def
  have hr_pos : 0 < r := by rw [hr_def]; exact Nat.succ_pos _
  have hdiv := Nat.mod_add_div q (4 * α)      -- q % (4α) + 4α·(q/(4α)) = q
  have hα4 : 1 ≤ 4 * α := by omega
  have hsub : 4 * α - 1 + 1 = 4 * α := Nat.sub_add_cancel hα4
  have hqr : q + 1 = 4 * α * r := by
    calc q + 1 = q % (4 * α) + 4 * α * (q / (4 * α)) + 1 := by rw [hdiv]
      _ = 4 * α - 1 + 4 * α * (q / (4 * α)) + 1 := by rw [hres]
      _ = 4 * α - 1 + 1 + 4 * α * (q / (4 * α)) := by ring
      _ = 4 * α + 4 * α * (q / (4 * α)) := by rw [hsub]
      _ = 4 * α * (q / (4 * α) + 1) := by ring
      _ = 4 * α * r := by rw [hr_def]
  have hq' : q = 4 * α * r - 1 := Nat.eq_sub_of_add_eq hqr
  have hdvd' : (4 * α * 1 * r - 1) ∣ (4 * α * 1 ^ 2 + P) := by
    have e1 : 4 * α * 1 * r = 4 * α * r := by ring
    have e2 : 4 * α * 1 ^ 2 + P = P + 4 * α := by ring
    rw [e1, e2, ← hq']
    exact hq
  exact es_ed2_family P α r 1 hP hα hr_pos (by norm_num) hdvd'

/-- **The simplest good-divisor family** (α = 1): any divisor q ≡ 3 (mod 4)
    of P + 4 yields ES P. -/
theorem ES_of_p4_divisor (P q : ℕ) (hP : 0 < P)
    (hq : q ∣ (P + 4)) (h3 : q % 4 = 3) : ES P :=
  ES_of_shift_divisor P 1 q hP (by norm_num)
    (by simpa using hq) (by omega)

/-- **Rigidity of exceptional primes, layer α = 1** (machine-checked
    contrapositive): if ES P fails, then P + 4 has no divisor ≡ 3 (mod 4) —
    equivalently, every prime factor of P + 4 is ≡ 1 (mod 4). -/
theorem not_ES_rigidity (P : ℕ) (hP : 0 < P) (h : ¬ ES P) :
    ∀ q : ℕ, q ∣ (P + 4) → q % 4 ≠ 3 :=
  fun q hq h3 => h (ES_of_p4_divisor P q hP hq h3)

/-- **Rigidity, all layers**: if ES P fails then for every α ≥ 1, no divisor
    of P + 4α is ≡ −1 (mod 4α). The exceptional prime must dodge infinitely
    many independent multiplicative constraints simultaneously. -/
theorem not_ES_rigidity_cascade (P : ℕ) (hP : 0 < P) (h : ¬ ES P) :
    ∀ α q : ℕ, 0 < α → q ∣ (P + 4 * α) → q % (4 * α) ≠ 4 * α - 1 :=
  fun α q hα hq hres => h (ES_of_shift_divisor P α q hP hα hq hres)

/-!
### The two doubly-sporadic primes

Empirically: the s = 1 shift-divisor family covers every hard prime EXCEPT exactly
{2521, 66529} — the same two primes that break the ED1 "u = 1" simplification.
Both fall to the general families; we also record explicit decompositions
(2521's is row 5 of Dyachenko's Table 1), verified by exact rational
arithmetic. Any future single-divisor axiom can therefore exclude these two
primes and discharge them by `ES_2521` / `ES_66529`.
-/

theorem ES_2521 : ES 2521 :=
  ⟨636, 69748, 131876031, by norm_num, by norm_num, by norm_num, by norm_num⟩

theorem ES_66529 : ES 66529 :=
  ⟨16637, 58254900, 507708871715100,
    by norm_num, by norm_num, by norm_num, by norm_num⟩

-- ════════════════════════════════════════════════════════════
-- §5d The Divisor-Pair Bridge (moved before its §5e users)
-- ════════════════════════════════════════════════════════════

/-- **Fully proved bridge.** If u, v divide p·x (with 4·x = p + r) and r ∣ (u+v),
    then ES p. Instantiates `es_r_family` with y = ((u+v)/r)·(p·x/u),
    d = v·(p·x/u). -/
theorem es_divisor_pair (p r x u v : ℕ)
    (hp : 0 < p) (hr : 0 < r)
    (hx : 4 * x = p + r)
    (hu_pos : 0 < u) (hv_pos : 0 < v)
    (hu : u ∣ p * x) (hv : v ∣ p * x)
    (hruv : r ∣ (u + v)) :
    ES p := by
  have hx_pos : 0 < x := by omega
  have hA_pos : 0 < p * x := Nat.mul_pos hp hx_pos
  have hw  : r * ((u + v) / r) = u + v := Nat.mul_div_cancel' hruv
  have hAu : u * (p * x / u) = p * x := Nat.mul_div_cancel' hu
  have hAv : v * (p * x / v) = p * x := Nat.mul_div_cancel' hv
  have hAu_pos : 0 < p * x / u := Nat.div_pos (Nat.le_of_dvd hA_pos hu) hu_pos
  have hw_pos : 0 < (u + v) / r := by
    rcases Nat.eq_zero_or_pos ((u + v) / r) with h0 | h
    · rw [h0, mul_zero] at hw; omega
    · exact h
  refine es_r_family p r x ((u + v) / r * (p * x / u)) (v * (p * x / u))
    hp hr hx (Nat.mul_pos hw_pos hAu_pos) (Nat.mul_pos hv_pos hAu_pos) ?_ ?_
  · -- r * y = p*x + d
    calc r * ((u + v) / r * (p * x / u))
        = r * ((u + v) / r) * (p * x / u) := by ring
      _ = (u + v) * (p * x / u) := by rw [hw]
      _ = u * (p * x / u) + v * (p * x / u) := by ring
      _ = p * x + v * (p * x / u) := by rw [hAu]
  · -- d ∣ p*x*y  with quotient ((u+v)/r)·(p*x/v)
    refine ⟨(u + v) / r * (p * x / v), ?_⟩
    calc p * x * ((u + v) / r * (p * x / u))
        = v * (p * x / v) * ((u + v) / r * (p * x / u)) := by rw [hAv]
      _ = v * (p * x / u) * ((u + v) / r * (p * x / v)) := by ring

-- ════════════════════════════════════════════════════════════
-- §5e Norm-Form Rigidity (the quadratic-form face of the cascade)
-- ════════════════════════════════════════════════════════════

/-!
## From congruence rigidity to quadratic forms

The rigidity layers convert into NORM-FORM statements about shifted values:

* ED2 layer α = 1: exceptional P forces every prime factor of P + 4 to be
  ≡ 1 (mod 4) ⟹ **P + 4 is a sum of two squares** (Fermat + Brahmagupta–
  Fibonacci — `not_ES_sum_two_squares` below, fully proved).
* ED1 layer r = 3: exceptional P (≡ 1 mod 4) forces 3 ∤ (P+3)/4 and every
  prime factor of (P+3)/4 to be ≡ 1 (mod 3) ⟹ (P+3)/4 is essentially a norm
  from ℚ(√−3) (`not_ES_rigidity_mod3`).

So an exceptional prime must satisfy SIMULTANEOUS norm-form representations at
nearby shifts — placing the remaining gap squarely in the theory of
correlations of sums-of-two-squares-type multiplicative functions
(Elliott / Matomäki–Radziwiłł territory), which Schinzel does not obstruct.
-/

/-- **ED1 single-divisor family** (u = 1 slice of the divisor-pair bridge):
    if d ∣ p·((p+r)/4) and r ∣ (d + 1) with r ≡ 3 (mod 4), then ES p. -/
theorem ES_of_ed1_divisor (p r d : ℕ)
    (hp : 0 < p) (h4 : p % 4 = 1) (hr3 : r % 4 = 3)
    (hd : d ∣ p * ((p + r) / 4)) (hrd : r ∣ (d + 1)) :
    ES p := by
  have h4pr : 4 ∣ (p + r) := by omega
  have h4x : 4 * ((p + r) / 4) = p + r := Nat.mul_div_cancel' h4pr
  have hx_pos : 0 < (p + r) / 4 := by omega
  have hd_pos : 0 < d := by
    rcases Nat.eq_zero_or_pos d with h0 | h
    · subst h0
      rw [zero_dvd_iff] at hd
      exact absurd hd (Nat.mul_pos hp hx_pos).ne'
    · exact h
  have hswap : r ∣ (1 + d) := by rwa [Nat.add_comm] at hrd
  exact es_divisor_pair p r ((p + r) / 4) 1 d hp (by omega) h4x
    (by norm_num) hd_pos (one_dvd _) hd hswap

/-- r = 3 layer, divisor form: a divisor d ≡ 2 (mod 3) of p·((p+3)/4)
    gives ES p. -/
theorem ES_of_x3_divisor (p d : ℕ) (hp : 0 < p) (h4 : p % 4 = 1)
    (hd : d ∣ p * ((p + 3) / 4)) (h2 : d % 3 = 2) : ES p :=
  ES_of_ed1_divisor p 3 d hp h4 (by norm_num) hd (by omega)

/-- r = 3 layer, ramified case: if 3 ∣ (p+3)/4 then ES p (pair u = v = 3). -/
theorem ES_of_x3_three (p : ℕ) (hp : 0 < p) (h4 : p % 4 = 1)
    (h3 : 3 ∣ (p + 3) / 4) : ES p := by
  have h4pr : 4 ∣ (p + 3) := by omega
  have h4x : 4 * ((p + 3) / 4) = p + 3 := Nat.mul_div_cancel' h4pr
  have h3' : (3 : ℕ) ∣ p * ((p + 3) / 4) := Dvd.dvd.mul_left h3 p
  exact es_divisor_pair p 3 ((p + 3) / 4) 3 3 hp (by norm_num) h4x
    (by norm_num) (by norm_num) h3' h3' (by norm_num)

/-- **Rigidity, ED1 r = 3 layer**: if ES p fails (p ≡ 1 mod 4), every prime
    factor of (p+3)/4 is ≡ 1 (mod 3). -/
theorem not_ES_rigidity_mod3 (p : ℕ) (hp : 0 < p) (h4 : p % 4 = 1)
    (h : ¬ ES p) :
    ∀ q : ℕ, q.Prime → q ∣ (p + 3) / 4 → q % 3 = 1 := by
  intro q hq hqx
  by_contra hne
  have hcase : q % 3 = 0 ∨ q % 3 = 2 := by
    have := hq.two_le
    omega
  rcases hcase with h0 | h2
  · -- q ≡ 0 (mod 3), q prime ⟹ q = 3 ⟹ ramified case
    have h3q : (3 : ℕ) ∣ q := Nat.dvd_of_mod_eq_zero h0
    have hq3 : q = 3 :=
      ((Nat.prime_dvd_prime_iff_eq (by decide) hq).mp h3q).symm
    exact h (ES_of_x3_three p hp h4 (hq3 ▸ hqx))
  · exact h (ES_of_x3_divisor p q hp h4 (Dvd.dvd.mul_left hqx p) h2)

/-- **Half-divisor family (new, from the w = 1 pair boundary).** If
    m ≡ 3 (mod 4) divides (p+1)/2, then ES p: writing e' = (p+1)/(2m) and
    e = 2e', r = 1 + e ≡ 3 (mod 4), one checks x = (p+r)/4 = 2e'·((m+1)/4),
    so e ∣ x and the pair u = 1, v = e has u + v = r exactly. -/
theorem ES_of_half_divisor (p m : ℕ) (hp : 0 < p) (h4 : p % 4 = 1)
    (hm : m ∣ (p + 1) / 2) (hm3 : m % 4 = 3) : ES p := by
  set M := (p + 1) / 2 with hM_def
  have hM2 : 2 * M = p + 1 := by omega
  have hModd : M % 2 = 1 := by omega
  set e' := M / m with he'_def
  have hme' : m * e' = M := Nat.mul_div_cancel' hm
  have hmodd2 : m % 2 = 1 := by omega
  have he'odd : e' % 2 = 1 := by
    by_contra hc
    obtain ⟨w, hw⟩ : 2 ∣ e' := by omega
    have h2 : 2 ∣ m * e' := ⟨m * w, by rw [hw]; ring⟩
    have h2M : 2 ∣ M := hme' ▸ h2
    omega
  -- r := 1 + 2e', d := 2e'; then r ≡ 3 (mod 4) and r = d + 1
  have hr3 : (1 + 2 * e') % 4 = 3 := by omega
  have h4dvd : 4 ∣ (p + (1 + 2 * e')) := by
    have hpar : (M + e') % 2 = 0 := by omega
    omega
  have h4x : 4 * ((p + (1 + 2 * e')) / 4) = p + (1 + 2 * e') :=
    Nat.mul_div_cancel' h4dvd
  have hxform : (p + (1 + 2 * e')) / 4 = (M + e') / 2 := by omega
  have hMplus : M + e' = e' * (m + 1) := by rw [← hme']; ring
  obtain ⟨t, ht⟩ : 4 ∣ (m + 1) := by omega
  have hE : M + e' = 4 * (e' * t) := by rw [hMplus, ht]; ring
  have hx2 : (p + (1 + 2 * e')) / 4 = 2 * (e' * t) := by omega
  have hd : 2 * e' ∣ p * ((p + (1 + 2 * e')) / 4) :=
    ⟨p * t, by rw [hx2]; ring⟩
  exact ES_of_ed1_divisor p (1 + 2 * e') (2 * e') hp h4 hr3 hd ⟨1, by ring⟩

/-- **Rigidity, half-divisor layer**: an exceptional p ≡ 1 (mod 4) forces
    every divisor of (p+1)/2 to be ≢ 3 (mod 4) — i.e. (p+1)/2 is
    1-mod-4-pure, essentially a second forced sum-of-two-squares alongside
    P + 4. The norm-form cascade deepens. -/
theorem not_ES_rigidity_half (p : ℕ) (hp : 0 < p) (h4 : p % 4 = 1)
    (h : ¬ ES p) :
    ∀ m : ℕ, m ∣ (p + 1) / 2 → m % 4 ≠ 3 :=
  fun m hm hm3 => h (ES_of_half_divisor p m hp h4 hm hm3)

/-- **The u = k hierarchy (general exact-pair family).** For any k ≥ 1:
    if e ∣ (p + k) with e ≡ 3 − k (mod 4), m := (p+k)/e ≡ 3 (mod 4), and
    e·(m+1) ≡ 0 (mod 4k), then ES p via the EXACT pair u = k, v = e with
    r = k + e ≡ 3 (mod 4) and x = (p+r)/4 = e(m+1)/4 divisible by both k
    and e. k = 1 is the half-divisor family; every k yields a new
    rigidity layer (contrapositively, an exceptional p defeats the
    congruence conditions at EVERY k ≥ 1 simultaneously). -/
theorem ES_of_u_k_family (p k e : ℕ) (hp : 0 < p) (h4 : p % 4 = 1)
    (hk : 0 < k) (he : 0 < e)
    (he_dvd : e ∣ (p + k))
    (hres : e % 4 = (3 + 4 - k % 4) % 4)
    (hm : ((p + k) / e) % 4 = 3)
    (hcond : (e * (((p + k) / e) + 1)) % (4 * k) = 0) :
    ES p := by
  set m := (p + k) / e with hm_def
  have hem : e * m = p + k := Nat.mul_div_cancel' he_dvd
  obtain ⟨j, hj⟩ : 4 ∣ (m + 1) := by omega
  -- r := k + e ≡ 3 (mod 4)
  have hr3 : (k + e) % 4 = 3 := by omega
  -- p + r = e·(m+1) = 4·e·j
  have hpr : p + (k + e) = e * (m + 1) := by
    calc p + (k + e) = e * m + e := by rw [hem]; ring
      _ = e * (m + 1) := by ring
  have h4dvd : 4 ∣ (p + (k + e)) := ⟨e * j, by rw [hpr, hj]; ring⟩
  have h4x : 4 * ((p + (k + e)) / 4) = p + (k + e) := Nat.mul_div_cancel' h4dvd
  obtain ⟨w, hw⟩ : 4 * k ∣ e * (m + 1) := Nat.dvd_of_mod_eq_zero hcond
  have hxj : (p + (k + e)) / 4 = e * j := by
    rw [hpr, hj]
    have hEj : e * (4 * j) = 4 * (e * j) := by ring
    omega
  have hxw : (p + (k + e)) / 4 = k * w := by
    rw [hpr, hw]
    have hKw : 4 * k * w = 4 * (k * w) := by ring
    omega
  have hkx : k ∣ p * ((p + (k + e)) / 4) := Dvd.dvd.mul_left ⟨w, hxw⟩ p
  have hex : e ∣ p * ((p + (k + e)) / 4) := Dvd.dvd.mul_left ⟨j, hxj⟩ p
  exact es_divisor_pair p (k + e) ((p + (k + e)) / 4) k e hp (by omega) h4x
    hk he hkx hex (dvd_refl _)

/-- The u = 2 family: e ∣ (p + 2), e ≡ 1 (mod 4), m = (p+2)/e ≡ 3 (mod 4),
    and e·(m+1) ≡ 0 (mod 8) give ES p. -/
theorem ES_of_two_family (p e : ℕ) (hp : 0 < p) (h4 : p % 4 = 1) (he : 0 < e)
    (he_dvd : e ∣ (p + 2)) (hres : e % 4 = 1)
    (hm : ((p + 2) / e) % 4 = 3)
    (hcond : (e * (((p + 2) / e) + 1)) % 8 = 0) : ES p :=
  ES_of_u_k_family p 2 e hp h4 (by norm_num) he he_dvd
    (by simpa using hres) hm (by simpa using hcond)


/-- Brahmagupta–Fibonacci composition + Fermat's two-square theorem:
    a positive natural all of whose prime factors are ≡ 1 (mod 4) is a sum
    of two integer squares. -/
theorem sq_add_sq_of_factors_one_mod_four :
    ∀ n : ℕ, 0 < n → (∀ q : ℕ, q.Prime → q ∣ n → q % 4 = 1) →
    ∃ a b : ℤ, (n : ℤ) = a ^ 2 + b ^ 2 := by
  intro n
  induction n using Nat.strongRecOn with
  | _ n ih =>
    intro hn hfac
    by_cases h1 : n = 1
    · exact ⟨1, 0, by norm_num [h1]⟩
    · set q := n.minFac with hq_def
      have hq_prime : q.Prime := Nat.minFac_prime h1
      have hq_dvd : q ∣ n := Nat.minFac_dvd n
      have hq1 : q % 4 = 1 := hfac q hq_prime hq_dvd
      haveI : Fact q.Prime := ⟨hq_prime⟩
      obtain ⟨a, b, hab⟩ := Nat.Prime.sq_add_sq (p := q) (by omega)
      have hm_pos : 0 < n / q := Nat.div_pos (Nat.le_of_dvd hn hq_dvd) hq_prime.pos
      have hm_lt : n / q < n := Nat.div_lt_self hn hq_prime.one_lt
      have hm_fac : ∀ p : ℕ, p.Prime → p ∣ n / q → p % 4 = 1 :=
        fun p hp hpd => hfac p hp (hpd.trans (Nat.div_dvd_of_dvd hq_dvd))
      obtain ⟨c, d, hcd⟩ := ih (n / q) hm_lt hm_pos hm_fac
      refine ⟨a * c - b * d, a * d + b * c, ?_⟩
      have hnq : (n : ℤ) = (q : ℤ) * ((n / q : ℕ) : ℤ) := by
        exact_mod_cast (Nat.mul_div_cancel' hq_dvd).symm
      have habZ : (q : ℤ) = (a : ℤ) ^ 2 + (b : ℤ) ^ 2 := by exact_mod_cast hab.symm
      rw [hnq, hcd, habZ]
      ring

/-- **Norm-form rigidity, layer α = 1** (fully proved): an exceptional
    P ≡ 1 (mod 4) forces P + 4 to be a sum of two squares. -/
theorem not_ES_sum_two_squares (P : ℕ) (hP : 0 < P) (h4 : P % 4 = 1)
    (h : ¬ ES P) : ∃ a b : ℤ, (P : ℤ) + 4 = a ^ 2 + b ^ 2 := by
  have hfac : ∀ q : ℕ, q.Prime → q ∣ (P + 4) → q % 4 = 1 := by
    intro q hq hqd
    rcases hq.eq_two_or_odd with h2 | hoddq
    · subst h2
      obtain ⟨k, hk⟩ := hqd
      omega
    · have h3 := not_ES_rigidity P hP h q hqd
      omega
  obtain ⟨a, b, hab⟩ := sq_add_sq_of_factors_one_mod_four (P + 4) (by omega) hfac
  refine ⟨a, b, ?_⟩
  push_cast at hab
  linarith [hab]

-- ════════════════════════════════════════════════════════════
-- §6 The Divisor-Pair Bridge & Minimal Witness Axiom
-- ════════════════════════════════════════════════════════════

/-!
## The Minimal Witness Axiom

Classical two-unit-fraction criterion: r/A = 1/y + 1/z (A = p·x) iff there exist
divisors u, v of A with r ∣ (u+v). The bridge is FULLY PROVED above
(`es_divisor_pair`, §5d): it feeds y = ((u+v)/r)·(A/u) and d = v·(A/u) into
`es_r_family`.

The only unproved statement is `good_divisor_exists` (form (W)): every prime
p ≡ 1 mod 4 admits r ≡ 3 mod 4 (forced by 4 ∣ p+r) and a divisor pair.
Experimental status:
  - all 20,513 hard primes ≤ 10^7: witness exists, max minimal r = 107;
  - r/log²p ≤ 0.457, stable across the range;
  - the u = 1 simplification FAILS (p = 2521) — the pair form is minimal;
  - The cited lattice argument in arXiv:2511.07465v1 has a false box lemma
    (Proposition 9.25); see `DyachenkoAudit.lean`.

(The historical finite list of 71 r-values ≡ 3 (mod 4) sufficient up to 10^10
is retained in the project notes; it is superseded by the unbounded form (W).)
-/

/-- **Structural fact (proved): the diagonal pair is vacuous.** For a prime
    p ≡ 1 (mod 4) no r ≡ 3 (mod 4) divides x = (p+r)/4 — since r ∣ x forces
    r ∣ 4x = p + r, hence r ∣ p, hence r = p ≡ 1 (mod 4): contradiction.
    Consequence: the "ramified" layers (e.g. 3 ∣ x) can never occur, so the
    cascade needs only the shift and ED1 families below.
 -/
theorem no_diagonal_witness (p : ℕ) (hp : Nat.Prime p) (h4 : p % 4 = 1)
    (r : ℕ) (hr3 : r % 4 = 3) : ¬ r ∣ (p + r) / 4 := by
  intro hrx
  have h4pr : 4 ∣ (p + r) := by omega
  have h4x : 4 * ((p + r) / 4) = p + r := Nat.mul_div_cancel' h4pr
  have h1 : r ∣ r + p := by
    have h2 : r ∣ 4 * ((p + r) / 4) := Dvd.dvd.mul_left hrx 4
    rw [h4x] at h2
    rwa [Nat.add_comm] at h2
  have hrp : r ∣ p := (Nat.dvd_add_right (dvd_refl r)).mp h1
  rcases hp.eq_one_or_self_of_dvd r hrp with h | h <;> omega

/-- **Axiom (W⁰) — the door, narrowed to a set with no known member.**

    The axiom now applies ONLY to a prime p that simultaneously
      (a) lies in the six hard residues mod 840 (the Schinzel-obstructed
          classes: squares of units — no finite identity family can cover them);
      (b) is not the single sporadic 2521 (discharged by `ES_2521`);
      (c) **`hshift`**: for EVERY α ≥ 1, no divisor of p + 4α is ≡ −1 (mod 4α)
          — i.e. the whole infinite shift-divisor family fails
          (else `ES_of_shift_divisor` finishes, unconditionally);
      (d) **`hed1`**: for EVERY r ≡ 3 (mod 4), no divisor d of p·((p+r)/4)
          satisfies r ∣ d+1 — the whole infinite ED1 single-divisor family
          fails (else `ES_of_ed1_divisor` finishes, unconditionally);
      (e) **`huk`**: for EVERY k ≥ 1 and every e ∣ (p+k) with
          e ≡ 3−k (mod 4) and m = (p+k)/e ≡ 3 (mod 4), the congruence
          e(m+1) ≡ 0 (mod 4k) fails — the whole u = k exact-pair hierarchy
          fails (else `ES_of_u_k_family` finishes, unconditionally).

    Measured scope ( α,r ≤ 1200): over ALL 6628 hard primes
    ≤ 3·10⁶ the set of primes satisfying (a)–(d) is **exactly {2521}**, which
    (b) removes. So the axiom currently has **no known instance whatsoever**,
    while its conclusion (a divisor PAIR witness) has never failed anywhere
    (all 20,513 hard primes ≤ 10⁷, r ≤ 107 ≤ 0.457·log²p).

 -/
axiom good_divisor_exists (p : ℕ) (hp : Nat.Prime p)
    (h840 : p % 840 = 1 ∨ p % 840 = 121 ∨ p % 840 = 169 ∨
            p % 840 = 289 ∨ p % 840 = 361 ∨ p % 840 = 529)
    (hsp : p ≠ 2521)
    (hshift : ∀ α q : ℕ, 0 < α → q ∣ (p + 4 * α) → q % (4 * α) ≠ 4 * α - 1)
    (hed1 : ∀ r d : ℕ, r % 4 = 3 → d ∣ p * ((p + r) / 4) → ¬ r ∣ (d + 1))
    (huk : ∀ k e : ℕ, 0 < k → 0 < e → e ∣ (p + k) →
           e % 4 = (3 + 4 - k % 4) % 4 → ((p + k) / e) % 4 = 3 →
           (e * (((p + k) / e) + 1)) % (4 * k) ≠ 0) :
    ∃ r u v : ℕ, r % 4 = 3 ∧ 0 < u ∧ 0 < v ∧
      u ∣ p * ((p + r) / 4) ∧ v ∣ p * ((p + r) / 4) ∧ r ∣ (u + v)

-- ════════════════════════════════════════════════════════════
-- §7 ES for all primes ≡ 1 mod 4
-- ════════════════════════════════════════════════════════════

/-- **Rigid primes** — the axiom's domain as a first-class definition:
    primes in the Schinzel-obstructed classes that defeat ALL THREE infinite
    proved witness families (shift ∀α, ED1 ∀r, exact-pair ∀k) and are not the
    discharged sporadic 2521. Empirically: no rigid prime ≤ 3·10⁶ exists. -/
def RigidPrime (p : ℕ) : Prop :=
  p.Prime ∧ p ≠ 2521 ∧
  (p % 840 = 1 ∨ p % 840 = 121 ∨ p % 840 = 169 ∨
   p % 840 = 289 ∨ p % 840 = 361 ∨ p % 840 = 529) ∧
  (∀ α q : ℕ, 0 < α → q ∣ (p + 4 * α) → q % (4 * α) ≠ 4 * α - 1) ∧
  (∀ r d : ℕ, r % 4 = 3 → d ∣ p * ((p + r) / 4) → ¬ r ∣ (d + 1)) ∧
  (∀ k e : ℕ, 0 < k → 0 < e → e ∣ (p + k) →
   e % 4 = (3 + 4 - k % 4) % 4 → ((p + k) / e) % 4 = 3 →
   (e * (((p + k) / e) + 1)) % (4 * k) ≠ 0)

/-- Axiom-free variant: every hard-residue prime either satisfies ES or is
    rigid. The entire search structure is unconditional; only the last branch
    labels the prime instead of invoking the axiom. -/
theorem ES_hard_residues_or_rigid {p : ℕ} (hp : Nat.Prime p)
    (h : p % 840 = 1 ∨ p % 840 = 121 ∨ p % 840 = 169 ∨
         p % 840 = 289 ∨ p % 840 = 361 ∨ p % 840 = 529) :
    ES p ∨ RigidPrime p := by
  have h4 : p % 4 = 1 := by rcases h with h | h | h | h | h | h <;> omega
  -- The single sporadic prime, by explicit witness
  by_cases hsp : p = 2521
  · subst hsp; exact Or.inl ES_2521
  -- Family 1 (all α): a divisor of p + 4α that is ≡ −1 (mod 4α)
  by_cases hshift : ∀ α q : ℕ, 0 < α → q ∣ (p + 4 * α) → q % (4 * α) ≠ 4 * α - 1
  case neg =>
    push_neg at hshift
    obtain ⟨α, q, hα, hq, hres⟩ := hshift
    exact Or.inl (ES_of_shift_divisor p α q hp.pos hα hq hres)
  -- Family 2 (all r ≡ 3 mod 4): a divisor d of p·x with r ∣ d + 1
  by_cases hed1 : ∀ r d : ℕ, r % 4 = 3 → d ∣ p * ((p + r) / 4) → ¬ r ∣ (d + 1)
  case neg =>
    push_neg at hed1
    obtain ⟨r, d, hr3, hd, hrd⟩ := hed1
    exact Or.inl (ES_of_ed1_divisor p r d hp.pos h4 hr3 hd hrd)
  -- Family 3 (all k ≥ 1): the exact-pair hierarchy u = k, v = e
  by_cases huk : ∀ k e : ℕ, 0 < k → 0 < e → e ∣ (p + k) →
      e % 4 = (3 + 4 - k % 4) % 4 → ((p + k) / e) % 4 = 3 →
      (e * (((p + k) / e) + 1)) % (4 * k) ≠ 0
  case neg =>
    push_neg at huk
    obtain ⟨k, e, hk, he, hdvd, hres, hm, hcond⟩ := huk
    exact Or.inl (ES_of_u_k_family p k e hp.pos h4 hk he hdvd hres hm hcond)
  -- Every level of all three infinite families fails: p is rigid by definition.
  exact Or.inr ⟨hp, hsp, h, hshift, hed1, huk⟩

/-- Hard-residue primes: ES holds — by the axiom-free search above, or (for
    rigid primes only) by the constructive witness axiom. -/
theorem ES_hard_residues {p : ℕ} (hp : Nat.Prime p)
    (h : p % 840 = 1 ∨ p % 840 = 121 ∨ p % 840 = 169 ∨
         p % 840 = 289 ∨ p % 840 = 361 ∨ p % 840 = 529) : ES p := by
  rcases ES_hard_residues_or_rigid hp h with hes | hrig
  · exact hes
  · obtain ⟨hp', hsp, h840, hshift, hed1, huk⟩ := hrig
    obtain ⟨r, u, v, hr3, hu_pos, hv_pos, hu, hv, hruv⟩ :=
      good_divisor_exists p hp h840 hsp hshift hed1 huk
    have h4pr : 4 ∣ (p + r) := by omega
    have h4x  : 4 * ((p + r) / 4) = p + r := Nat.mul_div_cancel' h4pr
    exact es_divisor_pair p r ((p + r) / 4) u v hp.pos (by omega) h4x
      hu_pos hv_pos hu hv hruv

-- ════════════════════════════════════════════════════════════
-- §8 Witnesses for residues mod 840
-- ════════════════════════════════════════════════════════════

-- Non-hard residues mod 840 (covered by the ED2/conic specializations)
theorem ES_r73   {p : ℕ} (hp : Nat.Prime p) (h : p % 840 = 73)  : ES p :=
  ES_k2_d1 hp (by omega)
theorem ES_r241  {p : ℕ} (hp : Nat.Prime p) (h : p % 840 = 241) : ES p :=
  ES_k2_d1 hp (by omega)
theorem ES_r409  {p : ℕ} (hp : Nat.Prime p) (h : p % 840 = 409) : ES p :=
  ES_k2_d1 hp (by omega)
theorem ES_r577  {p : ℕ} (hp : Nat.Prime p) (h : p % 840 = 577) : ES p :=
  ES_k2_d1 hp (by omega)
theorem ES_r745  {p : ℕ} (hp : Nat.Prime p) (h : p % 840 = 745) : ES p :=
  ES_k2_d1 hp (by omega)
theorem ES_r97   {p : ℕ} (hp : Nat.Prime p) (h : p % 840 = 97)  : ES p :=
  ES_k2_d2 hp (by omega)
theorem ES_r265  {p : ℕ} (hp : Nat.Prime p) (h : p % 840 = 265) : ES p :=
  ES_k2_d2 hp (by omega)
theorem ES_r433  {p : ℕ} (hp : Nat.Prime p) (h : p % 840 = 433) : ES p :=
  ES_k2_d2 hp (by omega)
theorem ES_r601  {p : ℕ} (hp : Nat.Prime p) (h : p % 840 = 601) : ES p :=
  ES_k2_d2 hp (by omega)
theorem ES_r769  {p : ℕ} (hp : Nat.Prime p) (h : p % 840 = 769) : ES p :=
  ES_k2_d2 hp (by omega)
theorem ES_r145  {p : ℕ} (hp : Nat.Prime p) (h : p % 840 = 145) : ES p :=
  ES_k2_d4 hp (by omega)
theorem ES_r313  {p : ℕ} (hp : Nat.Prime p) (h : p % 840 = 313) : ES p :=
  ES_k2_d4 hp (by omega)
theorem ES_r481  {p : ℕ} (hp : Nat.Prime p) (h : p % 840 = 481) : ES p :=
  ES_k2_d4 hp (by omega)
theorem ES_r649  {p : ℕ} (hp : Nat.Prime p) (h : p % 840 = 649) : ES p :=
  ES_k2_d4 hp (by omega)
theorem ES_r817  {p : ℕ} (hp : Nat.Prime p) (h : p % 840 = 817) : ES p :=
  ES_k2_d4 hp (by omega)
theorem ES_r217  {p : ℕ} (hp : Nat.Prime p) (h : p % 840 = 217) : ES p :=
  ES_k4_d2 hp (by omega)
theorem ES_r337  {p : ℕ} (hp : Nat.Prime p) (h : p % 840 = 337) : ES p :=
  ES_k4_d2 hp (by omega)
theorem ES_r457  {p : ℕ} (hp : Nat.Prime p) (h : p % 840 = 457) : ES p :=
  ES_k4_d2 hp (by omega)
theorem ES_r697  {p : ℕ} (hp : Nat.Prime p) (h : p % 840 = 697) : ES p :=
  ES_k4_d2 hp (by omega)
theorem ES_r193  {p : ℕ} (hp : Nat.Prime p) (h : p % 840 = 193) : ES p :=
  ES_k4_d8 hp (by omega)
theorem ES_r553  {p : ℕ} (hp : Nat.Prime p) (h : p % 840 = 553) : ES p :=
  ES_k4_d8 hp (by omega)
theorem ES_r673  {p : ℕ} (hp : Nat.Prime p) (h : p % 840 = 673) : ES p :=
  ES_k4_d8 hp (by omega)
theorem ES_r793  {p : ℕ} (hp : Nat.Prime p) (h : p % 840 = 793) : ES p :=
  ES_k4_d8 hp (by omega)

-- Hard residues mod 840: {1,121,169,289,361,529} — handled in §7
-- (ES_hard_residues: rigidity layers unconditionally, axiom only as last resort)

-- ════════════════════════════════════════════════════════════
-- §9 p ≡ 1 mod 24: full case split
-- ════════════════════════════════════════════════════════════

theorem ES_prime_mod24_one {p : ℕ} (hp : Nat.Prime p) (h : p % 24 = 1) : ES p := by
  obtain ⟨r, hr_def⟩ : ∃ r, r = p % 840 := ⟨p % 840, rfl⟩
  have hr_lt : r < 840 := by rw [hr_def]; exact Nat.mod_lt _ (by norm_num)
  have hr24  : r % 24 = 1 := by rw [hr_def]; omega
  have h5 : p % 5 ≠ 0 := fun h0 =>
    absurd (hp.eq_one_or_self_of_dvd 5 (Nat.dvd_of_mod_eq_zero h0)) (by omega)
  have h7 : p % 7 ≠ 0 := fun h0 =>
    absurd (hp.eq_one_or_self_of_dvd 7 (Nat.dvd_of_mod_eq_zero h0)) (by omega)
  have hr5 : r % 5 ≠ 0 := by rw [hr_def]; omega
  have hr7 : r % 7 ≠ 0 := by rw [hr_def]; omega
  -- Split on hard vs. non-hard residues
  by_cases hhard : r = 1 ∨ r = 121 ∨ r = 169 ∨ r = 289 ∨ r = 361 ∨ r = 529
  · exact ES_hard_residues hp (by rcases hhard with h' | h' | h' | h' | h' | h' <;>
      rw [hr_def] at h' <;> omega)
  · -- Remaining residues mod 840 with p % 24 = 1 are covered by the ED2 families
    have hcov : p % 840 = 73  ∨ p % 840 = 97  ∨ p % 840 = 145 ∨ p % 840 = 193 ∨
                p % 840 = 217 ∨ p % 840 = 241 ∨ p % 840 = 265 ∨ p % 840 = 313 ∨
                p % 840 = 337 ∨ p % 840 = 409 ∨ p % 840 = 433 ∨ p % 840 = 457 ∨
                p % 840 = 481 ∨ p % 840 = 553 ∨ p % 840 = 577 ∨ p % 840 = 601 ∨
                p % 840 = 649 ∨ p % 840 = 673 ∨ p % 840 = 697 ∨ p % 840 = 745 ∨
                p % 840 = 769 ∨ p % 840 = 793 ∨ p % 840 = 817 := by
      rw [hr_def] at hr24 hr5 hr7 hhard
      -- p % 840 = 24j + 1 with j < 35: reduce 840 cases to 35
      obtain ⟨j, hj⟩ : ∃ j, p % 840 = 24 * j + 1 :=
        ⟨(p % 840) / 24, by omega⟩
      have hj_lt : j < 35 := by omega
      interval_cases j <;> omega
    rcases hcov with h | h | h | h | h | h | h | h | h | h | h | h | h |
                      h | h | h | h | h | h | h | h | h | h
    all_goals first
      | exact ES_r73  hp h | exact ES_r97  hp h | exact ES_r145 hp h
      | exact ES_r193 hp h | exact ES_r217 hp h | exact ES_r241 hp h
      | exact ES_r265 hp h | exact ES_r313 hp h | exact ES_r337 hp h
      | exact ES_r409 hp h | exact ES_r433 hp h | exact ES_r457 hp h
      | exact ES_r481 hp h | exact ES_r553 hp h | exact ES_r577 hp h
      | exact ES_r601 hp h | exact ES_r649 hp h | exact ES_r673 hp h
      | exact ES_r697 hp h | exact ES_r745 hp h | exact ES_r769 hp h
      | exact ES_r793 hp h | exact ES_r817 hp h

-- ════════════════════════════════════════════════════════════
-- §10 ES for all primes
-- ════════════════════════════════════════════════════════════
/-- ES holds for every prime p.
- For p ≡ 3 mod 4: direct elementary families.
- For p ≡ 1 mod 4: the divisor-pair bridge (es_divisor_pair) with a witness from
  good_divisor_exists — r ≡ 3 mod 4 (forced), r ∣ (u+v), covering the infinite tail.
- The witness for the remaining primes is an additional axiom.
-/
theorem ES_prime (p : ℕ) (hp : Nat.Prime p) : ES p := by
  -- Handle p = 2 directly
  by_cases h2 : p = 2
  · subst h2; exact ⟨1, 2, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
  -- p is odd
  have hodd : p % 2 = 1 := Nat.odd_iff.mp (hp.odd_of_ne_two h2)
  -- Case split on p mod 8
  rcases show p % 8 = 1 ∨ p % 8 = 3 ∨ p % 8 = 5 ∨ p % 8 = 7 from by omega
    with h1 | h3 | h5 | h7
  · -- p ≡ 1 mod 8: split on p mod 24 (p ≡ 9 mod 24 impossible: 3 ∤ p)
    rcases show p % 24 = 1 ∨ p % 24 = 17 from by
        have h3' : p % 3 ≠ 0 := by
          intro h0
          have h3p : (3 : ℕ) ∣ p := Nat.dvd_of_mod_eq_zero h0
          rcases hp.eq_one_or_self_of_dvd 3 h3p with h' | h' <;> omega
        omega
      with h1' | h17
    · exact ES_prime_mod24_one hp h1'
    · -- p ≡ 17 mod 24: p ≡ 2 mod 3
      exact ES_for_mod3_eq2 hp.pos (by omega)
  · -- p ≡ 3 mod 8: p ≡ 3 mod 4
    exact ES_for_mod4_eq3 hp.pos (by omega)
  · -- p ≡ 5 mod 8
    exact ES_prime_mod8_eq5 hp h5
  · -- p ≡ 7 mod 8: p ≡ 3 mod 4
    exact ES_for_mod4_eq3 hp.pos (by omega)

-- ════════════════════════════════════════════════════════════
-- §7b The axiom-free dichotomy: every prime is ES or rigid
-- ════════════════════════════════════════════════════════════

theorem ES_prime_mod24_one_or_rigid {p : ℕ} (hp : Nat.Prime p) (h : p % 24 = 1) :
    ES p ∨ RigidPrime p := by
  obtain ⟨r, hr_def⟩ : ∃ r, r = p % 840 := ⟨p % 840, rfl⟩
  have hr_lt : r < 840 := by rw [hr_def]; exact Nat.mod_lt _ (by norm_num)
  have hr24  : r % 24 = 1 := by rw [hr_def]; omega
  have h5 : p % 5 ≠ 0 := fun h0 =>
    absurd (hp.eq_one_or_self_of_dvd 5 (Nat.dvd_of_mod_eq_zero h0)) (by omega)
  have h7 : p % 7 ≠ 0 := fun h0 =>
    absurd (hp.eq_one_or_self_of_dvd 7 (Nat.dvd_of_mod_eq_zero h0)) (by omega)
  have hr5 : r % 5 ≠ 0 := by rw [hr_def]; omega
  have hr7 : r % 7 ≠ 0 := by rw [hr_def]; omega
  by_cases hhard : r = 1 ∨ r = 121 ∨ r = 169 ∨ r = 289 ∨ r = 361 ∨ r = 529
  · exact ES_hard_residues_or_rigid hp (by rcases hhard with h' | h' | h' | h' | h' | h' <;>
      rw [hr_def] at h' <;> omega)
  · have hcov : p % 840 = 73  ∨ p % 840 = 97  ∨ p % 840 = 145 ∨ p % 840 = 193 ∨
                p % 840 = 217 ∨ p % 840 = 241 ∨ p % 840 = 265 ∨ p % 840 = 313 ∨
                p % 840 = 337 ∨ p % 840 = 409 ∨ p % 840 = 433 ∨ p % 840 = 457 ∨
                p % 840 = 481 ∨ p % 840 = 553 ∨ p % 840 = 577 ∨ p % 840 = 601 ∨
                p % 840 = 649 ∨ p % 840 = 673 ∨ p % 840 = 697 ∨ p % 840 = 745 ∨
                p % 840 = 769 ∨ p % 840 = 793 ∨ p % 840 = 817 := by
      rw [hr_def] at hr24 hr5 hr7 hhard
      obtain ⟨j, hj⟩ : ∃ j, p % 840 = 24 * j + 1 :=
        ⟨(p % 840) / 24, by omega⟩
      have hj_lt : j < 35 := by omega
      interval_cases j <;> omega
    rcases hcov with h | h | h | h | h | h | h | h | h | h | h | h | h |
                      h | h | h | h | h | h | h | h | h | h
    all_goals first
      | exact Or.inl (ES_r73  hp h) | exact Or.inl (ES_r97  hp h)
      | exact Or.inl (ES_r145 hp h) | exact Or.inl (ES_r193 hp h)
      | exact Or.inl (ES_r217 hp h) | exact Or.inl (ES_r241 hp h)
      | exact Or.inl (ES_r265 hp h) | exact Or.inl (ES_r313 hp h)
      | exact Or.inl (ES_r337 hp h) | exact Or.inl (ES_r409 hp h)
      | exact Or.inl (ES_r433 hp h) | exact Or.inl (ES_r457 hp h)
      | exact Or.inl (ES_r481 hp h) | exact Or.inl (ES_r553 hp h)
      | exact Or.inl (ES_r577 hp h) | exact Or.inl (ES_r601 hp h)
      | exact Or.inl (ES_r649 hp h) | exact Or.inl (ES_r673 hp h)
      | exact Or.inl (ES_r697 hp h) | exact Or.inl (ES_r745 hp h)
      | exact Or.inl (ES_r769 hp h) | exact Or.inl (ES_r793 hp h)
      | exact Or.inl (ES_r817 hp h)

theorem ES_prime_or_rigid (p : ℕ) (hp : Nat.Prime p) : ES p ∨ RigidPrime p := by
  by_cases h2 : p = 2
  · subst h2; exact Or.inl ⟨1, 2, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
  have hodd : p % 2 = 1 := Nat.odd_iff.mp (hp.odd_of_ne_two h2)
  rcases show p % 8 = 1 ∨ p % 8 = 3 ∨ p % 8 = 5 ∨ p % 8 = 7 from by omega
    with h1 | h3 | h5 | h7
  · rcases show p % 24 = 1 ∨ p % 24 = 17 from by
        have h3' : p % 3 ≠ 0 := by
          intro h0
          rcases hp.eq_one_or_self_of_dvd 3 (Nat.dvd_of_mod_eq_zero h0) with h' | h' <;> omega
        omega
      with h1' | h17
    · exact ES_prime_mod24_one_or_rigid hp h1'
    · exact Or.inl (ES_for_mod3_eq2 hp.pos (by omega))
  · exact Or.inl (ES_for_mod4_eq3 hp.pos (by omega))
  · exact Or.inl (ES_prime_mod8_eq5 hp h5)
  · exact Or.inl (ES_for_mod4_eq3 hp.pos (by omega))

theorem ES_of_not_rigid (p : ℕ) (hp : Nat.Prime p) (h : ¬ RigidPrime p) : ES p := by
  rcases ES_prime_or_rigid p hp with hes | hrig
  · exact hes
  · exact absurd hrig h

-- ════════════════════════════════════════════════════════════
-- §11 Scaling
-- ════════════════════════════════════════════════════════════

theorem ES_scale {a : ℕ} (ha : ES a) (_ha_pos : 0 < a) {b : ℕ} (hb : 0 < b) :
    ES (a * b) := by
  obtain ⟨x, y, z, hx, hy, hz, heq⟩ := ha
  refine ⟨b * x, b * y, b * z, by positivity, by positivity, by positivity, ?_⟩
  simpa only [Nat.cast_mul, mul_comm (b : ℚ), ← div_div, add_div]
    using congrArg (fun q : ℚ => q / b) heq

-- ════════════════════════════════════════════════════════════
-- §12 Main Theorem
-- ════════════════════════════════════════════════════════════

/-- The Erdős–Straus Conjecture: for all n ≥ 2, 4/n = 1/x + 1/y + 1/z
    for some positive integers x, y, z.

    Proof is complete except for `good_divisor_exists` (form (W)), which is:
    - Strictly weaker than the previous `es_witness_exists` axiom (the bridge
      (W) → ES p is now fully proved as `es_divisor_pair`)
    - Computationally verified for all hard primes up to 10^7 (max r = 107)
    - Not discharged by the cited affine-lattice argument (see `DyachenkoAudit.lean`).
    -/
theorem ErdosStraus_conjecture : ∀ n : ℕ, 2 ≤ n → ES n := by
  intro n
  induction n using Nat.strongRecOn with
  | _ n ih => ?_
  intro hn
  -- Case 1: 4 | n
  by_cases h4 : 4 ∣ n
  · obtain ⟨k, rfl⟩ := h4; exact ES_of_four_dvd (by omega)
  -- Case 2: n ≡ 2 mod 4 (reduce to n/2 which is odd)
  by_cases h2 : n % 4 = 2
  · -- n = 2*(n/2), and n/2 ≥ 2 (since n ≥ 6 when n≡2 mod 4 and n≥4; check n=2 separately)
    by_cases hbase : n = 2
    · subst hbase; exact ⟨1, 2, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · -- n ≥ 6, n/2 ≥ 3 ≥ 2
      have hm_ge  : 2 ≤ n / 2  := by omega
      have hm_lt  : n / 2 < n  := Nat.div_lt_self (by omega) (by norm_num)
      have hm_pos : 0 < n / 2  := by omega
      have hn2 : n / 2 * 2 = n := by omega
      simpa [hn2] using ES_scale (ih (n / 2) hm_lt hm_ge) hm_pos (show 0 < 2 by norm_num)
  -- Case 3: n is prime
  by_cases hprime : n.Prime
  · exact ES_prime n hprime
  -- Case 4: n is composite and odd (or ≡ 1 mod 4)
  -- Factor out the smallest prime factor
  have hn2 : 2 ≤ n := hn
  set d := n.minFac with hd_def
  have hd_prime  : Nat.Prime d := Nat.minFac_prime (by omega)
  have hdn       : d ∣ n := Nat.minFac_dvd n
  have hnd       : d * (n / d) = n := Nat.mul_div_cancel' hdn
  -- n/d ≥ 2 (since n is composite, n/d ≠ 1)
  have hm_ge : 2 ≤ n / d := by
    have hm_pos : 0 < n / d := Nat.div_pos (Nat.le_of_dvd (by omega) hdn) hd_prime.pos
    rcases (Nat.succ_le_of_lt hm_pos).eq_or_lt with h1 | h1
    · -- n/d = 1 → n = d → n prime, contradiction
      exfalso; apply hprime; rw [← hnd, ← h1]; simp [hd_prime]
    · omega
  have hm_lt : n / d < n :=
    Nat.div_lt_self (by omega) (Nat.lt_of_lt_of_le (by norm_num) hd_prime.two_le)
  have hnd' : n / d * d = n := Nat.div_mul_cancel hdn
  simpa [hnd'] using ES_scale (ih (n / d) hm_lt hm_ge) (by omega) hd_prime.pos

-- ════════════════════════════════════════════════════════════
-- §13 Density reduction (Path 1): ES for all n ⟺ ES on rigid primes
-- ════════════════════════════════════════════════════════════

/-- Scaling contrapositive: if ES n fails, ES fails on every positive divisor. -/
theorem not_ES_of_dvd {n a : ℕ} (hn : 0 < n) (ha : 0 < a) (hd : a ∣ n)
    (h : ¬ ES n) : ¬ ES a := by
  intro ha'
  have hb : 0 < n / a := Nat.div_pos (Nat.le_of_dvd hn hd) ha
  have hnab : a * (n / a) = n := Nat.mul_div_cancel' hd
  exact h (hnab ▸ ES_scale ha' ha hb)

/-- **Headline reduction (axiom-free).** The Erdős–Straus conjecture holds for
    ALL n ≥ 2 if and only if it holds for the rigid primes — the (empirically
    empty) set of primes defeating every proved witness family. -/
theorem ES_all_iff_rigid :
    (∀ n : ℕ, 2 ≤ n → ES n) ↔ (∀ p : ℕ, RigidPrime p → ES p) := by
  constructor
  · intro hall p hrp
    exact hall p hrp.1.two_le
  · intro hrigid n
    induction n using Nat.strongRecOn with
    | _ n ih => ?_
    intro hn
    by_cases h4 : 4 ∣ n
    · obtain ⟨k, rfl⟩ := h4; exact ES_of_four_dvd (by omega)
    by_cases h2 : n % 4 = 2
    · by_cases hbase : n = 2
      · subst hbase
        exact ⟨1, 2, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
      · have hm_ge : 2 ≤ n / 2 := by omega
        have hm_lt : n / 2 < n := Nat.div_lt_self (by omega) (by norm_num)
        have hm_pos : 0 < n / 2 := by omega
        have hn2 : n / 2 * 2 = n := by omega
        simpa [hn2] using ES_scale (ih (n / 2) hm_lt hm_ge) hm_pos
          (show 0 < 2 by norm_num)
    by_cases hprime : n.Prime
    · rcases ES_prime_or_rigid n hprime with hes | hrig
      · exact hes
      · exact hrigid n hrig
    have hn2 : 2 ≤ n := hn
    set d := n.minFac with hd_def
    have hd_prime : Nat.Prime d := Nat.minFac_prime (by omega)
    have hdn : d ∣ n := Nat.minFac_dvd n
    have hnd : d * (n / d) = n := Nat.mul_div_cancel' hdn
    have hm_pos : 0 < n / d := Nat.div_pos (Nat.le_of_dvd (by omega) hdn) hd_prime.pos
    have hm_ge : 2 ≤ n / d := by
      rcases (Nat.succ_le_of_lt hm_pos).eq_or_lt with h1 | h1
      · exfalso; apply hprime; rw [← hnd, ← h1]; simp [hd_prime]
      · omega
    have hm_lt : n / d < n :=
      Nat.div_lt_self (by omega) (Nat.lt_of_lt_of_le (by norm_num) hd_prime.two_le)
    rcases ES_prime_or_rigid d hd_prime with hes | hrig
    · exact hnd ▸ ES_scale hes hd_prime.pos hm_pos
    · exact hnd ▸ ES_scale (hrigid d hrig) hd_prime.pos hm_pos

/-- The constructive witness axiom discharges every rigid prime. -/
theorem rigid_prime_ES (p : ℕ) (hr : RigidPrime p) : ES p := by
  obtain ⟨hp, hsp, h840, hshift, hed1, huk⟩ := hr
  obtain ⟨r, u, v, hr3, hu_pos, hv_pos, hu, hv, hruv⟩ :=
    good_divisor_exists p hp h840 hsp hshift hed1 huk
  have h4pr : 4 ∣ (p + r) := by omega
  have h4x  : 4 * ((p + r) / 4) = p + r := Nat.mul_div_cancel' h4pr
  exact es_divisor_pair p r ((p + r) / 4) u v hp.pos (by omega) h4x
    hu_pos hv_pos hu hv hruv

/-- The conjecture, re-derived through the rigid-prime reduction. -/
theorem ErdosStraus_conjecture' : ∀ n : ℕ, 2 ≤ n → ES n :=
  ES_all_iff_rigid.mpr rigid_prime_ES

/-- A counterexample to ES would be a product of rigid primes:
    every prime factor of an exceptional n is rigid (axiom-free). This is the
    bridge to density estimates: the exceptional set is contained in the
    multiplicative semigroup generated by the rigid primes, and bounding THAT
    is pure analytic number theory (Vaughan 1970). -/
theorem exceptional_factors_rigid (n : ℕ) (hn : 1 < n) (h : ¬ ES n) :
    ∀ q : ℕ, q.Prime → q ∣ n → RigidPrime q := by
  intro q hq hqd
  by_contra hrig
  have hnq : 0 < n / q := Nat.div_pos (Nat.le_of_dvd (by omega) hqd) hq.pos
  have hnd : q * (n / q) = n := Nat.mul_div_cancel' hqd
  exact h (hnd ▸ ES_scale (ES_of_not_rigid q hq hrig) hq.pos hnq)

/-- **Density target (Path 1), stated formally.** Vaughan (1970) bounds the
    exceptional set below X by ≪ X·exp(−c·(log X)^{2/3}); in particular the
    rigid primes — which generate all counterexamples multiplicatively, by
    `exceptional_factors_rigid` — have density zero. Formalizing the analytic
    estimate itself needs Bombieri–Vinogradov-level infrastructure in Mathlib; this Prop is the exact statement to target. -/
def RigidPrimesDensityZero : Prop :=
  ∀ ε : ℚ, 0 < ε → ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X →
    (({p : ℕ | p < X ∧ RigidPrime p}.ncard : ℚ) / X) < ε

private theorem split_unit (d : ℕ) (hd : 1 < d) :
    d + 1 < d * (d + 1) ∧
      (1 : ℚ) / d = 1 / ((d + 1 : ℕ) : ℚ) + 1 / ((d * (d + 1) : ℕ) : ℚ) := by
  refine ⟨?_, ?_⟩
  · simpa using Nat.mul_lt_mul_of_pos_right hd (show 0 < d + 1 by omega)
  · have hdq : (0 : ℚ) < d := by exact_mod_cast (show 0 < d by omega)
    push_cast
    field_simp

private theorem ordered_of_two {n a b : ℕ} (ha : 0 < a) (hab : a < b)
    (h : (4 : ℚ) / n = 1 / a + 1 / b) :
    ∃ x y z : ℕ, 1 ≤ x ∧ x < y ∧ y < z ∧
      (4 / n : ℚ) = 1 / x + 1 / y + 1 / z := by
  obtain ⟨hlt, heq⟩ := split_unit b (by omega)
  refine ⟨a, b + 1, b * (b + 1), by omega, by omega, hlt, ?_⟩
  rw [h, heq, ← add_assoc]

private theorem ordered_of_repeat {n a b : ℕ} (hn : n % 2 = 1)
    (ha : 0 < a) (hb : 0 < b)
    (h : (4 : ℚ) / n = 1 / a + 1 / b + 1 / b) :
    ∃ x y z : ℕ, 1 ≤ x ∧ x < y ∧ y < z ∧
      (4 / n : ℚ) = 1 / x + 1 / y + 1 / z := by
  have hnq : (0 : ℚ) < n := by exact_mod_cast (show 0 < n by omega)
  have haq : (0 : ℚ) < a := by exact_mod_cast ha
  have hbq : (0 : ℚ) < b := by exact_mod_cast hb
  have hcleared : (4 : ℚ) * a * b = (n : ℚ) * (b + 2 * a) := by
    have h' : (4 : ℚ) / n = 1 / a + 2 / b := by rw [h]; ring
    field_simp at h'
    nlinarith only [h']
  have he : 4 * a * b = n * (b + 2 * a) := by exact_mod_cast hcleared
  have hp := congrArg (fun t : ℕ => t % 2) he
  simp [Nat.mul_mod, Nat.add_mod, hn] at hp
  obtain ⟨d, rfl⟩ : ∃ d : ℕ, b = 2 * d := ⟨b / 2, by omega⟩
  have hd : 0 < d := by omega
  have hdq : (0 : ℚ) < d := by exact_mod_cast hd
  have htwo : (4 : ℚ) / n = 1 / a + 1 / d := by
    calc
      (4 : ℚ) / n = 1 / a + (1 / ((2 * d : ℕ) : ℚ) + 1 / ((2 * d : ℕ) : ℚ)) := by
        simpa only [add_assoc] using h
      _ = 1 / a + 1 / d := by push_cast; field_simp; ring
  have hne : a ≠ d := by
    intro had
    subst a
    have heq : (n : ℚ) = 2 * d := by
      field_simp at htwo
      linarith
    have heqNat : n = 2 * d := by exact_mod_cast heq
    omega
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · exact ordered_of_two ha hlt htwo
  · exact ordered_of_two hd hlt (by simpa only [add_comm] using htwo)

/-- The ordered, distinct-denominator conclusion used by `erdos_242`. -/
theorem ES_ordered {n : ℕ} (hn : 2 < n) (hes : ES n) :
    ∃ x y z : ℕ, 1 ≤ x ∧ x < y ∧ y < z ∧
      (4 / n : ℚ) = 1 / x + 1 / y + 1 / z := by
  by_cases hodd : n % 2 = 1
  · obtain ⟨a, b, c, ha, hb, hc, h⟩ := hes
    by_cases hab : a = b
    · subst b
      exact ordered_of_repeat hodd hc ha (by linarith only [h])
    by_cases hac : a = c
    · subst c
      exact ordered_of_repeat hodd hb ha (by linarith only [h])
    by_cases hbc : b = c
    · subst c
      exact ordered_of_repeat hodd ha hb h
    rcases lt_or_gt_of_ne hab with ab | ab <;>
      rcases lt_or_gt_of_ne hac with ac | ac <;>
      rcases lt_or_gt_of_ne hbc with bc | bc
    · exact ⟨a, b, c, ha, ab, bc, h⟩
    · exact ⟨a, c, b, ha, ac, bc, by linarith only [h]⟩
    · omega
    · exact ⟨c, a, b, hc, ac, ab, by linarith only [h]⟩
    · exact ⟨b, a, c, hb, ab, ac, by linarith only [h]⟩
    · omega
    · exact ⟨b, c, a, hb, bc, ac, by linarith only [h]⟩
    · exact ⟨c, b, a, hc, bc, ab, by linarith only [h]⟩
  · obtain ⟨d, rfl⟩ : ∃ d : ℕ, n = 2 * d := ⟨n / 2, by omega⟩
    have hd : 1 < d := by omega
    have hdq : (0 : ℚ) < d := by exact_mod_cast (show 0 < d by omega)
    obtain ⟨hlt, hsplit⟩ := split_unit d hd
    refine ⟨d, d + 1, d * (d + 1), by omega, by omega, hlt, ?_⟩
    calc
      (4 : ℚ) / ((2 * d : ℕ) : ℚ) = 1 / d + 1 / d := by push_cast; field_simp; ring
      _ = 1 / d + 1 / ((d + 1 : ℕ) : ℚ) + 1 / ((d * (d + 1) : ℕ) : ℚ) := by
        conv_lhs => arg 2; rw [hsplit]
        rw [add_assoc]

theorem erdos_242_of_rigid (hrigid : ∀ p : ℕ, RigidPrime p → ES p)
    (n : ℕ) (hn : 2 < n) :
    ∃ x y z : ℕ, 1 ≤ x ∧ x < y ∧ y < z ∧
      (4 / n : ℚ) = 1 / x + 1 / y + 1 / z :=
  ES_ordered hn (ES_all_iff_rigid.mpr hrigid n (by omega))

/-- The exact `erdos_242` statement is equivalent to solving every rigid prime. -/
theorem erdos_242_iff_rigid :
    (∀ n : ℕ, 2 < n → ∃ x y z : ℕ, 1 ≤ x ∧ x < y ∧ y < z ∧
      (4 / n : ℚ) = 1 / x + 1 / y + 1 / z) ↔
      (∀ p : ℕ, RigidPrime p → ES p) := by
  refine ⟨?_, erdos_242_of_rigid⟩
  intro hall p hp
  have hge := hp.1.two_le
  have hgt : 2 < p := by rcases hp.2.2.1 with h | h | h | h | h | h <;> omega
  obtain ⟨x, y, z, hx, hxy, hyz, heq⟩ := hall p hgt
  exact ⟨x, y, z, hx, by omega, by omega, heq⟩

/-- Exact factor criterion with a linear bound on the offset `r`.
The factors are the positive residuals `r*y - p*x` and `r*z - p*x`. -/
def BoundedFactors (p : ℕ) : Prop :=
  ∃ r x d e : ℕ, 0 < r ∧ r ≤ 2 * p ∧ 4 * x = p + r ∧
    0 < d ∧ d ≤ e ∧ d * e = (p * x)^2 ∧ r ∣ (p * x + d) ∧ r ∣ (p * x + e)

private theorem factor_algebra {r N y z d e : ℕ} (hy : r * y = N + d)
    (hz : r * z = N + e) :
    (r : ℤ) * ((r : ℤ) * y * z - N * ((y : ℤ) + z)) =
      (d : ℤ) * e - (N : ℤ)^2 := by
  have hy' : (r : ℤ) * y = (N : ℤ) + d := by exact_mod_cast hy
  have hz' : (r : ℤ) * z = (N : ℤ) + e := by exact_mod_cast hz
  linear_combination ((r : ℤ) * z - N) * hy' + (d : ℤ) * hz'

private theorem ordered_factor_data {p x y z : ℕ} (hp : 2 < p)
    (hx : 1 ≤ x) (hxy : x < y) (hyz : y < z)
    (h : (4 / p : ℚ) = 1 / x + 1 / y + 1 / z) :
    ∃ r d e : ℕ, 0 < r ∧ r ≤ 2 * p ∧ 4 * x = p + r ∧ r * y * z = p * x * (y + z) ∧
      0 < d ∧ d ≤ e ∧ d * e = (p * x)^2 ∧ r ∣ (p * x + d) ∧ r ∣ (p * x + e) := by
  have hpq : (0 : ℚ) < p := by exact_mod_cast (show 0 < p by omega)
  have hxq : (0 : ℚ) < x := by exact_mod_cast (show 0 < x by omega)
  have hyq : (0 : ℚ) < y := by exact_mod_cast (show 0 < y by omega)
  have hzq : (0 : ℚ) < z := by exact_mod_cast (show 0 < z by omega)
  have hmin : (1 : ℚ) / x < 4 / p := by
    rw [h]
    linarith only [one_div_pos.mpr hyq, one_div_pos.mpr hzq]
  have hmax : (4 : ℚ) / p ≤ 3 / x := by
    have hy' : (1 : ℚ) / y ≤ 1 / x :=
      div_le_div_of_nonneg_left (by norm_num) hxq (by exact_mod_cast hxy.le)
    have hz' : (1 : ℚ) / z ≤ 1 / x :=
      div_le_div_of_nonneg_left (by norm_num) hxq (by exact_mod_cast (hxy.trans hyz).le)
    rw [h]
    calc
      (1 : ℚ) / x + 1 / y + 1 / z ≤ 1 / x + 1 / x + 1 / x := by linarith
      _ = 3 / x := by ring
  have hlo' : (p : ℚ) < 4 * x := by
    simpa using (div_lt_div_iff₀ hxq hpq).mp hmin
  have hhi' : (4 : ℚ) * x ≤ 3 * p := (div_le_div_iff₀ hpq hxq).mp hmax
  have hlo : p < 4 * x := by exact_mod_cast hlo'
  have hhi : 4 * x ≤ 3 * p := by exact_mod_cast hhi'
  let r := 4 * x - p
  have hr : 0 < r := by dsimp [r]; omega
  have hrhi : r ≤ 2 * p := by dsimp [r]; omega
  have hpxr : 4 * x = p + r := by dsimp [r]; omega
  have hpxrq : (4 : ℚ) * x = (p : ℚ) + r := by exact_mod_cast hpxr
  have hres : (r : ℚ) / ((p : ℚ) * x) = 1 / y + 1 / z := by
    calc
      (r : ℚ) / ((p : ℚ) * x) = 4 / p - 1 / x := by
        field_simp
        linarith only [hpxrq]
      _ = 1 / y + 1 / z := by rw [h]; ring
  have hNq : (0 : ℚ) < (p : ℚ) * x := mul_pos hpq hxq
  have hyN' : (p : ℚ) * x < (r : ℚ) * y := by
    have hlt : (1 : ℚ) / y < (r : ℚ) / ((p : ℚ) * x) := by
      rw [hres]
      linarith only [one_div_pos.mpr hzq]
    simpa using (div_lt_div_iff₀ hyq hNq).mp hlt
  have hyN : p * x < r * y := by exact_mod_cast hyN'
  have hyz' : r * y ≤ r * z := Nat.mul_le_mul_left r hyz.le
  let d := r * y - p * x
  let e := r * z - p * x
  have hy' : r * y = p * x + d := by dsimp [d]; omega
  have hz' : r * z = p * x + e := by dsimp [e]; omega
  have hcleared' : (r : ℚ) * y * z = (p : ℚ) * x * ((y : ℚ) + z) := by
    field_simp at hres
    nlinarith only [hres]
  have hcleared : r * y * z = p * x * (y + z) := by exact_mod_cast hcleared'
  have hclearedZ : (r : ℤ) * y * z = ((p * x : ℕ) : ℤ) * ((y : ℤ) + z) := by
    exact_mod_cast hcleared
  have hfac := factor_algebra hy' hz'
  rw [hclearedZ, sub_self, mul_zero] at hfac
  have hfacZ : (d : ℤ) * e = ((p * x : ℕ) : ℤ)^2 := sub_eq_zero.mp hfac.symm
  have hfacN : d * e = (p * x)^2 := by exact_mod_cast hfacZ
  exact ⟨r, d, e, hr, hrhi, hpxr, hcleared, by omega, by omega, hfacN,
    ⟨y, hy'.symm⟩, ⟨z, hz'.symm⟩⟩

theorem ES_iff_boundedFactors {p : ℕ} (hp : 2 < p) :
    ES p ↔ BoundedFactors p := by
  constructor
  · intro hes
    obtain ⟨x, y, z, hx, hxy, hyz, h⟩ := ES_ordered hp hes
    obtain ⟨r, d, e, hr, hrhi, hpxr, _, hd, hde, hfac, hy, hz⟩ :=
      ordered_factor_data hp hx hxy hyz h
    exact ⟨r, x, d, e, hr, hrhi, hpxr, hd, hde, hfac, hy, hz⟩
  · rintro ⟨r, x, d, e, hr, _, hpxr, hd, hde, hfac, ⟨y, hy⟩, ⟨z, hz⟩⟩
    have hx : 0 < x := by omega
    have hy0 : 0 < y := by
      by_contra h
      have : y = 0 := by omega
      simp [this] at hy
      omega
    have hz0 : 0 < z := by
      by_contra h
      have : z = 0 := by omega
      simp [this] at hz
      omega
    have hfacZ : (d : ℤ) * e = ((p * x : ℕ) : ℤ)^2 := by exact_mod_cast hfac
    have hcleared := factor_algebra hy.symm hz.symm
    rw [hfacZ, sub_self] at hcleared
    have hrZ : (r : ℤ) ≠ 0 := by exact_mod_cast hr.ne'
    have hfZ := sub_eq_zero.mp ((mul_eq_zero.mp hcleared).resolve_left hrZ)
    have hfN : r * y * z = p * x * (y + z) := by exact_mod_cast hfZ
    have hfQ : (r : ℚ) * y * z = (p : ℚ) * x * ((y : ℚ) + z) := by exact_mod_cast hfN
    have hpxrq : (4 : ℚ) * x = (p : ℚ) + r := by exact_mod_cast hpxr
    have hpq : (0 : ℚ) < p := by exact_mod_cast (show 0 < p by omega)
    have hxq : (0 : ℚ) < x := by exact_mod_cast hx
    have hyq : (0 : ℚ) < y := by exact_mod_cast hy0
    have hzq : (0 : ℚ) < z := by exact_mod_cast hz0
    refine ⟨x, y, z, hx, hy0, hz0, ?_⟩
    calc
      (4 : ℚ) / p = 1 / x + (r : ℚ) / ((p : ℚ) * x) := by
        field_simp
        linear_combination (p : ℚ) * hpxrq
      _ = 1 / x + (1 / y + 1 / z) := by
        congr 1
        field_simp
        nlinarith only [hfQ]
      _ = 1 / x + 1 / y + 1 / z := by rw [add_assoc]

/-- The conjecture reduced to the exact bounded factor condition on rigid primes. -/
theorem erdos_242_iff_rigid_boundedFactors :
    (∀ n : ℕ, 2 < n → ∃ x y z : ℕ, 1 ≤ x ∧ x < y ∧ y < z ∧
      (4 / n : ℚ) = 1 / x + 1 / y + 1 / z) ↔
      (∀ p : ℕ, RigidPrime p → BoundedFactors p) := by
  rw [erdos_242_iff_rigid]
  have hpgt (p : ℕ) (hp : RigidPrime p) : 2 < p := by
    have hge := hp.1.two_le
    rcases hp.2.2.1 with h | h | h | h | h | h <;> omega
  exact ⟨fun h p hp => (ES_iff_boundedFactors (hpgt p hp)).mp (h p hp),
    fun h p hp => (ES_iff_boundedFactors (hpgt p hp)).mpr (h p hp)⟩

private theorem offset_coprime {p r x : ℕ} (hp : p.Prime) (hp4 : p % 4 = 1)
    (_hr : 0 < r) (hbound : r ≤ 2 * p) (hx : 4 * x = p + r) :
    r.Coprime (p * x) := by
  have hpr : ¬ p ∣ r := by
    rintro ⟨k, hk⟩
    have hk0 : k ≠ 0 := by rintro rfl; simp at hk; omega
    have hk2 : k ≤ 2 :=
      Nat.le_of_mul_le_mul_left (show p * k ≤ p * 2 by omega) hp.pos
    interval_cases k <;> omega
  have hrx : r.Coprime x := by
    apply Nat.coprime_of_dvd
    intro k hk hkr hkx
    have hkp : k ∣ p := (Nat.dvd_add_iff_left hkr).mpr (hx ▸ Dvd.dvd.mul_left hkx 4)
    exact hpr (((Nat.prime_dvd_prime_iff_eq hk hp).mp hkp) ▸ hkr)
  exact (hp.coprime_iff_not_dvd.mpr hpr).symm.mul_right hrx

/-- For a prime `p ≡ 1 (mod 4)`, only the smaller factor and its one congruence
need to be searched. The complementary factor automatically obeys the same congruence. -/
theorem ES_iff_singleFactor {p : ℕ} (hp : p.Prime) (hp4 : p % 4 = 1) :
    ES p ↔ ∃ r x d : ℕ, 0 < r ∧ r ≤ 2 * p ∧ 4 * x = p + r ∧
      0 < d ∧ d ≤ p * x ∧ d ∣ (p * x)^2 ∧ r ∣ (p * x + d) := by
  have hp2 := hp.two_le
  rw [ES_iff_boundedFactors (by omega)]
  constructor
  · rintro ⟨r, x, d, e, hr, hbound, hx, hd, hde, hfac, hrd, _⟩
    have hdle : d ≤ p * x := by
      by_contra h
      have hlt : p * x < d := by omega
      have hle := Nat.mul_le_mul_left (p * x) (hlt.le.trans hde)
      have hlt' := Nat.mul_lt_mul_of_pos_right hlt (show 0 < e by omega)
      have hbad : (p * x) ^ 2 < d * e :=
        lt_of_le_of_lt (by simpa [pow_two] using hle) hlt'
      exact (ne_of_lt hbad) hfac.symm
    exact ⟨r, x, d, hr, hbound, hx, hd, hdle, ⟨e, hfac.symm⟩, hrd⟩
  · rintro ⟨r, x, d, hr, hbound, hx, hd, hdle, ⟨e, hfac⟩, hrd⟩
    have hde : d ≤ e := by
      by_contra h
      have hlt : e < d := lt_of_not_ge h
      have h₁ := Nat.mul_lt_mul_of_pos_left hlt hd
      have h₂ : d * d ≤ (p * x)^2 := by simpa [pow_two] using Nat.mul_le_mul hdle hdle
      rw [← hfac] at h₁
      exact (not_lt_of_ge h₂) h₁
    have hcop := offset_coprime hp hp4 hr hbound hx
    have hprod := Dvd.dvd.mul_right hrd e
    rw [Nat.add_mul, ← hfac, pow_two, ← Nat.mul_add] at hprod
    rw [Nat.add_comm e (p * x)] at hprod
    exact ⟨r, x, d, e, hr, hbound, hx, hd, hde, hfac.symm, hrd,
      hcop.dvd_of_dvd_mul_left hprod⟩

/-- A factor of `x0^2` yields an entire progression at a fixed offset.
Scaling `x0` by `1 + r*t` preserves both factor congruences. -/
theorem ES_factor_progression {p0 r x0 d e0 : ℕ} (hp0 : 2 < p0) (hr : 0 < r)
    (hrbound : r ≤ 2 * p0) (hx0 : 4 * x0 = p0 + r) (hd : 0 < d) (he0 : 0 < e0)
    (hfac : d * e0 = x0 ^ 2) (hdvd : r ∣ p0 * x0 + d)
    (hevd : r ∣ p0 * x0 + p0 ^ 2 * e0) (t : ℕ) :
    ES (p0 + 4 * x0 * r * t) := by
  let p := p0 + 4 * x0 * r * t
  let k := 1 + r * t
  let x := x0 * k
  let e := p ^ 2 * k ^ 2 * e0
  have hpge : p0 ≤ p := Nat.le_add_right _ _
  have hp : 2 < p := hp0.trans_le hpge
  have hx : 4 * x = p + r := by
    dsimp [x, p, k]
    linear_combination hx0
  have hpmod : p ≡ p0 [MOD r] := by
    have hz : (4 * x0 * r * t) ≡ 0 [MOD r] :=
      (show r ∣ 4 * x0 * r * t from ⟨4 * x0 * t, by ring⟩).modEq_zero_nat
    simpa [p] using hz.add_left p0
  have hkmod : k ≡ 1 [MOD r] := by
    simpa [k] using (Nat.dvd_mul_right r t).modEq_zero_nat.add_left 1
  have hxmod : x ≡ x0 [MOD r] := by
    simpa [x] using hkmod.mul_left x0
  have hemod : e ≡ p0 ^ 2 * e0 [MOD r] := by
    simpa [e] using ((hpmod.pow 2).mul (hkmod.pow 2)).mul_right e0
  have hNmod := hpmod.mul hxmod
  have hdvd' := ((hNmod.add_right d).dvd_iff (dvd_refl r)).mpr hdvd
  have hevd' := ((hNmod.add hemod).dvd_iff (dvd_refl r)).mpr hevd
  have hfac' : d * e = (p * x) ^ 2 := by
    calc
      d * e = (p ^ 2 * k ^ 2) * (d * e0) := by dsimp [e]; ring
      _ = (p * x) ^ 2 := by rw [hfac]; dsimp [x]; ring
  have he : 0 < e := by
    have hpos : 0 < p := by omega
    have hkpos : 0 < k := by dsimp [k]; omega
    dsimp [e]
    positivity
  have hb : r ≤ 2 * p := by omega
  apply (ES_iff_boundedFactors hp).mpr
  rcases le_total d e with hde | hed
  · exact ⟨r, x, d, e, hr, hb, hx, hd, hde, hfac', hdvd', hevd'⟩
  · exact ⟨r, x, e, d, hr, hb, hx, he, hed, by rwa [mul_comm e d], hevd', hdvd'⟩

/-- A fixed offset of 11 works on this progression inside the `1 mod 840` class. -/
theorem ES_factor_residue_one_progression (t : ℕ) :
    (20161 + 15532440 * t) % 840 = 1 ∧ ES (20161 + 15532440 * t) := by
  refine ⟨by omega, ?_⟩
  have h := ES_factor_progression (p0 := 20161) (r := 11) (x0 := 5043)
    (d := 620289) (e0 := 41) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (70 * t)
  convert h using 2
  ring

/-- At the base point the ED1 single-divisor test fails at the same offset, even
though the squared-factor test succeeds. This does not exclude other offsets. -/
theorem not_ED1_20161_offset11 :
    ¬ ∃ d : ℕ, d ∣ 20161 * ((20161 + 11) / 4) ∧ 11 ∣ d + 1 := by
  rintro ⟨d, hdiv, h11⟩
  have hp : Nat.Prime 20161 := by norm_num
  have h3 : Nat.Prime 3 := by norm_num
  have h41 : Nat.Prime 41 := by norm_num
  change d ∣ 20161 ^ 1 * (3 ^ 1 * 41 ^ 2) at hdiv
  obtain ⟨a, b, ha, hb, rfl⟩ := exists_dvd_and_dvd_of_dvd_mul hdiv
  obtain ⟨c, f, hc, hf, rfl⟩ := exists_dvd_and_dvd_of_dvd_mul hb
  obtain ⟨i, hi, rfl⟩ := (Nat.dvd_prime_pow hp).mp ha
  obtain ⟨j, hj, rfl⟩ := (Nat.dvd_prime_pow h3).mp hc
  obtain ⟨k, hk, rfl⟩ := (Nat.dvd_prime_pow h41).mp hf
  interval_cases i <;> interval_cases j <;> interval_cases k <;> norm_num at h11

/-- A shift witness gives an ED1 witness whose divisor divides `x` itself. -/
theorem ed1_of_shift {p a q : ℕ} (hp4 : p % 4 = 1) (ha : 0 < a)
    (hq : q ∣ p + 4 * a) (hres : q % (4 * a) = 4 * a - 1) :
    ∃ r d : ℕ, r % 4 = 3 ∧ d ∣ (p + r) / 4 ∧ r ∣ d + 1 := by
  obtain ⟨r, hr⟩ := hq
  let t := q / (4 * a) + 1
  have ht : q + 1 = 4 * a * t := by
    have hdiv := Nat.mod_add_div q (4 * a)
    rw [hres] at hdiv
    have hmul : 4 * a * t = 4 * a * (q / (4 * a)) + 4 * a := by dsimp [t]; ring
    omega
  have ht' : q + 1 = 4 * (a * t) := by simpa [mul_assoc] using ht
  have hq4 : q % 4 = 3 := by omega
  have hm := congrArg (fun n : ℕ => n % 4) hr
  have hp44 : (p + 4 * a) % 4 = 1 := by omega
  change (p + 4 * a) % 4 = (q * r) % 4 at hm
  rw [hp44, Nat.mul_mod q r 4, hq4] at hm
  have hr3 : r % 4 = 3 := by omega
  have htp : 0 < t := Nat.zero_lt_succ (q / (4 * a))
  have hrt : 0 < r * t := Nat.mul_pos (by omega) htp
  let d := r * t - 1
  have hd : d + 1 = r * t := by dsimp [d]; omega
  have hfour : 4 * (a * d) = p + r := by
    have he : 4 * (a * d) + 4 * a = p + 4 * a + r := by
      calc
        4 * (a * d) + 4 * a = 4 * a * (d + 1) := by ring
        _ = (q + 1) * r := by rw [hd, ht]; ring
        _ = p + 4 * a + r := by rw [hr]; ring
    omega
  exact ⟨r, d, hr3, ⟨a, by rw [← hfour]; simp [Nat.mul_comm a d]⟩, ⟨t, hd⟩⟩

private theorem mod_eq_sub_one_of_succ_mod_eq_zero {q n : ℕ} (hn : 0 < n)
    (h : (q + 1) % n = 0) : q % n = n - 1 := by
  obtain ⟨k, hk⟩ := Nat.dvd_of_mod_eq_zero h
  have hk0 : 0 < k := by
    rcases Nat.eq_zero_or_pos k with hk' | hk'
    · subst hk'
      rw [mul_zero] at hk
      omega
    · exact hk'
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk0.ne'
  have hq : q = (n - 1) + n * j := by
    simp only [Nat.succ_eq_add_one, Nat.mul_add, Nat.mul_one] at hk
    omega
  rw [hq, Nat.add_mul_mod_self_left]
  exact Nat.mod_eq_of_lt (by omega)

/-- **Exact ED1 split.** For a prime `p ≡ 1 (mod 4)`, an ED1 witness at an
arbitrary offset `r ≡ 3 (mod 4)` (not necessarily `r < p`) is equivalent to one
of two bounded divisor conditions:

* the *linear* branch `d ∣ x`: with `x = d*l` and `d+1 = r*t` one gets
  `p + 4*l = r*(4*l*t - 1)`, and `d ≥ 2`, `r ≤ d+1` give `8*l ≤ p+3`;
* the *quadratic* branch `d = p*a` with `a ∣ x`: with `x = a*l` and
  `p*a+1 = r*t` one gets `p^2 + 4*l = r*(4*l*t - p)`, and `r ≤ p*a+1`
  gives `2*l ≤ p`.

The converse in the linear branch is `ed1_of_shift`; in the quadratic branch
`q*r = p^2 + 4*l` and `q+p = 4*l*t` imply
`4*l*(r*t-1) = p*(p+r)`, and `2*l ≤ p` makes `p ∤ 4*l`, so
`a = (r*t-1)/p` and `x = l*a` recover the ED1 witness. -/
theorem ed1_split_iff {p : ℕ} (hp : p.Prime) (hp4 : p % 4 = 1) :
    (∃ r d : ℕ, r % 4 = 3 ∧ d ∣ p * ((p + r) / 4) ∧ r ∣ d + 1) ↔
      ((∃ l q : ℕ, 0 < l ∧ 8 * l ≤ p + 3 ∧ q ∣ p + 4 * l ∧
          (q + 1) % (4 * l) = 0) ∨
       (∃ l q : ℕ, 0 < l ∧ 2 * l ≤ p ∧ q ∣ p * p + 4 * l ∧
          (q + p) % (4 * l) = 0)) := by
  constructor
  · rintro ⟨r, d, hr3, hd, hrd⟩
    have hp3 : 3 ≤ p := by have := hp.two_le; omega
    have hr0 : 0 < r := by omega
    set x : ℕ := (p + r) / 4 with hxdef
    have h4pr : 4 ∣ p + r := by omega
    have hx4 : 4 * x = p + r := by
      rw [hxdef]
      exact Nat.mul_div_cancel' h4pr
    have hx0 : 0 < x := by omega
    have hd0 : 0 < d := by
      rcases Nat.eq_zero_or_pos d with h | h
      · subst h
        rw [zero_dvd_iff] at hd
        exact absurd hd (Nat.mul_pos hp.pos hx0).ne'
      · exact h
    have hsplit : d ∣ x ∨ ∃ a : ℕ, a ∣ x ∧ d = p * a := by
      by_cases hpd : p ∣ d
      · obtain ⟨a, rfl⟩ := hpd
        obtain ⟨l, hl⟩ := hd
        have hxal : x = a * l := by
          have hmul : p * x = p * (a * l) := by rw [hl]; ring
          exact Nat.eq_of_mul_eq_mul_left hp.pos hmul
        exact Or.inr ⟨a, ⟨l, hxal⟩, rfl⟩
      · left
        exact (hp.coprime_iff_not_dvd.mpr hpd).symm.dvd_of_dvd_mul_left hd
    rcases hsplit with hdx | ⟨a, hax, rfl⟩
    · -- linear branch: d ∣ x
      obtain ⟨l, hl⟩ := hdx
      have hl0 : 0 < l := by
        rcases Nat.eq_zero_or_pos l with h | h
        · subst h
          rw [mul_zero] at hl
          omega
        · exact h
      obtain ⟨t, ht⟩ := hrd
      have ht0 : 0 < t := by
        rcases Nat.eq_zero_or_pos t with h | h
        · subst h
          rw [mul_zero] at ht
          omega
        · exact h
      let q := 4 * l * t - 1
      have hq1 : q + 1 = 4 * l * t := by
        dsimp [q]
        have : 0 < 4 * l * t := by positivity
        omega
      have hqeq : p + 4 * l = r * q := by
        have h4 : 4 * (d * l) = p + r := by rw [← hl]; exact hx4
        have h1 : p + 4 * l + r = 4 * l * (d + 1) := by
          calc
            p + 4 * l + r = (p + r) + 4 * l := by ring
            _ = 4 * (d * l) + 4 * l := by rw [h4]
            _ = 4 * l * (d + 1) := by ring
        have h2 : 4 * l * (d + 1) = r * (q + 1) := by
          rw [hq1, ht]
          ring
        have h3 : r * (q + 1) = r * q + r := by ring
        omega
      have hbound : 8 * l ≤ p + 3 := by
        have h4 : 4 * (d * l) = p + r := by rw [← hl]; exact hx4
        have hdge : r ≤ d + 1 := by
          rw [ht]
          exact Nat.le_mul_of_pos_right r ht0
        have hr3' : 3 ≤ r := by omega
        nlinarith [h4, ht, ht0, hdge, hr3', hl0]
      refine Or.inl ⟨l, q, hl0, hbound, ?_, ?_⟩
      · exact ⟨r, hqeq.trans (Nat.mul_comm q r).symm⟩
      · apply Nat.mod_eq_zero_of_dvd
        exact ⟨t, hq1⟩
    · -- quadratic branch: d = p*a with a ∣ x
      obtain ⟨l, hl⟩ := hax
      have ha0 : 0 < a := Nat.pos_of_dvd_of_pos ⟨l, hl⟩ hx0
      have hl0 : 0 < l := by
        rcases Nat.eq_zero_or_pos l with h | h
        · subst h
          rw [mul_zero] at hl
          omega
        · exact h
      obtain ⟨t, ht⟩ := hrd
      have ht0 : 0 < t := by
        rcases Nat.eq_zero_or_pos t with h | h
        · subst h
          rw [mul_zero] at ht
          omega
        · exact h
      have h4la : 4 * l * a = p + r := by
        calc
          4 * l * a = 4 * (a * l) := by ring
          _ = 4 * x := by rw [← hl]
          _ = p + r := hx4
      have h4al : 4 * (a * l) = p + r := by rw [← h4la]; ring
      have hkey : 4 * l * t * a = p * t + p * a + 1 := by
        calc
          4 * l * t * a = (4 * l * a) * t := by ring
          _ = (p + r) * t := by rw [h4la]
          _ = p * t + r * t := by ring
          _ = p * t + (p * a + 1) := by rw [ht]
          _ = p * t + p * a + 1 := by ring
      have hp_le : p ≤ 4 * l * t := by
        have hlt : p * a ≤ 4 * l * t * a := by
          rw [hkey]
          omega
        exact Nat.le_of_mul_le_mul_right hlt ha0
      let q := 4 * l * t - p
      have hqp : q + p = 4 * l * t := by
        dsimp [q]
        exact Nat.sub_add_cancel hp_le
      have hN : p * p + 4 * l = r * q := by
        have h1 : p * p + 4 * l + r * p = r * (q + p) := by
          calc
            p * p + 4 * l + r * p = p * (p + r) + 4 * l := by ring
            _ = p * (4 * (a * l)) + 4 * l := by rw [h4al]
            _ = 4 * l * (p * a) + 4 * l := by ring
            _ = 4 * l * (p * a + 1) := by ring
            _ = 4 * l * (r * t) := by rw [ht]
            _ = r * (4 * l * t) := by ring
            _ = r * (q + p) := by rw [hqp]
        have h2 : r * (q + p) = r * q + r * p := by ring
        exact Nat.add_right_cancel (h1.trans h2)
      have hbound : 4 * l ≤ 2 * p + 1 := by
        have hrle : r ≤ p * a + 1 := by
          rw [ht]
          exact Nat.le_mul_of_pos_right r ht0
        have h1 : p + r ≤ p + (p * a + 1) := Nat.add_le_add_left hrle p
        have h2 : 4 * l * a ≤ (2 * p + 1) * a := by
          calc
            4 * l * a = p + r := h4la
            _ ≤ p + (p * a + 1) := h1
            _ ≤ (2 * p + 1) * a := by nlinarith [ha0]
        exact Nat.le_of_mul_le_mul_right h2 ha0
      have h2l : 2 * l ≤ p := by omega
      refine Or.inr ⟨l, q, hl0, h2l, ?_, ?_⟩
      · exact ⟨r, hN.trans (Nat.mul_comm q r).symm⟩
      · apply Nat.mod_eq_zero_of_dvd
        exact ⟨t, hqp⟩
  · rintro (⟨l, q, hl, _h8, hq, hres⟩ | ⟨l, q, hl, h2l, hq, hres⟩)
    · have hres' : q % (4 * l) = 4 * l - 1 :=
        mod_eq_sub_one_of_succ_mod_eq_zero (by omega) hres
      obtain ⟨r, d, hr3, hd, hrd⟩ := ed1_of_shift hp4 hl hq hres'
      exact ⟨r, d, hr3, Dvd.dvd.mul_left hd p, hrd⟩
    · obtain ⟨r, hr⟩ := hq
      have hr0 : 0 < r := by
        rcases Nat.eq_zero_or_pos r with h | h
        · subst h
          rw [mul_zero] at hr
          omega
        · exact h
      have hdvd4 : 4 * l ∣ q + p := Nat.dvd_of_mod_eq_zero hres
      obtain ⟨t, ht⟩ := hdvd4
      have ht0 : 0 < t := by
        rcases Nat.eq_zero_or_pos t with h | h
        · subst h
          rw [mul_zero] at ht
          omega
        · exact h
      have hp4' : p % 4 = 1 := hp4
      have hq4 : q % 4 = 3 := by
        have h4d : (4 : ℕ) ∣ q + p := by
          obtain ⟨k, hk⟩ := Nat.dvd_of_mod_eq_zero hres
          exact ⟨l * k, by rw [hk]; ring⟩
        have h0 : (q + p) % 4 = 0 := Nat.mod_eq_zero_of_dvd h4d
        have ham := Nat.add_mod q p 4
        rw [h0, hp4'] at ham
        omega
      have hpp4 : (p * p) % 4 = 1 := by
        rw [Nat.mul_mod, hp4']
      have hN4 : (p * p + 4 * l) % 4 = 1 := by
        rw [Nat.add_mod, hpp4]
        omega
      have hr4 : r % 4 = 3 := by
        have hm := congrArg (fun n => n % 4) hr
        change (p * p + 4 * l) % 4 = (q * r) % 4 at hm
        rw [Nat.mul_mod q r 4, hq4, hN4] at hm
        have hlt := Nat.mod_lt r (by norm_num : 0 < 4)
        omega
      have hpl : ¬ p ∣ l := by
        intro h
        have hle := Nat.le_of_dvd hl h
        omega
      have hp4d : ¬ p ∣ 4 := by
        intro h
        have hle := Nat.le_of_dvd (by norm_num) h
        have hp5 : 5 ≤ p := by omega
        omega
      have hpnd : ¬ p ∣ 4 * l := by
        intro h
        rcases hp.dvd_mul.mp h with h4 | h4
        · exact hp4d h4
        · exact hpl h4
      have hkey : 4 * l * (r * t - 1) = p * (p + r) := by
        have hrt1 : 1 ≤ r * t := Nat.mul_pos hr0 ht0
        have h1 : 4 * l * (r * t) = p * (p + r) + 4 * l := by
          calc
            4 * l * (r * t) = (q + p) * r := by rw [ht]; ring
            _ = q * r + p * r := by ring
            _ = (p * p + 4 * l) + p * r := by rw [← hr]
            _ = p * (p + r) + 4 * l := by ring
        have hle : 4 * l ≤ 4 * l * (r * t) := by
          simpa using Nat.mul_le_mul_left (4 * l) hrt1
        have h2 : 4 * l * (r * t) = 4 * l * (r * t - 1) + 4 * l := by
          have hsub := Nat.mul_sub_left_distrib (4 * l) (r * t) 1
          rw [Nat.mul_one] at hsub
          omega
        have h3 : 4 * l * (r * t - 1) + 4 * l = p * (p + r) + 4 * l := by
          rw [← h2, h1]
        exact Nat.add_right_cancel h3
      have hpdv : p ∣ r * t - 1 := by
        have hpd : p ∣ 4 * l * (r * t - 1) := by
          rw [hkey]
          exact Dvd.dvd.mul_right (dvd_refl p) (p + r)
        rcases hp.dvd_mul.mp hpd with h | h
        · exact absurd h hpnd
        · exact h
      obtain ⟨a, ha⟩ := hpdv
      have haeq : p * a = r * t - 1 := ha.symm
      have hxeq : 4 * (l * a) = p + r := by
        have h4 : 4 * l * (p * a) = p * (p + r) := by
          rw [haeq]
          exact hkey
        have h4' : p * (4 * (l * a)) = p * (p + r) := by
          rw [← h4]
          ring
        exact Nat.eq_of_mul_eq_mul_left hp.pos h4'
      have hxdiv : l * a = (p + r) / 4 := by
        have hx4' : 4 * ((p + r) / 4) = p + r := Nat.mul_div_cancel' (by omega)
        have hmul : 4 * (l * a) = 4 * ((p + r) / 4) := by rw [hxeq, hx4']
        exact Nat.mul_left_cancel (by norm_num : 0 < 4) hmul
      refine ⟨r, p * a, hr4, ?_, ?_⟩
      · refine ⟨l, ?_⟩
        rw [← hxdiv]
        ring
      · refine ⟨t, ?_⟩
        have hrt1 : 1 ≤ r * t := Nat.mul_pos hr0 ht0
        omega

/-- Rigid primes defeat both branches of the exact ED1 split. -/
theorem rigidPrime_not_ed1_split {p : ℕ} (hp : RigidPrime p) :
    ¬ ((∃ l q : ℕ, 0 < l ∧ 8 * l ≤ p + 3 ∧ q ∣ p + 4 * l ∧
          (q + 1) % (4 * l) = 0) ∨
       (∃ l q : ℕ, 0 < l ∧ 2 * l ≤ p ∧ q ∣ p * p + 4 * l ∧
          (q + p) % (4 * l) = 0)) := by
  intro h
  have hp4 : p % 4 = 1 := by
    rcases hp.2.2.1 with h | h | h | h | h | h <;> omega
  obtain ⟨r, d, hr3, hd, hrd⟩ := (ed1_split_iff hp.1 hp4).mpr h
  exact hp.2.2.2.2.1 r d hr3 hd hrd

/-- The ED1 offset has a quadratic upper bound. For offsets larger than `p+1`,
the complementary factor `l` is small and the offset divides `p^2 + 4*l`. -/
theorem ed1_offset_bounds {p r d : ℕ} (hp : 3 ≤ p) (hp4 : p % 4 = 1)
    (hr4 : r % 4 = 3) (hd : d ∣ p * ((p + r) / 4)) (hrd : r ∣ d + 1) :
    0 < d ∧ d ≤ p * ((p + r) / 4) ∧ 3 * r ≤ p * p + 2 * p ∧
      (p + 1 < r → ∃ l : ℕ, 0 < l ∧ 4 * l ≤ 2 * p ∧
        p * ((p + r) / 4) = d * l ∧ r ∣ p * p + 4 * l) := by
  let x := (p + r) / 4
  have hx : 4 * x = p + r := by dsimp [x]; omega
  have hxp : 0 < x := by omega
  have hprod : 0 < p * x := Nat.mul_pos (by omega) hxp
  obtain ⟨l, hl⟩ := hd
  obtain ⟨m, hm⟩ := hrd
  change p * x = d * l at hl
  have hdpos : 0 < d := Nat.pos_of_ne_zero (fun h => hprod.ne' (hl.trans (by simp [h])))
  have hlpos : 0 < l := Nat.pos_of_ne_zero (fun h => hprod.ne' (hl.trans (by simp [h])))
  have hmpos : 0 < m :=
    Nat.pos_of_ne_zero (fun h => Nat.succ_ne_zero d (hm.trans (by simp [h])))
  have hle : d ≤ p * x := Nat.le_of_dvd hprod ⟨l, hl⟩
  have hsmall (hbig : p + 1 < r) : 4 * l ≤ 2 * p := by
    have hmul := Nat.mul_le_mul_left r (show 1 ≤ m by omega)
    have hrdle : r ≤ d + 1 := by simpa [← hm] using hmul
    have ht : p + r ≤ 2 * d := by omega
    have hcancel : d * (4 * l) ≤ d * (2 * p) := by
      calc
        d * (4 * l) = 4 * (p * x) := by rw [hl]; ring
        _ = p * (p + r) := by rw [← hx]; ring
        _ ≤ p * (2 * d) := Nat.mul_le_mul_left p ht
        _ = d * (2 * p) := by ring
    exact Nat.le_of_mul_le_mul_left hcancel hdpos
  have hid : r * (4 * (l * m)) = r * p + (p * p + 4 * l) := by
    calc
      r * (4 * (l * m)) = 4 * l * (r * m) := by ring
      _ = 4 * (p * x) + 4 * l := by rw [← hm, hl]; ring
      _ = r * p + (p * p + 4 * l) := by
        calc
          4 * (p * x) + 4 * l = p * (4 * x) + 4 * l := by ring
          _ = _ := by rw [hx]; ring
  have hlt : p < 4 * (l * m) := by
    apply Nat.lt_of_mul_lt_mul_left (a := r)
    rw [hid]
    omega
  have hgap : p + 3 ≤ 4 * (l * m) := by omega
  have hmul := Nat.mul_le_mul_left r hgap
  have hupper : 3 * r ≤ p * p + 4 * l := by
    rw [hid, Nat.mul_add] at hmul
    have hh : r * 3 = 3 * r := Nat.mul_comm _ _
    omega
  have hdv : r ∣ p * p + 4 * l := by
    exact (Nat.dvd_add_iff_right (Nat.dvd_mul_right r p)).mpr
      (hid ▸ Nat.dvd_mul_right r (4 * (l * m)))
  refine ⟨hdpos, hle, ?_, fun hbig => ⟨l, hlpos, hsmall hbig, hl, hdv⟩⟩
  by_cases hbig : p + 1 < r
  · have := hsmall hbig
    omega
  · have hpp := Nat.mul_le_mul_right p hp
    have hnorm : 3 * p = p * 3 := Nat.mul_comm _ _
    omega

private theorem exact_pair_denominator {p k e : ℕ} (hk : 0 < k) (he : 0 < e)
    (hd : e ∣ p + k) (hm : ((p + k) / e) % 4 = 3)
    (hcond : (e * (((p + k) / e) + 1)) % (4 * k) = 0) :
    ∃ x : ℕ, 0 < x ∧ 4 * x = p + k + e ∧ k ∣ x ∧ e ∣ x := by
  let m := (p + k) / e
  have hem : e * m = p + k := Nat.mul_div_cancel' hd
  obtain ⟨j, hj⟩ : 4 ∣ m + 1 := by change m % 4 = 3 at hm; omega
  obtain ⟨w, hw⟩ : 4 * k ∣ e * (m + 1) := Nat.dvd_of_mod_eq_zero hcond
  have hx : 4 * (e * j) = p + k + e := by
    calc
      4 * (e * j) = e * (m + 1) := by rw [hj]; ring
      _ = p + k + e := by rw [Nat.mul_succ, hem]
  have hx' : 4 * (k * w) = p + k + e := by
    calc
      4 * (k * w) = e * (m + 1) := by rw [hw]; ring
      _ = p + k + e := by rw [Nat.mul_succ, hem]
  have hxp : 0 < e * j := by omega
  have hkd : k ∣ e * j := ⟨w, by omega⟩
  exact ⟨e * j, hxp, hx, hkd, Nat.dvd_mul_right e j⟩

/-- The exact-pair branch need never search beyond `k+e = p`. -/
theorem exact_pair_bound {p k e : ℕ} (hk : 0 < k) (he : 0 < e)
    (hd : e ∣ p + k) (hm : ((p + k) / e) % 4 = 3)
    (hcond : (e * (((p + k) / e) + 1)) % (4 * k) = 0) : k + e ≤ p := by
  obtain ⟨x, hxp, hx, hkd, hed⟩ := exact_pair_denominator hk he hd hm hcond
  have hkl := Nat.le_of_dvd hxp hkd
  have hel := Nat.le_of_dvd hxp hed
  omega

/-- The exact-pair branch is an equation in three positive integers. For fixed
`a` it can be checked by factoring `4*a*p+1`, not by searching two indices. -/
theorem exact_pair_iff_factorized {p k e : ℕ} (hp : p.Prime) (hp4 : p % 4 = 1)
    (hk : 0 < k) (he : 0 < e) :
    (e ∣ p + k ∧ e % 4 = (3 + 4 - k % 4) % 4 ∧ ((p + k) / e) % 4 = 3 ∧
      (e * (((p + k) / e) + 1)) % (4 * k) = 0) ↔
      ∃ a : ℕ, 0 < a ∧ (4 * a * k - 1) * (4 * a * e - 1) = 4 * a * p + 1 := by
  constructor
  · rintro ⟨hd, _, hm, hcond⟩
    obtain ⟨x, hxp, hx, hkd, hed⟩ := exact_pair_denominator hk he hd hm hcond
    have hbound := exact_pair_bound hk he hd hm hcond
    have hcop : k.Coprime e := by
      apply Nat.coprime_of_dvd
      intro q hq hqk hqe
      have hqp := (Nat.dvd_add_iff_left hqk).mpr (hqe.trans hd)
      have heq := (Nat.prime_dvd_prime_iff_eq hq hp).mp hqp
      have hle := Nat.le_of_dvd hk hqk
      omega
    obtain ⟨a, ha⟩ : k * e ∣ x := hcop.lcm_eq_mul ▸ Nat.lcm_dvd hkd hed
    have hapos : 0 < a := Nat.pos_of_ne_zero (fun h => hxp.ne' (ha.trans (by simp [h])))
    have hak : 1 ≤ 4 * a * k := Nat.mul_pos (Nat.mul_pos (by decide) hapos) hk
    have hae : 1 ≤ 4 * a * e := Nat.mul_pos (Nat.mul_pos (by decide) hapos) he
    have hpx : 4 * a * k * e = p + k + e := by rw [ha] at hx; linear_combination hx
    refine ⟨a, hapos, ?_⟩
    zify [hak, hae] at hpx ⊢
    linear_combination (4 * (a : ℤ)) * hpx
  · rintro ⟨a, ha, hfac⟩
    have hak : 1 ≤ 4 * a * k := Nat.mul_pos (Nat.mul_pos (by decide) ha) hk
    have hae : 1 ≤ 4 * a * e := Nat.mul_pos (Nat.mul_pos (by decide) ha) he
    have hpx : 4 * a * k * e = p + k + e := by
      have hpx' : (4 * a : ℤ) * (4 * a * k * e - (p + k + e)) = 0 := by
        zify [hak, hae] at hfac
        linear_combination hfac
      have haZ : (0 : ℤ) < a := by exact_mod_cast ha
      have h4a : (4 * a : ℤ) ≠ 0 := by positivity
      have hEq := sub_eq_zero.mp ((mul_eq_zero.mp hpx').resolve_left h4a)
      exact_mod_cast hEq
    let m := 4 * a * k - 1
    have hm1 : m + 1 = 4 * (a * k) := by
      dsimp [m]
      rw [Nat.mul_assoc] at hak ⊢
      omega
    have hem : e * m = p + k := by
      have h : e * (m + 1) = p + k + e := by rw [hm1]; linear_combination hpx
      rw [Nat.mul_succ] at h
      omega
    have hed : e ∣ p + k := ⟨m, hem.symm⟩
    have hq : (p + k) / e = m :=
      Nat.eq_of_mul_eq_mul_left he ((Nat.mul_div_cancel' hed).trans hem.symm)
    refine ⟨hed, ?_, by rw [hq]; omega, ?_⟩
    · have h : 4 * (a * k * e) = p + k + e := by linear_combination hpx
      omega
    · rw [hq, hm1]
      apply Nat.mod_eq_zero_of_dvd
      exact ⟨a * e, by ring⟩

/-- Equivalent finite tests for rigidity; the unbounded shift clause is
redundant because it is a special case of ED1. -/
theorem rigidPrime_iff_bounded (p : ℕ) :
    RigidPrime p ↔
      p.Prime ∧ p ≠ 2521 ∧
      (p % 840 = 1 ∨ p % 840 = 121 ∨ p % 840 = 169 ∨
        p % 840 = 289 ∨ p % 840 = 361 ∨ p % 840 = 529) ∧
      (¬ ∃ r d : ℕ, r % 4 = 3 ∧ 3 * r ≤ p * p + 2 * p ∧
        0 < d ∧ d ≤ p * ((p + r) / 4) ∧ d ∣ p * ((p + r) / 4) ∧ r ∣ d + 1) ∧
      (¬ ∃ k e : ℕ, 0 < k ∧ 0 < e ∧ k + e ≤ p ∧ e ∣ p + k ∧
        e % 4 = (3 + 4 - k % 4) % 4 ∧ ((p + k) / e) % 4 = 3 ∧
        (e * (((p + k) / e) + 1)) % (4 * k) = 0) := by
  constructor
  · rintro ⟨hp, hsp, h840, _, hed, hke⟩
    refine ⟨hp, hsp, h840, ?_, ?_⟩
    · rintro ⟨r, d, hr, _, _, _, hd, hrd⟩
      exact hed r d hr hd hrd
    · rintro ⟨k, e, hk, he, _, hd, he4, hm, hc⟩
      exact hke k e hk he hd he4 hm hc
  · rintro ⟨hp, hsp, h840, hed, hke⟩
    have hp2 := hp.two_le
    have hp4 : p % 4 = 1 := by rcases h840 with h | h | h | h | h | h <;> omega
    have hp3 : 3 ≤ p := by omega
    have he1 (r d : ℕ) (hr : r % 4 = 3) (hd : d ∣ p * ((p + r) / 4)) :
        ¬ r ∣ d + 1 := by
      intro hrd
      obtain ⟨hd0, hdl, hrl, _⟩ := ed1_offset_bounds hp3 hp4 hr hd hrd
      exact hed ⟨r, d, hr, hrl, hd0, hdl, hd, hrd⟩
    refine ⟨hp, hsp, h840, ?_, he1, ?_⟩
    · intro a q ha hq hres
      obtain ⟨r, d, hr, hd, hrd⟩ := ed1_of_shift hp4 ha hq hres
      exact he1 r d hr (Dvd.dvd.mul_left hd p) hrd
    · intro k e hk he hd he4 hm hc
      exact hke ⟨k, e, hk, he, exact_pair_bound hk he hd hm hc, hd, he4, hm, hc⟩

private theorem ed1_of_shift_short {p a q : ℕ} (hp : 3 ≤ p) (hp4 : p % 4 = 1)
    (ha : 0 < a) (h8 : 8 * a ≤ p + 3)
    (hq : q ∣ p + 4 * a) (hres : q % (4 * a) = 4 * a - 1) :
    ∃ r d : ℕ, r % 4 = 3 ∧ r < p ∧ d ∣ p * ((p + r) / 4) ∧ r ∣ d + 1 := by
  obtain ⟨r, hr⟩ := hq
  let t := q / (4 * a) + 1
  have ht : q + 1 = 4 * a * t := by
    have hdiv := Nat.mod_add_div q (4 * a)
    rw [hres] at hdiv
    have hmul : 4 * a * t = 4 * a * (q / (4 * a)) + 4 * a := by dsimp [t]; ring
    omega
  have ht' : q + 1 = 4 * (a * t) := by simpa [mul_assoc] using ht
  have hq4 : q % 4 = 3 := by omega
  have hm := congrArg (fun n : ℕ => n % 4) hr
  have hp44 : (p + 4 * a) % 4 = 1 := by omega
  change (p + 4 * a) % 4 = (q * r) % 4 at hm
  rw [hp44, Nat.mul_mod q r 4, hq4] at hm
  have hr3 : r % 4 = 3 := by omega
  have htp : 0 < t := Nat.zero_lt_succ (q / (4 * a))
  have hrt : 0 < r * t := Nat.mul_pos (by omega) htp
  let d := r * t - 1
  have hd : d + 1 = r * t := by dsimp [d]; omega
  have hfour : 4 * (a * d) = p + r := by
    have he : 4 * (a * d) + 4 * a = p + 4 * a + r := by
      calc
        4 * (a * d) + 4 * a = 4 * a * (d + 1) := by ring
        _ = (q + 1) * r := by rw [hd, ht]; ring
        _ = p + 4 * a + r := by rw [hr]; ring
    omega
  have hrp : r < p := by
    have hqge : 4 * a - 1 ≤ q := by
      have hdiv := Nat.mod_add_div q (4 * a)
      rw [hres] at hdiv
      omega
    have hq3 : 3 ≤ q := by omega
    have hp5 : 5 ≤ p := by omega
    have hlt : p + 4 * a < p * q := by nlinarith [h8, hp5, hq3]
    have hlt' : r * q < p * q := by rw [Nat.mul_comm r q, ← hr]; exact hlt
    exact Nat.lt_of_mul_lt_mul_right hlt'
  have hdvd : d ∣ (p + r) / 4 := ⟨a, by rw [← hfour]; simp [Nat.mul_comm a d]⟩
  exact ⟨r, d, hr3, hrp, Dvd.dvd.mul_left hdvd p, ⟨t, hd⟩⟩

-- ============ quadratic branch helpers ============

private theorem ed1_of_quadratic_divisor {p l s u : ℕ} (_hp : p.Prime) (hl : 0 < l)
    (hs4 : 4 * l ∣ p + s) (hu4 : 4 * l ∣ p + u)
    (hsu : s * u = p * p + 4 * l) :
    ∃ d : ℕ, d ∣ p * ((p + s) / 4) ∧ s ∣ d + 1 := by
  let S := (p + s) / (4 * l)
  let T := (p + u) / (4 * l)
  have hS : 4 * l * S = p + s := Nat.mul_div_cancel' hs4
  have hT : 4 * l * T = p + u := Nat.mul_div_cancel' hu4
  let d := p * S
  have hx : (p + s) / 4 = l * S := by
    have h4dvd : 4 ∣ p + s := (show 4 ∣ 4 * l from ⟨l, by ring⟩).trans hs4
    have h4 : 4 * ((p + s) / 4) = p + s := Nat.mul_div_cancel' h4dvd
    have h4' : 4 * (l * S) = p + s := by rw [← hS]; ring
    exact Nat.mul_left_cancel (by norm_num : 0 < 4) (h4.trans h4'.symm)
  have hkey : p * (p + s) + 4 * l = s * (p + u) := by
    calc
      p * (p + s) + 4 * l = (s * u) + p * s := by rw [hsu]; ring
      _ = s * (p + u) := by ring
  have hd1 : d + 1 = s * T := by
    apply Nat.mul_left_cancel (by positivity : 0 < 4 * l)
    calc
      4 * l * (d + 1) = 4 * l * (p * S) + 4 * l := by dsimp [d]; ring
      _ = p * (4 * l * S) + 4 * l := by ring
      _ = p * (p + s) + 4 * l := by rw [hS]
      _ = s * (p + u) := hkey
      _ = s * (4 * l * T) := by rw [hT]
      _ = 4 * l * (s * T) := by ring
  refine ⟨d, ⟨l, ?_⟩, ⟨T, hd1⟩⟩
  rw [hx]
  dsimp [d]
  ring

private theorem small_factor_lt {p s u l : ℕ} (hp4 : p % 4 = 1)
    (hs3 : s % 4 = 3) (hsu : s * u = p * p + 4 * l)
    (h4l : 4 * l ≤ 2 * p) (hle : s ≤ u) : s < p := by
  have hNle : s * u ≤ p * (p + 2) := by
    rw [hsu]
    nlinarith
  have hsle : s ≤ p := by
    by_contra h
    have h1 : p + 1 ≤ s := by omega
    have h2 : p + 1 ≤ u := by omega
    have hprod : (p + 1) * (p + 1) ≤ s * u := Nat.mul_le_mul h1 h2
    nlinarith
  rcases lt_or_eq_of_le hsle with h | h
  · exact h
  · exfalso
    rw [h] at hs3
    omega

private theorem four_mul_ge_one {a e : ℕ} (ha : 0 < a) (he : 0 < e) :
    1 ≤ 4 * a * e := by nlinarith

private theorem four_mul_gt_one {a e : ℕ} (ha : 0 < a) (he : 0 < e) :
    1 < 4 * a * e := by nlinarith

private theorem square_bound_of_quad {p k : ℕ} (hk : 0 < k)
    (h : 4 * k * k ≤ p + 2 * k) : (4 * k - 1) ^ 2 ≤ 4 * p + 1 := by
  have hk1 : 1 ≤ 4 * k := by omega
  zify [hk1]
  nlinarith

private theorem ed1_of_quadratic_short {p l q : ℕ} (hp : p.Prime) (hp4 : p % 4 = 1)
    (hl : 0 < l) (h2l : 2 * l ≤ p)
    (hq : q ∣ p * p + 4 * l) (hres : (q + p) % (4 * l) = 0) :
    ∃ s d : ℕ, s % 4 = 3 ∧ s < p ∧ d ∣ p * ((p + s) / 4) ∧ s ∣ d + 1 := by
  obtain ⟨r, hr⟩ := hq
  have hNpos : 0 < p * p + 4 * l := by positivity
  have hqpos : 0 < q := by
    rcases Nat.eq_zero_or_pos q with h | h
    · subst h
      rw [zero_mul] at hr
      omega
    · exact h
  have hrpos : 0 < r := by
    rcases Nat.eq_zero_or_pos r with h | h
    · subst h
      rw [mul_zero] at hr
      omega
    · exact h
  have hq4 : q % 4 = 3 := by
    have h4 : 4 ∣ q + p :=
      (show 4 ∣ 4 * l from ⟨l, by ring⟩).trans (Nat.dvd_of_mod_eq_zero hres)
    have h0 : (q + p) % 4 = 0 := Nat.mod_eq_zero_of_dvd h4
    have ham := Nat.add_mod q p 4
    rw [h0, hp4] at ham
    omega
  have hN4 : (p * p + 4 * l) % 4 = 1 := by
    rw [Nat.add_mod, Nat.mul_mod, hp4]
    omega
  have hr4 : r % 4 = 3 := by
    have hm := congrArg (fun n : ℕ => n % 4) hr
    change (p * p + 4 * l) % 4 = (q * r) % 4 at hm
    rw [Nat.mul_mod q r 4, hq4, hN4] at hm
    have hlt := Nat.mod_lt r (by norm_num : 0 < 4)
    omega
  have hpnd : ¬ p ∣ 4 * l := by
    intro h
    rcases hp.dvd_mul.mp h with h4 | hl'
    · have := Nat.le_of_dvd (by norm_num) h4
      omega
    · have := Nat.le_of_dvd hl hl'
      omega
  have hcop : Nat.Coprime (4 * l) p := (hp.coprime_iff_not_dvd.mpr hpnd).symm
  have hsum : p * (p + r) + 4 * l = r * (q + p) := by
    calc
      p * (p + r) + 4 * l = (p * p + 4 * l) + p * r := by ring
      _ = q * r + p * r := by rw [hr]
      _ = r * (q + p) := by ring
  have hdivsum : 4 * l ∣ p * (p + r) + 4 * l := by
    rw [hsum]
    exact Dvd.dvd.mul_left (Nat.dvd_of_mod_eq_zero hres) r
  have hdiv : 4 * l ∣ p * (p + r) :=
    (Nat.dvd_add_iff_left (dvd_refl (4 * l))).mpr hdivsum
  have hpr : 4 * l ∣ p + r := hcop.dvd_of_dvd_mul_left hdiv
  have hpq : 4 * l ∣ p + q := by
    rw [Nat.add_comm]
    exact Nat.dvd_of_mod_eq_zero hres
  have h4l : 4 * l ≤ 2 * p := by omega
  rcases le_total r q with hle | hle
  · have hslt : r < p := small_factor_lt hp4 hr4 (by rw [hr]; ring) h4l hle
    obtain ⟨d, hd, hrd⟩ :=
      ed1_of_quadratic_divisor hp hl hpr hpq (by rw [hr]; ring)
    exact ⟨r, d, hr4, hslt, hd, hrd⟩
  · have hslt : q < p := small_factor_lt hp4 hq4 (by rw [hr]) h4l hle
    obtain ⟨d, hd, hrd⟩ :=
      ed1_of_quadratic_divisor hp hl hpq hpr (by rw [hr])
    exact ⟨q, d, hq4, hslt, hd, hrd⟩

-- ============ theorem 1 ============

theorem ed1_iff_short_offset {p : ℕ} (hp : p.Prime) (hp4 : p % 4 = 1) :
    (∃ r d : ℕ, r % 4 = 3 ∧ d ∣ p * ((p + r) / 4) ∧ r ∣ d + 1) ↔
      (∃ r d : ℕ, r % 4 = 3 ∧ r < p ∧ d ∣ p * ((p + r) / 4) ∧ r ∣ d + 1) := by
  constructor
  · rintro ⟨r, d, hr3, hd, hrd⟩
    rcases (ed1_split_iff hp hp4).mp ⟨r, d, hr3, hd, hrd⟩ with
      ⟨l, q, hl, h8, hq, hres⟩ | ⟨l, q, hl, h2l, hq, hres⟩
    · have hres' : q % (4 * l) = 4 * l - 1 :=
        mod_eq_sub_one_of_succ_mod_eq_zero (by omega) hres
      exact ed1_of_shift_short (by omega) hp4 hl h8 hq hres'
    · exact ed1_of_quadratic_short hp hp4 hl h2l hq hres
  · rintro ⟨r, d, hr3, _, hd, hrd⟩
    exact ⟨r, d, hr3, hd, hrd⟩

-- ============ theorem 2 ============

set_option maxHeartbeats 0 in
theorem exact_pair_iff_bounded {p : ℕ} (hp : p.Prime) (hp4 : p % 4 = 1) :
    (∃ k e : ℕ, 0 < k ∧ 0 < e ∧ e ∣ p + k ∧
      e % 4 = (3 + 4 - k % 4) % 4 ∧ ((p + k) / e) % 4 = 3 ∧
      (e * (((p + k) / e) + 1)) % (4 * k) = 0) ↔
    (∃ k q : ℕ, 0 < k ∧ 0 < q ∧ (4 * k - 1) ^ 2 ≤ 4 * p + 1 ∧
      q ∣ p + k ∧ 4 * k ∣ q + 1) := by
  constructor
  · rintro ⟨k, e, hk, he, hd, he4, hm, hc⟩
    obtain ⟨a, ha, hfac⟩ :=
      (exact_pair_iff_factorized hp hp4 hk he).mp ⟨hd, he4, hm, hc⟩
    have hak : 1 ≤ 4 * a * k := four_mul_ge_one ha hk
    have hae : 1 ≤ 4 * a * e := four_mul_ge_one ha he
    have hpx : 4 * a * k * e = p + k + e := by
      have hpx' : (4 * (a : ℤ)) * (4 * a * k * e - (p + k + e)) = 0 := by
        zify [hak, hae] at hfac
        linear_combination hfac
      have haZ : (0 : ℤ) < a := by exact_mod_cast ha
      have h4a : (4 * (a : ℤ)) ≠ 0 := by positivity
      have hEq := sub_eq_zero.mp ((mul_eq_zero.mp hpx').resolve_left h4a)
      exact_mod_cast hEq
    have hq : e * (4 * a * k - 1) = p + k := by
      have hsub := Nat.mul_sub_left_distrib e (4 * a * k) 1
      rw [hsub, Nat.mul_one]
      have h1 : e * (4 * a * k) = p + k + e := by rw [← hpx]; ring
      rw [h1]
      omega
    let q := 4 * a * k - 1
    have hqpos : 0 < q := by
      dsimp [q]
      have h4 : 4 ≤ 4 * a * k := by nlinarith
      omega
    have hq1 : q + 1 = 4 * k * a := by
      dsimp [q]
      rw [Nat.sub_add_cancel hak]
      ring
    have hqdiv : q ∣ p + k := ⟨e, by rw [Nat.mul_comm]; exact hq.symm⟩
    have h4kdiv : 4 * k ∣ q + 1 := ⟨a, by rw [hq1]⟩
    rcases le_total k e with hke | hek
    · have hbound : (4 * k - 1) ^ 2 ≤ 4 * p + 1 := by
        have h1 : (4 * k - 1) * k ≤ (4 * a * k - 1) * e := by
          apply Nat.mul_le_mul
          · have hkak : k ≤ a * k := Nat.le_mul_of_pos_left k ha
            have h4 : 4 * k ≤ 4 * a * k := by
              calc
                4 * k ≤ 4 * (a * k) := Nat.mul_le_mul_left 4 hkak
                _ = 4 * a * k := by ring
            omega
          · exact hke
        have hp2 : p + 2 * k = (4 * a * k - 1) * e + k := by
          rw [Nat.mul_comm (4 * a * k - 1) e, hq]
          ring
        have hquad : 4 * k * k ≤ p + 2 * k := by
          rw [hp2]
          nlinarith
        exact square_bound_of_quad hk hquad
      exact ⟨k, q, hk, hqpos, hbound, hqdiv, h4kdiv⟩
    · have hepos : 0 < e := he
      have hek' : e ≤ k := hek
      have hqe : k * (4 * a * e - 1) = p + e := by
        have h1 : k * (4 * a * e) = p + k + e := by
          rw [← hpx]
          ring
        have hsub := Nat.mul_sub_left_distrib k (4 * a * e) 1
        rw [hsub, Nat.mul_one, h1]
        omega
      have hbound : (4 * e - 1) ^ 2 ≤ 4 * p + 1 := by
        have h1 : (4 * e - 1) * e ≤ (4 * a * e - 1) * k := by
          apply Nat.mul_le_mul
          · have heae : e ≤ a * e := Nat.le_mul_of_pos_left e ha
            have h4 : 4 * e ≤ 4 * a * e := by
              calc
                4 * e ≤ 4 * (a * e) := Nat.mul_le_mul_left 4 heae
                _ = 4 * a * e := by ring
            omega
          · exact hek'
        have hp2 : p + 2 * e = k * (4 * a * e - 1) + e := by
          rw [hqe]
          ring
        have hquad : 4 * e * e ≤ p + 2 * e := by
          rw [hp2]
          nlinarith
        exact square_bound_of_quad he hquad
      have hqdiv' : 4 * a * e - 1 ∣ p + e :=
        ⟨k, by rw [Nat.mul_comm]; exact hqe.symm⟩
      have h4ediv : 4 * e ∣ (4 * a * e - 1) + 1 := by
        have h4ae1 : 1 ≤ 4 * a * e := four_mul_ge_one ha he
        refine ⟨a, ?_⟩
        rw [Nat.sub_add_cancel h4ae1]
        ring
      have hqpos' : 0 < 4 * a * e - 1 := by
        exact Nat.sub_pos_of_lt (four_mul_gt_one ha he)
      exact ⟨e, 4 * a * e - 1, hepos, hqpos', hbound, hqdiv', h4ediv⟩
  · rintro ⟨k, q, hk, hqpos, hbound, hqdiv, h4kdiv⟩
    obtain ⟨e, heq⟩ := hqdiv
    obtain ⟨a, ha⟩ := h4kdiv
    have hepos : 0 < e := by
      rcases Nat.eq_zero_or_pos e with h | h
      · subst h
        rw [mul_zero] at heq
        omega
      · exact h
    have hapos : 0 < a := by
      rcases Nat.eq_zero_or_pos a with h | h
      · subst h
        rw [mul_zero] at ha
        omega
      · exact h
    have h4ak : 4 * a * k = q + 1 := by rw [ha]; ring
    have h4ae : 1 ≤ 4 * a * e := four_mul_ge_one hapos hepos
    have h4ak1 : 1 ≤ 4 * a * k := by rw [h4ak]; omega
    have hqeq : q = 4 * a * k - 1 := by omega
    have hmain : 4 * a * k * e = p + k + e := by
      calc
        4 * a * k * e = (q + 1) * e := by rw [h4ak]
        _ = q * e + e := by ring
        _ = p + k + e := by rw [heq]
    have hfac : (4 * a * k - 1) * (4 * a * e - 1) = 4 * a * p + 1 := by
      zify [h4ak1, h4ae]
      have hmainZ : (4 * (a : ℤ)) * k * e = (p : ℤ) + k + e := by
        exact_mod_cast hmain
      linear_combination (4 * (a : ℤ)) * hmainZ
    have huk :=
      (exact_pair_iff_factorized hp hp4 hk hepos).mpr ⟨a, hapos, hfac⟩
    exact ⟨k, e, hk, hepos, huk.1, huk.2.1, huk.2.2.1, huk.2.2.2⟩

set_option maxHeartbeats 0 in
theorem rigidPrime_iff_bounded_short (p : ℕ) :
    RigidPrime p ↔
      p.Prime ∧ p ≠ 2521 ∧
      (p % 840 = 1 ∨ p % 840 = 121 ∨ p % 840 = 169 ∨
        p % 840 = 289 ∨ p % 840 = 361 ∨ p % 840 = 529) ∧
      (¬ ∃ r d : ℕ, r % 4 = 3 ∧ r < p ∧
        d ∣ p * ((p + r) / 4) ∧ r ∣ d + 1) ∧
      (¬ ∃ k q : ℕ, 0 < k ∧ 0 < q ∧ (4 * k - 1) ^ 2 ≤ 4 * p + 1 ∧
        q ∣ p + k ∧ 4 * k ∣ q + 1) := by
  rw [rigidPrime_iff_bounded]
  constructor
  · rintro ⟨hp, hsp, h840, hB, hC⟩
    have hp4 : p % 4 = 1 := by rcases h840 with h | h | h | h | h | h <;> omega
    have hp3 : 3 ≤ p := by have := hp.two_le; omega
    refine ⟨hp, hsp, h840, ?_, ?_⟩
    · rintro ⟨r, d, hr3, hrp, hd, hrd⟩
      obtain ⟨hd0, hdl, hrl, _⟩ := ed1_offset_bounds hp3 hp4 hr3 hd hrd
      exact hB ⟨r, d, hr3, hrl, hd0, hdl, hd, hrd⟩
    · rintro ⟨k, q, hk, hqpos, hbound, hqdiv, h4k⟩
      obtain ⟨k', e, hk', hepos, hd, he4, hm, hc⟩ :=
        (exact_pair_iff_bounded hp hp4).mpr ⟨k, q, hk, hqpos, hbound, hqdiv, h4k⟩
      exact hC ⟨k', e, hk', hepos, exact_pair_bound hk' hepos hd hm hc, hd, he4, hm, hc⟩
  · rintro ⟨hp, hsp, h840, hB, hC⟩
    have hp4 : p % 4 = 1 := by rcases h840 with h | h | h | h | h | h <;> omega
    refine ⟨hp, hsp, h840, ?_, ?_⟩
    · rintro ⟨r, d, hr3, _, _, _, hd, hrd⟩
      obtain ⟨r', d', hr3', hrp', hd', hrd'⟩ :=
        (ed1_iff_short_offset hp hp4).mp ⟨r, d, hr3, hd, hrd⟩
      exact hB ⟨r', d', hr3', hrp', hd', hrd'⟩
    · rintro ⟨k, e, hk, he, _, hd, he4, hm, hc⟩
      obtain ⟨k', q, hk', hqpos, hbound, hqdiv, h4k⟩ :=
        (exact_pair_iff_bounded hp hp4).mp ⟨k, e, hk, he, hd, he4, hm, hc⟩
      exact hC ⟨k', q, hk', hqpos, hbound, hqdiv, h4k⟩

private theorem square_divisor_normal_form {N d : ℕ}
    (hN : 0 < N) (hd : 0 < d) (hsq : d ∣ N ^ 2) :
    ∃ u v a : ℕ, 0 < u ∧ 0 < v ∧ 0 < a ∧ u.Coprime v ∧
      N = a * u * v ∧ d = a * u ^ 2 := by
  let g := d.gcd N
  let u := d / g
  let v := N / g
  have hg : 0 < g := Nat.gcd_pos_of_pos_right _ hN
  have hgd : g ∣ d := Nat.gcd_dvd_left _ _
  have hgN : g ∣ N := Nat.gcd_dvd_right _ _
  have hgu : g * u = d := Nat.mul_div_cancel' hgd
  have hgv : g * v = N := Nat.mul_div_cancel' hgN
  have hu : 0 < u := Nat.div_pos (Nat.le_of_dvd hd hgd) hg
  have hv : 0 < v := Nat.div_pos (Nat.le_of_dvd hN hgN) hg
  have huv : u.Coprime v := Nat.coprime_div_gcd_div_gcd hg
  have hdiv : g * u ∣ g * (g * v ^ 2) := by
    rw [hgu, ← show (g * v) ^ 2 = g * (g * v ^ 2) by ring, hgv]
    exact hsq
  have hug : u ∣ g :=
    (huv.pow_right 2).dvd_of_dvd_mul_right (Nat.dvd_of_mul_dvd_mul_left hg hdiv)
  obtain ⟨a, ha⟩ := hug
  have hapos : 0 < a := Nat.pos_of_ne_zero (fun h => by rw [h, mul_zero] at ha; omega)
  refine ⟨u, v, a, hu, hv, hapos, huv, ?_, ?_⟩
  · rw [← hgv, ha]; ring
  · rw [← hgu, ha]; ring

private theorem primitive_pair_of_square_divisor {r N d : ℕ}
    (hN : 0 < N) (hd : 0 < d) (hsq : d ∣ N ^ 2)
    (hcop : r.Coprime N) (hmod : r ∣ N + d) :
    ∃ u v : ℕ, 0 < u ∧ 0 < v ∧ u.Coprime v ∧ u * v ∣ N ∧ r ∣ u + v := by
  obtain ⟨u, v, a, hu, hv, _, huv, hN', hd'⟩ := square_divisor_normal_form hN hd hsq
  have hdiv : a * u ∣ N := ⟨v, hN'⟩
  have he : N + d = (a * u) * (u + v) := by rw [hN', hd']; ring
  rw [he] at hmod
  exact ⟨u, v, hu, hv, huv, ⟨a, by rw [hN']; ring⟩,
    (hcop.of_dvd_right hdiv).dvd_of_dvd_mul_left hmod⟩

/-- For a prime in the hard classes the original factor-pair bridge is also
necessary, even if the factors are required coprime with product dividing `p*x`. -/
theorem ES_iff_primitive_pair {p : ℕ} (hp : p.Prime) (hp4 : p % 4 = 1) :
    ES p ↔ ∃ r x u v : ℕ, 0 < r ∧ r ≤ 2 * p ∧ 4 * x = p + r ∧
      0 < u ∧ 0 < v ∧ u.Coprime v ∧ u * v ∣ p * x ∧ r ∣ u + v := by
  constructor
  · intro hs
    obtain ⟨r, x, d, hr, hb, hx, hd, _, hsq, hmod⟩ := (ES_iff_singleFactor hp hp4).mp hs
    have hN : 0 < p * x := Nat.mul_pos hp.pos (by omega)
    obtain ⟨u, v, hu, hv, hcop, hprod, hsum⟩ :=
      primitive_pair_of_square_divisor hN hd hsq (offset_coprime hp hp4 hr hb hx) hmod
    exact ⟨r, x, u, v, hr, hb, hx, hu, hv, hcop, hprod, hsum⟩
  · rintro ⟨r, x, u, v, hr, _, hx, hu, hv, _, hprod, hsum⟩
    exact es_divisor_pair p r x u v hp.pos hr hx hu hv
      ((Nat.dvd_mul_right u v).trans hprod) ((Nat.dvd_mul_left v u).trans hprod) hsum

/-- The content of `good_divisor_exists`, as a proposition rather than an axiom. -/
def RigidDivisorExistence : Prop :=
  ∀ p : ℕ, RigidPrime p → ∃ r u v : ℕ, r % 4 = 3 ∧ 0 < u ∧ 0 < v ∧
    u ∣ p * ((p + r) / 4) ∧ v ∣ p * ((p + r) / 4) ∧ r ∣ u + v

/-- The witness assertion used by the legacy proofs is equivalent to the
exact ordered-denominator conjecture, not just sufficient for it. -/
theorem erdos_242_iff_rigidDivisorExistence :
    (∀ n : ℕ, 2 < n → ∃ x y z : ℕ, 1 ≤ x ∧ x < y ∧ y < z ∧
      (4 / n : ℚ) = 1 / x + 1 / y + 1 / z) ↔ RigidDivisorExistence := by
  rw [erdos_242_iff_rigid]
  constructor
  · intro h p hp
    have hp4 : p % 4 = 1 := by rcases hp.2.2.1 with hm | hm | hm | hm | hm | hm <;> omega
    obtain ⟨r, x, u, v, hr, _, hx, hu, hv, _, hprod, hsum⟩ :=
      (ES_iff_primitive_pair hp.1 hp4).mp (h p hp)
    have hr4 : r % 4 = 3 := by omega
    have hz : (p + r) / 4 = x := by omega
    refine ⟨r, u, v, hr4, hu, hv, ?_, ?_, hsum⟩
    · rw [hz]; exact (Nat.dvd_mul_right u v).trans hprod
    · rw [hz]; exact (Nat.dvd_mul_left v u).trans hprod
  · intro h p hp
    have hp4 : p % 4 = 1 := by rcases hp.2.2.1 with hm | hm | hm | hm | hm | hm <;> omega
    obtain ⟨r, u, v, hr4, hu, hv, hud, hvd, hsum⟩ := h p hp
    exact es_divisor_pair p r ((p + r) / 4) u v hp.1.pos (by omega) (by omega)
      hu hv hud hvd hsum

private theorem primitive_pair_remove_prime {p r x u v : ℕ} (hp : p.Prime)
    (hu : 0 < u) (hv : 0 < v) (hcop : u.Coprime v) (hprod : u * v ∣ p * x)
    (hsum : r ∣ u + v) :
    ∃ a b : ℕ, 0 < a ∧ 0 < b ∧ a.Coprime b ∧ a * b ∣ x ∧
      (r ∣ a + b ∨ r ∣ p * a + b) := by
  obtain ⟨s, t, hsp, htx, hst⟩ := exists_dvd_and_dvd_of_dvd_mul hprod
  rcases hp.eq_one_or_self_of_dvd s hsp with hs | hs
  · have hst' : u * v = t := by simpa [hs] using hst
    exact ⟨u, v, hu, hv, hcop, hst'.symm ▸ htx, Or.inl hsum⟩
  · have hst' : u * v = p * t := by simpa [hs] using hst
    have hpuv : p ∣ u * v := hst'.symm ▸ Nat.dvd_mul_right p t
    rcases hp.dvd_mul.mp hpuv with hpu | hpv
    · obtain ⟨w, hw⟩ := hpu
      have hwv : w * v = t := Nat.eq_of_mul_eq_mul_left hp.pos (by
        rw [hw] at hst'; simpa only [mul_assoc] using hst')
      have hw0 : 0 < w := Nat.pos_of_ne_zero (fun h => hu.ne' (hw.trans (by simp [h])))
      exact ⟨w, v, hw0, hv, (hcop.symm.of_dvd_right ⟨p, by rw [hw]; ring⟩).symm,
        hwv.symm ▸ htx, Or.inr (hw ▸ hsum)⟩
    · obtain ⟨w, hw⟩ := hpv
      have hwu : w * u = t := Nat.eq_of_mul_eq_mul_left hp.pos (by
        rw [hw] at hst'; linear_combination hst')
      have hw0 : 0 < w := Nat.pos_of_ne_zero (fun h => hv.ne' (hw.trans (by simp [h])))
      have hsum' : r ∣ p * w + u := by rw [← hw, Nat.add_comm]; exact hsum
      exact ⟨w, u, hw0, hu, (hcop.of_dvd_right ⟨p, by rw [hw]; ring⟩).symm,
        hwu.symm ▸ htx, Or.inr hsum'⟩

/-- Factoring out the prime reduces the search to coprime divisor pairs of
`x`, with either an ordinary or a `p`-weighted sum. -/
theorem ES_iff_primitive_pair_on_x {p : ℕ} (hp : p.Prime) (hp4 : p % 4 = 1) :
    ES p ↔ ∃ r x u v : ℕ, 0 < r ∧ r ≤ 2 * p ∧ 4 * x = p + r ∧
      0 < u ∧ 0 < v ∧ u.Coprime v ∧ u * v ∣ x ∧ (r ∣ u + v ∨ r ∣ p * u + v) := by
  constructor
  · intro hs
    obtain ⟨r, x, u, v, hr, hb, hx, hu, hv, hcop, hprod, hsum⟩ :=
      (ES_iff_primitive_pair hp hp4).mp hs
    obtain ⟨a, b, ha, hb', hc, hd, h⟩ := primitive_pair_remove_prime hp hu hv hcop hprod hsum
    exact ⟨r, x, a, b, hr, hb, hx, ha, hb', hc, hd, h⟩
  · rintro ⟨r, x, u, v, hr, hb, hx, hu, hv, hcop, hprod, hsum | hsum⟩
    all_goals
      have huX := (Nat.dvd_mul_right u v).trans hprod
      have hvX := (Nat.dvd_mul_left v u).trans hprod
    · exact es_divisor_pair p r x u v hp.pos hr hx hu hv
        (Dvd.dvd.mul_left huX p) (Dvd.dvd.mul_left hvX p) hsum
    · exact es_divisor_pair p r x (p * u) v hp.pos hr hx (Nat.mul_pos hp.pos hu) hv
        (Nat.mul_dvd_mul (dvd_refl p) huX) (Dvd.dvd.mul_left hvX p) hsum

private def scanPositive (f : ℕ → Bool) : ℕ → Bool
  | 0 => false
  | n + 1 => f (n + 1) || scanPositive f n

private theorem scanPositive_of_hit {f : ℕ → Bool} {n b : ℕ}
    (hn : 0 < n) (hb : n ≤ b) (hh : f n = true) : scanPositive f b = true := by
  induction b with
  | zero => omega
  | succ b ih =>
    rw [scanPositive, Bool.or_eq_true]
    by_cases he : n = b + 1
    · exact Or.inl (he ▸ hh)
    · exact Or.inr (ih (by omega))

private def ed1Residue2521 (r d : ℕ) : Bool :=
  (d + 1) % r == 0 || (2521 * d + 1) % r == 0

private def ed1Small2521 (k : ℕ) : Bool :=
  let r := 4 * k - 1
  let x := 630 + k
  scanPositive (fun a => (x % a == 0) &&
    (ed1Residue2521 r a || ed1Residue2521 r (x / a))) 36

private def ed1Large2521 : Bool :=
  scanPositive (fun k =>
    let q := 4 * k - 1
    let c := (2521 * 2521 * k) % q
    -- Because 4*k = q+1, only l = q*m-c can have q | 2521^2+4*l.
    scanPositive (fun m =>
      let l := q * m - c
      let s := 2521 * 2521 + 4 * l
      if s % q != 0 then false else
        let r := s / q
        let N := 2521 * ((2521 + r) / 4)
        (r > 2522) && (N % l == 0) && ((N / l + 1) % r == 0))
      (1260 / q + 1)) 630

private theorem ed1_small_hit2521 {r d : ℕ}
    (hr : r % 4 = 3) (hle : r ≤ 2522)
    (hd : d ∣ 2521 * ((2521 + r) / 4)) (hs : r ∣ d + 1) :
    scanPositive ed1Small2521 630 = true := by
  let k := (r + 1) / 4
  have hk : 0 < k := by dsimp [k]; omega
  have hk630 : k ≤ 630 := by dsimp [k]; omega
  have hrk : 4 * k - 1 = r := by dsimp [k]; omega
  have hxk : (2521 + r) / 4 = 630 + k := by dsimp [k]; omega
  have hp : Nat.Prime 2521 := by norm_num
  obtain ⟨c, b, hc, hb, hcb⟩ := exists_dvd_and_dvd_of_dvd_mul hd
  rw [hxk] at hb
  have hres : ed1Residue2521 r b = true := by
    unfold ed1Residue2521
    rw [Bool.or_eq_true]
    rcases hp.eq_one_or_self_of_dvd c hc with h | h
    · left
      have hdb : d = b := by simpa [h] using hcb
      rw [hdb, Nat.dvd_iff_mod_eq_zero] at hs
      simp [hs]
    · right
      have hdb : d = 2521 * b := by simpa [h] using hcb
      rw [hdb, Nat.dvd_iff_mod_eq_zero] at hs
      simp [hs]
  apply scanPositive_of_hit hk hk630
  unfold ed1Small2521
  rw [hrk]
  obtain ⟨a, ha⟩ := hb
  have hapos : 0 < a := Nat.pos_of_ne_zero (fun h => by rw [h, Nat.mul_zero] at ha; omega)
  have hbpos : 0 < b := Nat.pos_of_ne_zero (fun h => by rw [h, Nat.zero_mul] at ha; omega)
  by_cases hble : b ≤ 36
  · apply scanPositive_of_hit hbpos hble
    have hbm : (630 + k) % b = 0 := Nat.dvd_iff_mod_eq_zero.mp ⟨a, ha⟩
    simp [hbm, hres]
  · have hale : a ≤ 36 := by
      by_contra hh
      have hlarge := Nat.mul_le_mul (show 37 ≤ b by omega) (show 37 ≤ a by omega)
      change 1369 ≤ b * a at hlarge
      omega
    apply scanPositive_of_hit hapos hale
    have hae : 630 + k = a * b := by rw [ha, Nat.mul_comm]
    have ham : (630 + k) % a = 0 := Nat.dvd_iff_mod_eq_zero.mp ⟨b, hae⟩
    have haq : (630 + k) / a = b := by rw [hae, Nat.mul_div_cancel_left _ hapos]
    simp [ham, haq, hres]

private theorem ed1_large_hit2521 {r d : ℕ}
    (hr : r % 4 = 3) (hlt : 2522 < r)
    (hd : d ∣ 2521 * ((2521 + r) / 4)) (hs : r ∣ d + 1) :
    ed1Large2521 = true := by
  obtain ⟨_, _, _, hlarge⟩ := ed1_offset_bounds (p := 2521) (by decide) (by decide) hr hd hs
  obtain ⟨l, hl, hll, hN, hdiv⟩ := hlarge hlt
  obtain ⟨q, hq⟩ := hdiv
  have hq0 : 0 < q := Nat.pos_of_ne_zero (fun h => by rw [h, Nat.mul_zero] at hq; omega)
  have hql : q ≤ 2521 := by
    by_contra hh
    have hlarge' := Nat.mul_le_mul (show 2522 ≤ r by omega) (show 2522 ≤ q by omega)
    change 6360484 ≤ r * q at hlarge'
    omega
  have hq4 : q % 4 = 3 := by
    have hm := congrArg (fun n : ℕ => n % 4) hq
    have hsm : (2521 * 2521 + 4 * l) % 4 = 1 := by omega
    change (2521 * 2521 + 4 * l) % 4 = (r * q) % 4 at hm
    rw [hsm, Nat.mul_mod r q 4, hr] at hm
    omega
  let k := (q + 1) / 4
  have hk : 0 < k := by dsimp [k]; omega
  have hk630 : k ≤ 630 := by dsimp [k]; omega
  have hqk : 4 * k - 1 = q := by dsimp [k]; omega
  let c := (2521 * 2521 * k) % q
  have hkc : q ∣ 2521 * 2521 * k + l := by
    have hs := (show q ∣ 2521 * 2521 + 4 * l from ⟨r, by rw [hq, Nat.mul_comm]⟩)
    have hu := Dvd.dvd.mul_right hs k
    have he : (2521 * 2521 + 4 * l) * k = q * l + (2521 * 2521 * k + l) := by
      have hqk' : 4 * k = q + 1 := by omega
      calc
        (2521 * 2521 + 4 * l) * k = 2521 * 2521 * k + (4 * k) * l := by ring
        _ = _ := by rw [hqk']; ring
    rw [he] at hu
    exact (Nat.dvd_add_iff_right (Nat.dvd_mul_right q l)).mpr hu
  have hcd : q ∣ c + l := by
    rw [Nat.dvd_iff_mod_eq_zero] at hkc ⊢
    simpa [c, Nat.mod_add_mod] using hkc
  obtain ⟨m, hm⟩ := hcd
  have hm0 : 0 < m := Nat.pos_of_ne_zero (fun h => by rw [h, Nat.mul_zero] at hm; omega)
  have hcl : c < q := Nat.mod_lt _ hq0
  have hmb : m ≤ 1260 / q + 1 := by
    have hmq : m * q ≤ 1260 + q := by rw [Nat.mul_comm, ← hm]; omega
    have hmq' := (Nat.le_div_iff_mul_le hq0).mpr hmq
    rw [show 1260 + q = 1260 + q * 1 by simp, Nat.add_mul_div_left _ _ hq0] at hmq'
    exact hmq'
  have hml : q * m - c = l := by omega
  unfold ed1Large2521
  apply scanPositive_of_hit hk hk630
  rw [hqk]
  apply scanPositive_of_hit hm0 hmb
  change (if (2521 * 2521 + 4 * (q * m - c)) % q != 0 then false else _) = true
  rw [hml]
  have hqs : 2521 * 2521 + 4 * l = q * r := by rw [hq, Nat.mul_comm]
  have hqm : (2521 * 2521 + 4 * l) % q = 0 := Nat.dvd_iff_mod_eq_zero.mp ⟨r, hqs⟩
  have hqr : (2521 * 2521 + 4 * l) / q = r := by rw [hqs, Nat.mul_div_cancel_left _ hq0]
  have hlm : (2521 * ((2521 + r) / 4)) % l = 0 :=
    Nat.dvd_iff_mod_eq_zero.mp ⟨d, by rw [hN, Nat.mul_comm]⟩
  have hld : 2521 * ((2521 + r) / 4) / l = d := by rw [hN, Nat.mul_div_cancel _ hl]
  have hsm := Nat.dvd_iff_mod_eq_zero.mp hs
  simp [hqm, hqr, hlt, hlm, hld, hsm]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem ed1_small_none2521 : scanPositive ed1Small2521 630 = false := by rfl

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem ed1_large_none2521 : ed1Large2521 = false := by rfl

/-- `2521` is covered by the factorized exact-pair branch with `(a,k,e) = (11,2,29)`. -/
theorem ES_2521_via_exact_pair : ES 2521 := by
  have hp : Nat.Prime 2521 := by norm_num
  obtain ⟨hd, he4, hm, hc⟩ :=
    (exact_pair_iff_factorized (k := 2) (e := 29) hp
      (by decide) (by decide) (by decide)).mpr ⟨11, by decide, by decide⟩
  exact ES_of_u_k_family 2521 2 29 hp.pos (by decide) (by decide) (by decide) hd he4 hm hc

/-- ED1 is not universal, even allowing every offset, while `ES 2521` holds. -/
theorem no_ED1_2521 :
    (¬ ∃ r d : ℕ, r % 4 = 3 ∧ d ∣ 2521 * ((2521 + r) / 4) ∧ r ∣ d + 1) ∧ ES 2521 := by
  refine ⟨?_, ES_2521_via_exact_pair⟩
  rintro ⟨r, d, hr, hd, hs⟩
  by_cases hle : r ≤ 2522
  · have hh := ed1_small_hit2521 hr hle hd hs
    rw [ed1_small_none2521] at hh
    contradiction
  · have hh := ed1_large_hit2521 hr (by omega) hd hs
    rw [ed1_large_none2521] at hh
    contradiction

/-- The nonzero quadratic residues modulo 7. -/
private def QR7 (n : ℕ) : Prop := n % 7 = 1 ∨ n % 7 = 2 ∨ n % 7 = 4

private theorem qr7_mul {a b : ℕ} (ha : QR7 a) (hb : QR7 b) : QR7 (a * b) := by
  unfold QR7 at *
  rcases ha with ha | ha | ha <;> rcases hb with hb | hb | hb <;>
    rw [Nat.mul_mod a b 7, ha, hb] <;> decide

private theorem qr7_of_prime_factors (d : ℕ) (hd : 0 < d)
    (hf : ∀ q : ℕ, q.Prime → q ∣ d → QR7 q) : QR7 d := by
  revert hd hf
  induction d using Nat.recOnMul with
  | h0 => omega
  | h1 => intro _ _; exact Or.inl rfl
  | hp q hq => intro _ h; exact h q hq (dvd_refl q)
  | h a b ha hb =>
    intro hd hf
    have ha' : 0 < a := Nat.pos_of_ne_zero (fun h => by simp [h] at hd)
    have hb' : 0 < b := Nat.pos_of_ne_zero (fun h => by simp [h] at hd)
    exact qr7_mul (ha ha' (fun q hq hqa => hf q hq (hqa.trans (Nat.dvd_mul_right a b))))
      (hb hb' (fun q hq hqb => hf q hq (hqb.trans (Nat.dvd_mul_left b a))))

/-- At offset 7, a nonresidue prime factor of `x` produces an ED1 witness
for every `p = 1 (mod 56)`. -/
theorem ed1_offset7_of_nonresidue {p q : ℕ} (hp : p % 56 = 1)
    (hq : q.Prime) (hqdiv : q ∣ (p + 7) / 4)
    (hnr : q % 7 = 3 ∨ q % 7 = 5 ∨ q % 7 = 6) :
    ∃ d : ℕ, d ∣ p * ((p + 7) / 4) ∧ 7 ∣ d + 1 := by
  let x := (p + 7) / 4
  have hx : x % 7 = 2 := by dsimp [x]; omega
  have h2x : 2 ∣ x := Nat.dvd_of_mod_eq_zero (by dsimp [x]; omega)
  have finish (d : ℕ) (hd : d ∣ x) (hmod : d % 7 = 6) :
      ∃ d : ℕ, d ∣ p * x ∧ 7 ∣ d + 1 :=
    ⟨d, Dvd.dvd.mul_left hd p, Nat.dvd_of_mod_eq_zero (by omega)⟩
  rcases hnr with h3 | h5 | h6
  · have hcop : (2 : ℕ).Coprime q := Nat.prime_two.coprime_iff_not_dvd.mpr (by
      intro h
      rcases hq.eq_one_or_self_of_dvd 2 h with h' | h' <;> omega)
    refine finish (2 * q) (hcop.mul_dvd_of_dvd_of_dvd h2x hqdiv) ?_
    rw [Nat.mul_mod, h3]
  · obtain ⟨b, hb⟩ := hqdiv
    have hx' : x = q * b := hb
    rw [hx', Nat.mul_mod, h5] at hx
    exact finish b ⟨q, by rw [hx', Nat.mul_comm]⟩ (by omega)
  · exact finish q hqdiv h6

/-- At offset 7 the square-divisor test cannot beat ED1 on primes
`p = 1 (mod 56)`. -/
theorem offset7_square_test_iff_ED1 {p : ℕ} (hprime : p.Prime) (hp : p % 56 = 1) :
    (∃ d : ℕ, 0 < d ∧ d ∣ (p * ((p + 7) / 4)) ^ 2 ∧ 7 ∣ p * ((p + 7) / 4) + d) ↔
    (∃ d : ℕ, d ∣ p * ((p + 7) / 4) ∧ 7 ∣ d + 1) := by
  let x := (p + 7) / 4
  have hx : x % 7 = 2 := by dsimp [x]; omega
  have hp7 : p % 7 = 1 := by omega
  have hm : (p * x) % 7 = 2 := by rw [Nat.mul_mod, hp7, hx]
  have hN : 0 < p * x := Nat.mul_pos (by omega) (by omega)
  constructor
  · rintro ⟨d, hd, hs, hdiv⟩
    by_contra hno
    have hall (q : ℕ) (hq : q.Prime) (hqdiv : q ∣ x) : QR7 q := by
      have hq0 : q % 7 ≠ 0 := by
        intro hf
        have h := Nat.dvd_iff_mod_eq_zero.mp ((Nat.dvd_iff_mod_eq_zero.mpr hf).trans hqdiv)
        omega
      unfold QR7
      by_contra hf
      have hle : q % 7 < 7 := Nat.mod_lt _ (by decide)
      exact hno (ed1_offset7_of_nonresidue hp hq hqdiv (by omega))
    have hqr := qr7_of_prime_factors d hd (fun q hq hqd => by
      have hqN : q ∣ p * x := (hq.dvd_mul.mp (by
        simpa only [pow_two] using hqd.trans hs)).elim id id
      rcases hq.dvd_mul.mp hqN with hqp | hqx
      · have hqp' := (Nat.prime_dvd_prime_iff_eq hq hprime).mp hqp
        subst q
        exact Or.inl hp7
      · exact hall q hq hqx)
    have hz := Nat.dvd_iff_mod_eq_zero.mp hdiv
    change (p * x + d) % 7 = 0 at hz
    rw [Nat.add_mod, hm] at hz
    unfold QR7 at hqr
    omega
  · rintro ⟨d, hd, hdiv⟩
    have hd0 : 0 < d := Nat.pos_of_ne_zero (fun h => by
      subst d; exact hN.ne' (zero_dvd_iff.mp hd))
    refine ⟨p * x * d, Nat.mul_pos hN hd0, ?_, ?_⟩
    · simpa only [pow_two] using Nat.mul_dvd_mul (dvd_refl (p * x)) hd
    · have h := Dvd.dvd.mul_left hdiv (p * x)
      simpa [Nat.mul_add, Nat.add_comm] using h

private theorem offset11_residue_table :
    ∀ a b : Fin 11, a.val ≠ 0 →
      (b.val = 2 ∨ b.val = 6 ∨ b.val = 7 ∨ b.val = 8 ∨ b.val = 10) →
      ∃ j : Fin 5, (4 * a.val * a.val + b.val * 3 ^ j.val) % 11 = 0 := by decide

/-- If 9 divides the first denominator, the powers of 3 in its square
can move any nonresidue prime factor to the required class modulo 11. -/
theorem ES_offset11_of_nine_and_nonresidue {p x q : ℕ} (hp : 0 < p)
    (hx : 4 * x = p + 11) (hx11 : x % 11 ≠ 0) (h9 : 9 ∣ x)
    (hq : q.Prime) (hqdiv : q ∣ x)
    (hnr : q % 11 = 2 ∨ q % 11 = 6 ∨ q % 11 = 7 ∨ q % 11 = 8 ∨ q % 11 = 10) :
    ES p := by
  have hmod : p ≡ 4 * x [MOD 11] := by rw [hx]; change p % 11 = (p + 11) % 11; omega
  obtain ⟨j, hj⟩ := offset11_residue_table
    ⟨x % 11, Nat.mod_lt _ (by decide)⟩ ⟨q % 11, Nat.mod_lt _ (by decide)⟩ hx11 hnr
  have hrem : 4 * x * x + q * 3 ^ j.val ≡ 0 [MOD 11] := by
    have h₁ := ((Nat.mod_modEq x 11).mul_left 4).mul (Nat.mod_modEq x 11)
    have h₂ := (Nat.mod_modEq q 11).mul_right (3 ^ j.val)
    exact (h₁.add h₂).symm.trans (by simpa [Nat.ModEq] using hj)
  have hdiv : 11 ∣ p * x + q * 3 ^ j.val :=
    Nat.modEq_zero_iff_dvd.mp (((hmod.mul_right x).add_right _).trans hrem)
  have h3 : Nat.Prime 3 := by decide
  have h3q : (3 : ℕ).Coprime q := h3.coprime_iff_not_dvd.mpr (by
    intro hd
    have he := (Nat.prime_dvd_prime_iff_eq h3 hq).mp hd
    omega)
  have h9q : (9 : ℕ).Coprime q := h3q.pow_left 2
  have h9qx : q * 9 ∣ x := h9q.symm.mul_dvd_of_dvd_of_dvd hqdiv h9
  have hjdiv : 3 ^ j.val ∣ 9 ^ 2 := by
    have hj' : j.val ≤ 4 := by have := j.isLt; omega
    exact pow_dvd_pow 3 hj'
  have hd : q * 3 ^ j.val ∣ (p * x) ^ 2 := by
    have hd' : q * 3 ^ j.val ∣ (q * 9) ^ 2 := by
      rw [mul_pow]
      exact Nat.mul_dvd_mul ⟨q, by ring⟩ hjdiv
    exact hd'.trans (pow_dvd_pow_of_dvd (Dvd.dvd.mul_left h9qx p) 2)
  have h11 : Nat.Prime 11 := by decide
  have hc : (11 : ℕ).Coprime (p * x) := h11.coprime_iff_not_dvd.mpr (by
    intro h
    have hx' : ¬ (11 : ℕ) ∣ x := fun hd => hx11 (Nat.dvd_iff_mod_eq_zero.mp hd)
    rcases h11.dvd_mul.mp h with hpd | hxd
    · have hh := (hmod.dvd_iff (dvd_refl 11)).mp hpd
      exact (h11.dvd_mul.mp hh).elim (by decide) hx'
    · exact hx' hxd)
  have hN : 0 < p * x := Nat.mul_pos hp (by omega)
  obtain ⟨u, v, hu, hv, _, huv, hs⟩ :=
    primitive_pair_of_square_divisor hN (show 0 < q * 3 ^ j.val from
      Nat.mul_pos hq.pos (by positivity)) hd hc hdiv
  exact es_divisor_pair p 11 x u v hp (by decide) hx hu hv
    ((Nat.dvd_mul_right u v).trans huv) ((Nat.dvd_mul_left v u).trans huv) hs

/-- The offset-11 condition applies throughout this progression in the hard class. -/
theorem ES_offset11_progression (t : ℕ) :
    (316681 + 526680 * t) % 840 = 1 ∧ ES (316681 + 526680 * t) := by
  refine ⟨by omega, ?_⟩
  apply ES_offset11_of_nine_and_nonresidue (x := 79173 + 131670 * t) (q := 19)
  · omega
  · omega
  · omega
  · exact Nat.dvd_of_mod_eq_zero (by omega)
  · norm_num
  · exact Nat.dvd_of_mod_eq_zero (by omega)
  · decide

/-- The base point of the new progression has no ED1 witness at offset 11. -/
theorem not_ED1_316681_offset11 :
    ¬ ∃ d : ℕ, d ∣ 316681 * ((316681 + 11) / 4) ∧ 11 ∣ d + 1 := by
  rintro ⟨d, hd, h11⟩
  have hp : Nat.Prime 316681 := by norm_num
  have h3 : Nat.Prime 3 := by norm_num
  have h19 : Nat.Prime 19 := by norm_num
  have h463 : Nat.Prime 463 := by norm_num
  change d ∣ 316681 ^ 1 * (3 ^ 2 * (19 ^ 1 * 463 ^ 1)) at hd
  obtain ⟨a, b, ha, hb, rfl⟩ := exists_dvd_and_dvd_of_dvd_mul hd
  obtain ⟨c, f, hc, hf, rfl⟩ := exists_dvd_and_dvd_of_dvd_mul hb
  obtain ⟨g, h, hg, hh, rfl⟩ := exists_dvd_and_dvd_of_dvd_mul hf
  obtain ⟨i, hi, rfl⟩ := (Nat.dvd_prime_pow hp).mp ha
  obtain ⟨j, hj, rfl⟩ := (Nat.dvd_prime_pow h3).mp hc
  obtain ⟨k, hk, rfl⟩ := (Nat.dvd_prime_pow h19).mp hg
  obtain ⟨l, hl, rfl⟩ := (Nat.dvd_prime_pow h463).mp hh
  interval_cases i <;> interval_cases j <;> interval_cases k <;> interval_cases l <;> norm_num at h11

private theorem offset_lt_of_one_multiple {p r x y c : ℕ} (hp : p.Prime)
    (hxp : x < p) (hxy : x < y) (hc : 0 < c) (hpn : ¬ p ∣ y)
    (he : r * c * y = x * y + p * x * c) : r < p := by
  have hle : x ≤ r * c := Nat.le_of_mul_le_mul_right (c := y) (by omega) (by omega)
  let d := r * c - x
  have hdx : d + x = r * c := by dsimp [d]; omega
  have hdy : d * y = p * x * c := by
    have hm := congrArg (fun n : ℕ => n * y) hdx
    change (d + x) * y = r * c * y at hm
    rw [Nat.add_mul, he] at hm
    omega
  have hpd : p ∣ d := (hp.dvd_mul.mp (show p ∣ d * y from
    ⟨x * c, by rw [hdy]; ring⟩)).resolve_right hpn
  obtain ⟨t, ht⟩ := hpd
  have hdt : d < p * c := by
    apply Nat.lt_of_mul_lt_mul_right (a := y)
    calc
      d * y = (p * c) * x := by rw [hdy]; ring
      _ < (p * c) * y := Nat.mul_lt_mul_of_pos_left hxy (Nat.mul_pos hp.pos hc)
  have htc : t < c := Nat.lt_of_mul_lt_mul_left (by rwa [ht] at hdt)
  have hrc : r * c < p * c := by
    calc
      r * c = p * t + x := by rw [← hdx, ht]
      _ < p * t + p := Nat.add_lt_add_left hxp _
      _ = p * (t + 1) := by ring
      _ ≤ p * c := Nat.mul_le_mul_left p (by omega)
  exact Nat.lt_of_mul_lt_mul_right hrc

private theorem offset_le_of_two_multiples {p r x a b : ℕ} (hp : 0 < p)
    (ha : 0 < a) (hb : 0 < b)
    (he : r * (p * a) * (p * b) = p * x * (p * a + p * b)) : r ≤ 2 * x := by
  have he' : r * (a * b) = x * (a + b) := by
    apply Nat.eq_of_mul_eq_mul_left (Nat.mul_pos hp hp)
    linear_combination he
  have hab : a + b ≤ 2 * (a * b) := by
    have ha' := Nat.mul_le_mul_left a (show 1 ≤ b by omega)
    have hb' := Nat.mul_le_mul_right b (show 1 ≤ a by omega)
    rw [mul_one] at ha'
    rw [one_mul] at hb'
    omega
  apply Nat.le_of_mul_le_mul_right (c := a * b) _ (Nat.mul_pos ha hb)
  calc
    r * (a * b) = x * (a + b) := he'
    _ ≤ x * (2 * (a * b)) := Nat.mul_le_mul_left x hab
    _ = (2 * x) * (a * b) := by ring

private theorem short_offset_of_ordered_data {p r x y z : ℕ}
    (hp : p.Prime) (hp4 : p % 4 = 1) (hr : 0 < r) (hb : r ≤ 2 * p)
    (hx : 4 * x = p + r) (hxy : x < y) (hyz : y < z)
    (he : r * y * z = p * x * (y + z)) : r < p := by
  have hcop := offset_coprime hp hp4 hr hb hx
  have hn : ¬ p ∣ r :=
    hp.coprime_iff_not_dvd.mp (hcop.of_dvd_right (Nat.dvd_mul_right p x)).symm
  have hpd : p ∣ r * (y * z) := ⟨x * (y + z), by linear_combination he⟩
  have hym := hp.dvd_mul.mp ((hp.dvd_mul.mp hpd).resolve_left hn)
  have hxp : x < p := by omega
  by_cases hy : p ∣ y
  · obtain ⟨a, ha⟩ := hy
    have ha0 : 0 < a := Nat.pos_of_ne_zero (fun h => by rw [h, mul_zero] at ha; omega)
    by_cases hz : p ∣ z
    · obtain ⟨b, hb'⟩ := hz
      have hb0 : 0 < b := Nat.pos_of_ne_zero (fun h => by rw [h, mul_zero] at hb'; omega)
      have he' : r * (p * a) * (p * b) = p * x * (p * a + p * b) := by
        rwa [← ha, ← hb']
      have hle := offset_le_of_two_multiples hp.pos ha0 hb0 he'
      omega
    · have he' : r * a * z = x * z + p * x * a := by
        rw [ha] at he
        apply Nat.eq_of_mul_eq_mul_left hp.pos
        linear_combination he
      exact offset_lt_of_one_multiple hp hxp (hxy.trans hyz) ha0 hz he'
  · obtain ⟨b, hb'⟩ := hym.resolve_left hy
    have hb0 : 0 < b := Nat.pos_of_ne_zero (fun h => by rw [h, mul_zero] at hb'; omega)
    have he' : r * b * y = x * y + p * x * b := by
      rw [hb'] at he
      apply Nat.eq_of_mul_eq_mul_left hp.pos
      linear_combination he
    exact offset_lt_of_one_multiple hp hxp hxy hb0 hy he'

/-- Every strictly ordered solution for a prime `p = 1 (mod 4)` starts with
a denominator strictly below `p/2`, rather than the elementary `3p/4`. -/
theorem first_denominator_lt_half_prime {p x y z : ℕ} (hp : p.Prime) (hp4 : p % 4 = 1)
    (hx : 1 ≤ x) (hxy : x < y) (hyz : y < z)
    (h : (4 / p : ℚ) = 1 / x + 1 / y + 1 / z) : 2 * x < p := by
  have hp2 := hp.two_le
  obtain ⟨r, _, _, hr, hb, hpx, he, _⟩ := ordered_factor_data (by omega) hx hxy hyz h
  have hshort := short_offset_of_ordered_data hp hp4 hr hb hpx hxy hyz he
  omega

/-- The square-factor test remains exact with `r < p`: use the factor
produced by the smallest denominator for necessity. -/
theorem ES_iff_short_factor {p : ℕ} (hp : p.Prime) (hp4 : p % 4 = 1) :
    ES p ↔ ∃ r x d : ℕ, 0 < r ∧ r < p ∧ 4 * x = p + r ∧
      0 < d ∧ d ∣ (p * x)^2 ∧ r ∣ (p * x + d) := by
  have hp2 := hp.two_le
  constructor
  · intro hs
    obtain ⟨x, y, z, hx, hxy, hyz, h⟩ := ES_ordered (by omega) hs
    obtain ⟨r, d, e, hr, hb, hpx, he, hd, _, hfac, hdiv, _⟩ :=
      ordered_factor_data (by omega) hx hxy hyz h
    exact ⟨r, x, d, hr, short_offset_of_ordered_data hp hp4 hr hb hpx hxy hyz he,
      hpx, hd, ⟨e, hfac.symm⟩, hdiv⟩
  · rintro ⟨r, x, d, hr, hlt, hx, hd, hsq, hmod⟩
    have hN := Nat.mul_pos hp.pos (show 0 < x by omega)
    obtain ⟨u, v, hu, hv, _, huv, hsum⟩ :=
      primitive_pair_of_square_divisor hN hd hsq (offset_coprime hp hp4 hr (by omega) hx) hmod
    exact es_divisor_pair p r x u v hp.pos hr hx hu hv
      ((Nat.dvd_mul_right u v).trans huv) ((Nat.dvd_mul_left v u).trans huv) hsum

/-- The original conjecture is equivalent to finding a short factor witness
for each rigid prime. -/
theorem erdos_242_iff_rigid_short_factor :
    (∀ n : ℕ, 2 < n → ∃ x y z : ℕ, 1 ≤ x ∧ x < y ∧ y < z ∧
      (4 / n : ℚ) = 1 / x + 1 / y + 1 / z) ↔
      (∀ p : ℕ, RigidPrime p → ∃ r x d : ℕ, 0 < r ∧ r < p ∧ 4 * x = p + r ∧
        0 < d ∧ d ∣ (p * x)^2 ∧ r ∣ (p * x + d)) := by
  rw [erdos_242_iff_rigid]
  have h4 (p : ℕ) (hp : RigidPrime p) : p % 4 = 1 := by
    rcases hp.2.2.1 with h | h | h | h | h | h <;> omega
  exact ⟨fun h p hp => (ES_iff_short_factor hp.1 (h4 p hp)).mp (h p hp),
    fun h p hp => (ES_iff_short_factor hp.1 (h4 p hp)).mpr (h p hp)⟩

/-- The two primitive branches after eliminating the offset and writing
`x = a*u*v`. The free divisor `v` is not bounded by the template. -/
def FactorTemplate (p a u v t : ℕ) : Prop :=
  (4 * a * u * t - 1) * v = p * t + u ∨
  (4 * a * u * t - 1) * v = p * (t + u)

private theorem template_denominator_gt {a u t : ℕ} (ha : 0 < a)
    (hu : 0 < u) (ht : 0 < t) : t + u < 4 * a * u * t - 1 := by
  have h₁ := Nat.mul_le_mul_left u (show 1 ≤ t by omega)
  have h₂ := Nat.mul_le_mul_right t (show 1 ≤ u by omega)
  have h₃ := Nat.mul_le_mul_right (u * t) (show 1 ≤ a by omega)
  have h₄ : 4 * a * u * t = 4 * (a * (u * t)) := by ring
  simp only [one_mul, mul_one] at h₁ h₂ h₃
  have h₅ : 0 < u * t := Nat.mul_pos hu ht
  omega

theorem ES_iff_factor_template {p : ℕ} (hp : p.Prime) (hp4 : p % 4 = 1) :
    ES p ↔ ∃ a u v t : ℕ, 0 < a ∧ 0 < u ∧ 0 < v ∧ 0 < t ∧ FactorTemplate p a u v t := by
  constructor
  · intro hs
    obtain ⟨r, x, u, v, hr, _, hx, hu, hv, _, hd, hsum⟩ :=
      (ES_iff_primitive_pair_on_x hp hp4).mp hs
    obtain ⟨a, ha⟩ := hd
    have hapos : 0 < a := Nat.pos_of_ne_zero (fun h => by rw [h, mul_zero] at ha; omega)
    rcases hsum with hsum | hsum <;> obtain ⟨t, ht⟩ := hsum
    all_goals
      have htpos : 0 < t := Nat.pos_of_ne_zero (fun h => by rw [h, mul_zero] at ht; omega)
      refine ⟨a, u, v, t, hapos, hu, hv, htpos, ?_⟩
      have hD : 4 * a * u * t - 1 + 1 = 4 * a * u * t := by
        have := template_denominator_gt hapos hu htpos
        omega
      have hre : (4 * a * u * t - 1) * v + v = (4 * x) * t := by
        calc
          _ = (4 * a * u * t - 1 + 1) * v := by ring
          _ = (4 * x) * t := by rw [hD, ha]; ring
      rw [hx, Nat.add_mul, ← ht] at hre
    · exact Or.inl (by omega)
    · right
      rw [Nat.mul_add]
      omega
  · rintro ⟨a, u, v, t, ha, hu, hv, ht, h⟩
    let x := u * v * a
    let D := 4 * a * u * t - 1
    have hD : D + 1 = 4 * a * u * t := by
      have := template_denominator_gt ha hu ht
      dsimp [D]; omega
    have hvx : v ∣ x := (Nat.dvd_mul_left v u).trans (Nat.dvd_mul_right (u * v) a)
    have hux : u ∣ x := (Nat.dvd_mul_right u v).trans (Nat.dvd_mul_right (u * v) a)
    have hcalc : D * v + v = (4 * x) * t := by
      calc
        _ = (D + 1) * v := by ring
        _ = _ := by rw [hD]; dsimp [x]; ring
    rcases h with h | h
    all_goals
      change D * v = _ at h
      have hpos : p * t < (4 * x) * t := by
        rw [← hcalc, h]
        try rw [Nat.mul_add]
        omega
      have hpx : p < 4 * x := Nat.lt_of_mul_lt_mul_right hpos
      let r := 4 * x - p
      have hr : 0 < r := by dsimp [r]; omega
      have hx : 4 * x = p + r := by dsimp [r]; omega
      rw [hx, Nat.add_mul, h] at hcalc
    · exact es_divisor_pair p r x u v hp.pos hr hx hu hv
        (Dvd.dvd.mul_left hux p) (Dvd.dvd.mul_left hvx p) ⟨t, by omega⟩
    · rw [Nat.mul_add] at hcalc
      exact es_divisor_pair p r x (p * u) v hp.pos hr hx (Nat.mul_pos hp.pos hu) hv
        (Nat.mul_dvd_mul (dvd_refl p) hux) (Dvd.dvd.mul_left hvx p) ⟨t, by omega⟩

/-- For the weighted template, `p` itself must divide the template modulus. -/
theorem weighted_template_prime_dvd {p a u v t : ℕ} (hp : p.Prime) (ha : 0 < a)
    (hu : 0 < u) (ht : 0 < t) (h : (4 * a * u * t - 1) * v = p * (t + u)) :
    p ∣ 4 * a * u * t - 1 := by
  let D := 4 * a * u * t - 1
  change D * v = p * (t + u) at h
  have hlt : t + u < D := template_denominator_gt ha hu ht
  have hd : p ∣ D * v := ⟨t + u, h⟩
  rcases hp.dvd_mul.mp hd with hd | hv
  · exact hd
  · obtain ⟨w, hw⟩ := hv
    have hw' : D * w = t + u := Nat.eq_of_mul_eq_mul_left hp.pos (by rw [hw] at h; linear_combination h)
    have hw0 : 0 < w := Nat.pos_of_ne_zero (fun h => by rw [h, mul_zero] at hw'; omega)
    have hle := Nat.mul_le_mul_left D (show 1 ≤ w by omega)
    rw [mul_one, hw'] at hle
    omega

private theorem no_template_one_mod {p a u v t : ℕ} (ha : 0 < a) (hu : 0 < u)
    (ht : 0 < t) (hp : p ≡ 1 [MOD 4 * a * u * t - 1]) :
    ¬ FactorTemplate p a u v t := by
  let D := 4 * a * u * t - 1
  have hlt : t + u < D := template_denominator_gt ha hu ht
  intro h
  have hd : D ∣ t + u := by
    rcases h with h | h
    · have hh : p * t + u ≡ t + u [MOD D] := by
        simpa using (hp.mul_right t).add_right u
      exact (hh.dvd_iff (dvd_refl D)).mp ⟨v, h.symm⟩
    · have hh : p * (t + u) ≡ t + u [MOD D] := by
        simpa using hp.mul_right (t + u)
      exact (hh.dvd_iff (dvd_refl D)).mp ⟨v, h.symm⟩
  have hle : D ≤ t + u := Nat.le_of_dvd (by omega) hd
  omega

/-- A search that gives a common bound to `a`, `u` and `t` misses arbitrarily
large primes in the hard class `1 mod 840`, even with no bound on `v`. -/
theorem hard_primes_evade_bounded_templates (B N : ℕ) :
    ∃ p : ℕ, p.Prime ∧ N < p ∧ p % 840 = 1 ∧
      ∀ a u v t : ℕ, 0 < a → 0 < u → 0 < t →
        a ≤ B → u ≤ B → t ≤ B → ¬ FactorTemplate p a u v t := by
  let M := 840 * Nat.factorial (4 * B ^ 3)
  have hM : M ≠ 0 := (Nat.mul_pos (by decide) (Nat.factorial_pos _)).ne'
  obtain ⟨p, hp, hpn, hmod⟩ := Nat.exists_prime_gt_modEq_one N hM
  have h840 : 840 ∣ M := Nat.dvd_mul_right _ _
  have hp840 := hmod.of_dvd h840
  refine ⟨p, hp, hpn, hp840, ?_⟩
  intro a u v t ha hu ht haB huB htB
  let D := 4 * a * u * t - 1
  have hDp : 0 < D := by have := template_denominator_gt ha hu ht; omega
  have hbound : 4 * a * u * t ≤ 4 * B ^ 3 := by
    calc
      _ = 4 * (a * u * t) := by ring
      _ ≤ 4 * (B * B * B) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.mul_le_mul haB huB) htB)
      _ = _ := by ring
  have hDB : D ≤ 4 * B ^ 3 := by dsimp [D]; omega
  have hDM : D ∣ M :=
    (Nat.dvd_factorial hDp hDB).trans (Nat.dvd_mul_left _ _)
  exact no_template_one_mod ha hu ht (hmod.of_dvd hDM)

/-- The template equations give an exact proof target for the rigid primes. -/
theorem erdos_242_iff_rigid_template :
    (∀ n : ℕ, 2 < n → ∃ x y z : ℕ, 1 ≤ x ∧ x < y ∧ y < z ∧
      (4 / n : ℚ) = 1 / x + 1 / y + 1 / z) ↔
      (∀ p : ℕ, RigidPrime p → ∃ a u v t : ℕ,
        0 < a ∧ 0 < u ∧ 0 < v ∧ 0 < t ∧ FactorTemplate p a u v t) := by
  rw [erdos_242_iff_rigid]
  have h4 (p : ℕ) (hp : RigidPrime p) : p % 4 = 1 := by
    rcases hp.2.2.1 with h | h | h | h | h | h <;> omega
  exact ⟨fun h p hp => (ES_iff_factor_template hp.1 (h4 p hp)).mp (h p hp),
    fun h p hp => (ES_iff_factor_template hp.1 (h4 p hp)).mpr (h p hp)⟩

/-- Move the cofactor's Jacobi symbol across the offset. For even cofactors,
`r = 7 (mod 8)` makes the factor of 2 neutral. -/
theorem jacobi_cofactor_transport {p r x a : ℕ} (hp : p % 8 = 1)
    (hr : r % 4 = 3) (hx : 4 * x = p + r) (ha : 0 < a) (hd : a ∣ x) :
    jacobiSym (a : ℤ) r = jacobiSym (p : ℤ) a := by
  have hro : Odd r := Nat.odd_iff.mpr (by omega)
  revert ha hd
  induction a using Nat.strong_induction_on with
  | h a ih =>
    intro ha hd
    by_cases hao : a % 2 = 1
    · obtain ⟨k, hk⟩ := hd
      have hmod : (r : ℤ) ≡ -(p : ℤ) [ZMOD (a : ℤ)] := by
        apply Int.modEq_iff_dvd.mpr
        refine ⟨-(4 * (k : ℤ)), ?_⟩
        have hx' : 4 * (x : ℤ) = (p : ℤ) + r := by exact_mod_cast hx
        have hk' : (x : ℤ) = (a : ℤ) * k := by exact_mod_cast hk
        linear_combination hx' - 4 * hk'
      have hj := jacobiSym.mod_left' hmod
      rw [jacobiSym.neg _ (Nat.odd_iff.mpr hao), ZMod.χ₄_nat_eq_if_mod_four, hao] at hj
      rcases Nat.odd_mod_four_iff.mp hao with h1 | h3
      · rw [jacobiSym.quadratic_reciprocity_one_mod_four h1 hro]
        simpa [h1] using hj
      · rw [jacobiSym.quadratic_reciprocity_three_mod_four h3 hr]
        rw [if_neg (by decide : (1 : ℕ) ≠ 0), if_neg (by omega : a % 4 ≠ 1)] at hj
        linarith only [hj]
    · let b := a / 2
      have hab : a = 2 * b := by dsimp [b]; omega
      have hb : 0 < b := by omega
      have hba : b ∣ a := ⟨2, by rw [hab, mul_comm]⟩
      have h2x : 2 ∣ x := (show 2 ∣ a from ⟨b, hab⟩).trans hd
      have hr8 : r % 8 = 7 := by
        obtain ⟨j, hj⟩ := h2x
        omega
      have hp2 : jacobiSym (p : ℤ) 2 = 1 := by
        have hm : (p : ℤ) % 2 = 1 % 2 := by omega
        exact (jacobiSym.mod_left' hm).trans (jacobiSym.one_left 2)
      have h22 : jacobiSym 2 r = 1 := by
        rw [jacobiSym.at_two hro, ZMod.χ₈_nat_eq_if_mod_eight, hr8]
        have hm : r % 2 = 1 := by omega
        simp [hm]
      have hc := ih b (by omega) hb (hba.trans hd)
      rw [hab, Nat.cast_mul, jacobiSym.mul_left, jacobiSym.mul_right' _ (by decide) hb.ne',
        show ((2 : ℕ) : ℤ) = 2 by rfl, h22, hp2, one_mul, one_mul]
      exact hc

/-- In the hard classes the least quadratic nonresidue is a prime below `p/4`.
The reflections `a ↦ p-a`, `p-2*a`, `p-3*a` preserve its character. -/
private theorem exists_small_prime_nonresidue_minimal {p : ℕ} (hp : p.Prime)
    (hp8 : p % 8 = 1) (hp3 : p % 3 = 1) :
    ∃ q : ℕ, q.Prime ∧ Odd q ∧ 4 * q < p ∧ q*q < p ∧ jacobiSym (q : ℤ) p = -1 ∧
      ∀ a : ℕ, jacobiSym (a : ℤ) p = -1 → q ≤ a := by
  classical
  letI : Fact p.Prime := ⟨hp⟩
  have hp4 : p % 4 = 1 := by omega
  have hpo : Odd p := Nat.odd_iff.mpr (by omega)
  have hneg : legendreSym p (-1) = 1 := by
    rw [jacobiSym.legendreSym.to_jacobiSym, jacobiSym.at_neg_one hpo, ZMod.χ₄_nat_eq_if_mod_four,
      hp4]
    simp [Nat.odd_iff.mp hpo]
  have htwo : legendreSym p 2 = 1 := by
    rw [jacobiSym.legendreSym.to_jacobiSym, jacobiSym.at_two hpo, ZMod.χ₈_nat_eq_if_mod_eight, hp8]
    simp [Nat.odd_iff.mp hpo]
  have hthree : legendreSym p 3 = 1 := by
    rw [jacobiSym.legendreSym.to_jacobiSym]
    have hrec := jacobiSym.quadratic_reciprocity_one_mod_four (a := p) (b := 3) hp4 (by decide)
    rw [show ((3 : ℕ) : ℤ) = 3 by rfl] at hrec
    rw [← hrec]
    exact (jacobiSym.mod_left' (by omega : (p : ℤ) % 3 = 1 % 3)).trans
      (jacobiSym.one_left 3)
  let P (a : ℕ) : Prop := legendreSym p (a : ℤ) = -1
  have hPsmall : ∃ a, a < p ∧ P a := by
    obtain ⟨a, ha⟩ := FiniteField.exists_nonsquare (F := ZMod p) (by rw [ZMod.ringChar_zmod_n]; omega)
    exact ⟨a.val, a.val_lt, (legendreSym.eq_neg_one_iff' p).mpr (by simpa using ha)⟩
  have hP : ∃ a, P a := hPsmall.imp (fun _ ha => ha.2)
  let q := Nat.find hP
  have hq : P q := Nat.find_spec hP
  have hmin {a : ℕ} (ha : P a) : q ≤ a := Nat.find_min' hP ha
  have hqp : q < p := by
    obtain ⟨a, hap, ha⟩ := hPsmall
    exact (hmin ha).trans_lt hap
  have hq2 : 2 ≤ q := by
    apply Classical.byContradiction
    intro h
    have he : q = 0 ∨ q = 1 := by omega
    rcases he with he | he <;> simp [P, he] at hq
  have hreflect {c : ℕ} (hc : c * q ≤ p) (hs : legendreSym p (c : ℤ) = 1) :
      P (p - c * q) := by
    have hz : ((p - c * q : ℕ) : ZMod p) =
        ((-1 * ((c : ℤ) * (q : ℤ)) : ℤ) : ZMod p) := by
      rw [Nat.cast_sub hc, ZMod.natCast_self, Nat.cast_mul]
      push_cast
      ring
    have hcast : legendreSym p ((p - c * q : ℕ) : ℤ) =
        legendreSym p (-1 * ((c : ℤ) * (q : ℤ))) := by
      unfold legendreSym
      rw [Int.cast_natCast, hz]
    change legendreSym p ((p - c * q : ℕ) : ℤ) = -1
    rw [hcast, legendreSym.mul, legendreSym.mul, hneg, hs]
    simpa [P] using hq
  have h2q : 2 * q ≤ p := by
    have h := hmin (hreflect (c := 1) (by omega) (by simp))
    omega
  have h3q : 3 * q ≤ p := by
    have h := hmin (hreflect (c := 2) h2q (by simpa using htwo))
    omega
  have h4q : 4 * q < p := by
    have h := hmin (hreflect (c := 3) h3q (by simpa using hthree))
    omega
  have hres {a : ℕ} (ha : 0 < a) (haq : a < q) : legendreSym p (a : ℤ) = 1 := by
    have h0 : ((a : ℤ) : ZMod p) ≠ 0 := by
      rw [Int.cast_natCast, ne_eq, ZMod.natCast_zmod_eq_zero_iff_dvd]
      exact fun h => (not_le_of_gt (haq.trans hqp)) (Nat.le_of_dvd ha h)
    rcases legendreSym.eq_one_or_neg_one p h0 with h | h
    · exact h
    · exact False.elim ((not_lt_of_ge (hmin h)) haq)
  have hprime : q.Prime := by
    apply Classical.byContradiction
    intro hn
    obtain ⟨a, ha, ha2, haq⟩ := Nat.exists_dvd_of_not_prime2 hq2 hn
    obtain ⟨b, hb⟩ := ha
    have hb0 : 0 < b := by
      apply Classical.byContradiction
      intro h
      have : b = 0 := Nat.eq_zero_of_not_pos h
      simp [this] at hb
      omega
    have hbq : b < q := by
      rw [hb]
      simpa using Nat.mul_lt_mul_of_pos_right (show 1 < a by omega) hb0
    have he : legendreSym p (q : ℤ) = 1 := by
      rw [hb, Nat.cast_mul, legendreSym.mul, hres (by omega) haq, hres hb0 hbq, one_mul]
    simp [P, he] at hq
  have hqo : Odd q := hprime.odd_of_ne_two (fun h => by simp [P, h, htwo] at hq)
  have hqq : q*q < p := by
    by_contra hn
    have heq : p ≠ q*q := by
      intro he
      have he' : q ∣ p := ⟨q, he⟩
      exact (show q ≠ p by omega) ((Nat.prime_dvd_prime_iff_eq hprime hp).mp he')
    have hlt : p < q*q := lt_of_le_of_ne (Nat.le_of_not_gt hn) heq
    have hq0 : 0 < q := by omega
    have hk0 : 0 < p/q := Nat.div_pos hqp.le hq0
    have hkq : p/q < q := (Nat.div_lt_iff_lt_mul hq0).mpr hlt
    have hrq : p%q < q := Nat.mod_lt p hq0
    have hprod : (p/q)*q ≤ p := by have := Nat.mod_add_div p q; rw [mul_comm]; omega
    have hr : p - (p/q)*q = p%q := by have := Nat.mod_add_div p q; rw [mul_comm]; omega
    have hbad := hreflect hprod (hres hk0 hkq)
    rw [hr] at hbad
    have : q ≤ p%q := hmin hbad
    omega
  refine ⟨q, hprime, hqo, h4q, hqq, (jacobiSym.legendreSym.to_jacobiSym p q).symm.trans hq, ?_⟩
  intro a ha
  exact hmin ((jacobiSym.legendreSym.to_jacobiSym p a).trans ha)

/-- In the hard classes there is a prime quadratic nonresidue below `p/4`. -/
theorem exists_small_prime_nonresidue {p : ℕ} (hp : p.Prime)
    (hp8 : p % 8 = 1) (hp3 : p % 3 = 1) :
    ∃ q : ℕ, q.Prime ∧ Odd q ∧ 4 * q < p ∧ jacobiSym (q : ℤ) p = -1 := by
  obtain ⟨q, hq, ho, h4, _, hj, _⟩ := exists_small_prime_nonresidue_minimal hp hp8 hp3
  exact ⟨q, hq, ho, h4, hj⟩

private theorem neg_jacobi_numerator_has_prime_factor {p n : ℕ}
    (hp : 1 < p) (h : jacobiSym (n : ℤ) p = -1) :
    ∃ q : ℕ, q.Prime ∧ q ∣ n ∧ jacobiSym (q : ℤ) p = -1 := by
  revert h
  induction n using Nat.recOnMul with
  | h0 =>
    intro h
    rw [Nat.cast_zero, jacobiSym.zero_left hp] at h
    norm_num at h
  | h1 => simp
  | hp q hq => exact fun h => ⟨q, hq, dvd_refl q, h⟩
  | h a b ha hb =>
    intro h
    rw [Nat.cast_mul, jacobiSym.mul_left] at h
    have hfactor : jacobiSym (a : ℤ) p = -1 ∨ jacobiSym (b : ℤ) p = -1 := by
      simpa only [List.mem_cons, List.not_mem_nil, or_false, eq_comm] using
        (List.neg_one_mem_of_prod_eq_neg_one
          (l := [jacobiSym (a : ℤ) p, jacobiSym (b : ℤ) p]) (by simpa using h))
    rcases hfactor with h | h
    · obtain ⟨q, hq, hd, hχ⟩ := ha h
      exact ⟨q, hq, hd.trans (Nat.dvd_mul_right a b), hχ⟩
    · obtain ⟨q, hq, hd, hχ⟩ := hb h
      exact ⟨q, hq, hd.trans (Nat.dvd_mul_left b a), hχ⟩

private theorem jacobi_small_residues_one_mod_840 {p : ℕ} (hp : p % 840 = 1) :
    jacobiSym 2 p = 1 ∧ jacobiSym (3 : ℤ) p = 1 ∧
      jacobiSym (5 : ℤ) p = 1 ∧ jacobiSym (7 : ℤ) p = 1 := by
  have hpo : Odd p := Nat.odd_iff.mpr (by omega)
  have htwo : jacobiSym 2 p = 1 := by
    rw [jacobiSym.at_two hpo, ZMod.χ₈_nat_eq_if_mod_eight, show p % 8 = 1 by omega]
    simp [Nat.odd_iff.mp hpo]
  have hsmall (b : ℕ) (hbo : Odd b) (hb : b ∣ 840) : jacobiSym (b : ℤ) p = 1 := by
    rw [← jacobiSym.quadratic_reciprocity_one_mod_four (show p % 4 = 1 by omega) hbo]
    have hp1 : p ≡ 1 [MOD 840] := by simpa [Nat.ModEq] using hp
    exact (jacobiSym.mod_left' (Int.natCast_modEq_iff.mpr (hp1.of_dvd hb))).trans
      (jacobiSym.one_left b)
  exact ⟨htwo, hsmall 3 (by decide) (by decide), hsmall 5 (by decide) (by decide),
    hsmall 7 (by decide) (by decide)⟩

private theorem shifted_quotient_nonresidue {p q c : ℕ} (hp : p % 4 = 1)
    (hcq : c * q < p) (hd : 4 ∣ p - c * q)
    (hfour : jacobiSym (4 : ℤ) p = 1) (hc : jacobiSym (c : ℤ) p = 1)
    (hq : jacobiSym (q : ℤ) p = -1) :
    jacobiSym ((((p - c * q) / 4 : ℕ)) : ℤ) p = -1 := by
  have hpo : Odd p := Nat.odd_iff.mpr (by omega)
  have he : 4 * ((p - c * q) / 4) = p - c * q := Nat.mul_div_cancel' hd
  have hmod : (-(c : ℤ) * (q : ℤ)) ≡ ((p - c * q : ℕ) : ℤ) [ZMOD (p : ℤ)] := by
    apply Int.modEq_iff_dvd.mpr
    refine ⟨1, ?_⟩
    rw [Nat.cast_sub hcq.le, Nat.cast_mul]
    ring
  have hchar : jacobiSym ((p - c * q : ℕ) : ℤ) p = -1 := by
    rw [← jacobiSym.mod_left' hmod, neg_mul, jacobiSym.neg _ hpo,
      ZMod.χ₄_nat_eq_if_mod_four, hp, jacobiSym.mul_left, hc, hq]
    simp [Nat.odd_iff.mp hpo]
  rw [← he, Nat.cast_mul] at hchar
  simpa only [show ((4 : ℕ) : ℤ) = 4 from rfl, jacobiSym.mul_left, hfour, one_mul] using hchar

/-- Two distinct alternative coefficient primes are obtained by factoring
`(p - c*q)/4` and `(p - (c+4)*q)/4`, starting with a least nonresidue prime.
This does not assert that either coefficient has the required short divisor. -/
theorem three_adaptive_nonresidue_coefficients {p : ℕ} (hp : p.Prime) (hp840 : p % 840 = 1)
    (hp49 : 49 < p) :
    ∃ q c b d : ℕ, q.Prime ∧ q*q < p ∧ 4*q < p ∧ jacobiSym (q : ℤ) p = -1 ∧
      (c = 1 ∨ c = 3) ∧ b.Prime ∧ d.Prime ∧ q < b ∧ q < d ∧ b ≠ d ∧
      4*b < p ∧ 4*d < p ∧ b ∣ (p - c*q)/4 ∧ d ∣ (p - (c+4)*q)/4 ∧
      jacobiSym (p : ℤ) b = -1 ∧ jacobiSym (p : ℤ) d = -1 := by
  obtain ⟨q, hq, hqo, hq4, hqq, hqχ, hmin⟩ :=
    exists_small_prime_nonresidue_minimal hp (by omega) (by omega)
  obtain ⟨h2, h3, h5, h7⟩ := jacobi_small_residues_one_mod_840 hp840
  have h4 : jacobiSym (4 : ℤ) p = 1 := by
    rw [show (4 : ℤ) = 2 * 2 by decide, jacobiSym.mul_left, h2, one_mul]
  have h7p : 7 * q < p := by
    by_cases ht : 7 ≤ q
    · exact (Nat.mul_le_mul_right q ht).trans_lt hqq
    · omega
  let c := q % 4
  have hco : c = 1 ∨ c = 3 := Nat.odd_mod_four_iff.mp (Nat.odd_iff.mp hqo)
  have hcm : (c * q) % 4 = 1 := by
    rw [Nat.mul_mod, show q % 4 = c from rfl]
    rcases hco with h | h <;> rw [h] <;> decide
  have hdm : ((c+4) * q) % 4 = 1 := by
    rw [Nat.add_mul, Nat.add_mul_mod_self_left]
    exact hcm
  have hC : jacobiSym (c : ℤ) p = 1 := by
    rcases hco with h | h
    · rw [h]; exact jacobiSym.one_left p
    · exact h ▸ h3
  have hD : jacobiSym ((c+4 : ℕ) : ℤ) p = 1 := by
    rcases hco with h | h
    · rw [h]; exact h5
    · rw [h]; exact h7
  have hltD : (c+4)*q < p :=
    (Nat.mul_le_mul_right q (by omega : c+4 ≤ 7)).trans_lt h7p
  have hltC : c*q < p := (Nat.mul_le_mul_right q (by omega : c ≤ c+4)).trans_lt hltD
  have hb4 : 4 ∣ p-c*q := by omega
  have hd4 : 4 ∣ p-(c+4)*q := by omega
  obtain ⟨b, hb, hbdiv, hbχ⟩ := neg_jacobi_numerator_has_prime_factor hp.one_lt
    (shifted_quotient_nonresidue (by omega) hltC hb4 h4 hC hqχ)
  obtain ⟨d, hd, hddiv, hdχ⟩ := neg_jacobi_numerator_has_prime_factor hp.one_lt
    (shifted_quotient_nonresidue (by omega) hltD hd4 h4 hD hqχ)
  have hB : b ∣ p-c*q := hbdiv.trans ⟨4, by rw [Nat.mul_comm _ 4, Nat.mul_div_cancel' hb4]⟩
  have hE : d ∣ p-(c+4)*q := hddiv.trans ⟨4, by rw [Nat.mul_comm _ 4, Nat.mul_div_cancel' hd4]⟩
  have hqnp : ¬ q ∣ p := fun h =>
    (show q ≠ p by omega) ((Nat.prime_dvd_prime_iff_eq hq hp).mp h)
  have hne (i : ℕ) (hi : i*q ≤ p) (hqd : q ∣ p-i*q) : False := by
    have h := hqd.add (Nat.dvd_mul_left q i)
    exact hqnp (by simpa only [Nat.sub_add_cancel hi] using h)
  have hqb : q < b := by
    have hle := hmin b hbχ
    exact lt_of_le_of_ne hle (fun he => hne c hltC.le (he ▸ hB))
  have hqd : q < d := by
    have hle := hmin d hdχ
    exact lt_of_le_of_ne hle (fun he => hne (c+4) hltD.le (he ▸ hE))
  have hbd : b ≠ d := by
    intro he
    have hdiff : b ∣ 4 * q := by
      have hx : p-c*q = (p-(c+4)*q) + 4*q := by
        rw [Nat.add_mul] at hltD ⊢
        omega
      have hh : b ∣ p-(c+4)*q := he.symm ▸ hE
      have hn := Nat.dvd_sub hB hh
      have hs : (p-c*q) - (p-(c+4)*q) = 4*q := by omega
      rwa [hs] at hn
    rcases hb.dvd_mul.mp hdiff with h | h
    · have hq2 := hq.two_le
      have hb2 : b = 2 := (Nat.prime_dvd_prime_iff_eq hb Nat.prime_two).mp
        ((hb.dvd_mul.mp (show b ∣ 2*2 from h)).elim id id)
      omega
    · exact (not_le_of_gt hqb) (Nat.le_of_dvd hq.pos h)
  have hbo := hb.odd_of_ne_two (by have := hq.two_le; omega)
  have hdo := hd.odd_of_ne_two (by have := hq.two_le; omega)
  have hBsize := Nat.le_of_dvd (show 0 < (p-c*q)/4 by omega) hbdiv
  have hDsize := Nat.le_of_dvd (show 0 < (p-(c+4)*q)/4 by omega) hddiv
  have hc0 : 0 < c*q := Nat.mul_pos (by omega) hq.pos
  have hd0 : 0 < (c+4)*q := Nat.mul_pos (by omega) hq.pos
  exact ⟨q, c, b, d, hq, hqq, hq4, hqχ, hco, hb, hd, hqb, hqd, hbd, by omega, by omega,
    hbdiv, hddiv, (jacobiSym.quadratic_reciprocity_one_mod_four (by omega) hbo).trans hbχ,
    (jacobiSym.quadratic_reciprocity_one_mod_four (by omega) hdo).trans hdχ⟩

/-- Extract an unconditional short offset with nonresidue character by scaling
the least nonresidue by a power of two. This forces `r = 7 (mod 8)`. -/
theorem exists_dyadic_nonresidue_offset {p : ℕ} (hp : p.Prime)
    (hp8 : p % 8 = 1) (hp3 : p % 3 = 1) :
    ∃ q k r : ℕ, q.Prime ∧ 0 < k ∧ 0 < r ∧ r < p ∧ r % 8 = 7 ∧
      4 * (2 ^ k * q) = p + r ∧ jacobiSym (q : ℤ) r = -1 ∧
      jacobiSym (p : ℤ) r = -1 := by
  classical
  obtain ⟨q, hq, hqo, hqp, hchar⟩ := exists_small_prime_nonresidue hp hp8 hp3
  have hP : ∃ k : ℕ, p < 4 * (2 ^ k * q) := by
    refine ⟨p, (Nat.lt_two_pow_self (n := p)).trans_le ?_⟩
    have h1 := Nat.mul_le_mul_left (2 ^ p) (show 1 ≤ q from hq.pos)
    have h2 := Nat.mul_le_mul_right (2 ^ p * q) (show 1 ≤ 4 by decide)
    simpa using (by simpa using h1 : 2 ^ p ≤ 2 ^ p * q).trans (by simpa using h2)
  let k := Nat.find hP
  have hk : p < 4 * (2 ^ k * q) := Nat.find_spec hP
  have hk0 : 0 < k := by
    apply Classical.byContradiction
    intro h
    have he : k = 0 := Nat.eq_zero_of_not_pos h
    simp [he] at hk
    omega
  have hprev : 4 * (2 ^ (k - 1) * q) ≤ p :=
    Nat.le_of_not_gt (Nat.find_min hP (show k - 1 < k by omega))
  have hscale : 2 ^ k = 2 * 2 ^ (k - 1) := by
    conv_lhs => rw [show k = k - 1 + 1 by omega]
    rw [pow_succ']
  have h4le : 4 * (2 ^ k * q) ≤ 2 * p := by
    rw [hscale]
    calc
      4 * (2 * 2 ^ (k - 1) * q) = 2 * (4 * (2 ^ (k - 1) * q)) := by ring
      _ ≤ 2 * p := Nat.mul_le_mul_left _ hprev
  let r := 4 * (2 ^ k * q) - p
  have hx : 4 * (2 ^ k * q) = p + r := by dsimp [r]; omega
  have hr0 : 0 < r := by dsimp [r]; omega
  have hrp : r < p := by omega
  have hr8 : r % 8 = 7 := by
    have h8 : 4 * (2 ^ k * q) = 8 * (2 ^ (k - 1) * q) := by rw [hscale]; ring
    omega
  have hr4 : r % 4 = 3 := by omega
  have hqr : jacobiSym (q : ℤ) r = -1 := by
    rw [jacobi_cofactor_transport hp8 hr4 hx hq.pos (Nat.dvd_mul_left q (2 ^ k))]
    exact (jacobiSym.quadratic_reciprocity_one_mod_four (a := p) (b := q)
      (by omega) hqo).trans hchar
  have hpr : jacobiSym (p : ℤ) r = -1 := by
    have hmod : (p : ℤ) ≡ 4 * (2 ^ k * (q : ℤ)) [ZMOD (r : ℤ)] := by
      apply Int.modEq_iff_dvd.mpr
      refine ⟨1, ?_⟩
      have hx' : 4 * (2 ^ k * (q : ℤ)) = (p : ℤ) + r := by exact_mod_cast hx
      omega
    have htwo : jacobiSym 2 r = 1 := by
      rw [jacobiSym.at_two (Nat.odd_iff.mpr (by omega : r % 2 = 1)),
        ZMod.χ₈_nat_eq_if_mod_eight, hr8]
      simp [show r % 2 = 1 by omega]
    have hfour : jacobiSym 4 r = 1 := by
      rw [show (4 : ℤ) = 2 * 2 by decide, jacobiSym.mul_left, htwo, one_mul]
    rw [jacobiSym.mod_left' hmod, jacobiSym.mul_left, jacobiSym.mul_left,
      jacobiSym.pow_left, hfour, htwo, hqr, one_pow, one_mul, one_mul]
  exact ⟨q, k, r, hq, hk0, hr0, hrp, hr8, hx, hqr, hpr⟩

/-- With one odd prime factor and the indicated signs, a weighted pair
uses the odd prime on both sides or on neither. Cancel it and the common
power of two to obtain the exact one-exponent test. -/
theorem dyadic_nonresidue_weighted_iff {p r q k : ℕ} (hq : q.Prime)
    (hr : r % 8 = 7) (hc : r.Coprime (2 ^ k * q))
    (hpr : jacobiSym (p : ℤ) r = -1) (hqr : jacobiSym (q : ℤ) r = -1) :
    (∃ e f : ℕ, e ∣ 2 ^ k * q ∧ f ∣ 2 ^ k * q ∧ r ∣ p * e + f) ↔
    (∃ j ≤ k, r ∣ p + 2 ^ j ∨ r ∣ p * 2 ^ j + 1) := by
  have hro : Odd r := Nat.odd_iff.mpr (by omega)
  have htwo : jacobiSym 2 r = 1 := by
    rw [jacobiSym.at_two hro, ZMod.χ₈_nat_eq_if_mod_eight, hr]
    simp [show r % 2 = 1 by omega]
  have hneg : jacobiSym (-1) r = -1 := by
    rw [jacobiSym.at_neg_one hro, ZMod.χ₄_nat_eq_if_mod_four, show r % 4 = 3 by omega]
    simp [show r % 2 = 1 by omega]
  have dec {d : ℕ} (hd : d ∣ 2 ^ k * q) :
      ∃ i ≤ k, ∃ a, a ∣ q ∧ d = 2 ^ i * a := by
    obtain ⟨s, a, hs, ha, rfl⟩ := exists_dvd_and_dvd_of_dvd_mul hd
    obtain ⟨i, hi, rfl⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hs
    exact ⟨i, hi, a, ha, rfl⟩
  have hsign (i a : ℕ) : jacobiSym ((2 ^ i * a : ℕ) : ℤ) r = jacobiSym (a : ℤ) r := by
    rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, jacobiSym.mul_left, jacobiSym.pow_left,
      htwo, one_pow, one_mul]
  constructor
  · rintro ⟨e, f, he, hf, h⟩
    have hχ : jacobiSym (f : ℤ) r = jacobiSym (e : ℤ) r := by
      obtain ⟨t, ht⟩ := h
      have hm : (-(1 : ℤ) * ((p : ℤ) * (e : ℤ))) ≡ (f : ℤ) [ZMOD (r : ℤ)] := by
        apply Int.modEq_iff_dvd.mpr
        refine ⟨(t : ℤ), ?_⟩
        have htz : (p : ℤ) * (e : ℤ) + (f : ℤ) = (r : ℤ) * (t : ℤ) := by exact_mod_cast ht
        linarith
      have heq := jacobiSym.mod_left' hm
      rw [jacobiSym.mul_left, jacobiSym.mul_left, hneg, hpr] at heq
      simpa using heq.symm
    obtain ⟨i, hi, a, ha, rfl⟩ := dec he
    obtain ⟨j, hj, b, hb, rfl⟩ := dec hf
    rw [hsign, hsign] at hχ
    have hab : a = b := by
      rcases (Nat.dvd_prime hq).mp ha with rfl | rfl <;>
        rcases (Nat.dvd_prime hq).mp hb with rfl | rfl
      · rfl
      · norm_num [hqr, jacobiSym.one_left] at hχ
      · norm_num [hqr, jacobiSym.one_left] at hχ
      · rfl
    subst b
    have hca := hc.of_dvd_right (ha.trans (Nat.dvd_mul_left q (2 ^ k)))
    have hd : r ∣ p * 2 ^ i + 2 ^ j := by
      apply hca.dvd_of_dvd_mul_left
      convert h using 1
      ring
    rcases le_total i j with hij | hji
    · have hc2 := hc.of_dvd_right ((pow_dvd_pow 2 hij).trans
        ((pow_dvd_pow 2 hj).trans (Nat.dvd_mul_right (2 ^ k) q)))
      refine ⟨j - i, by omega, Or.inl (hc2.dvd_of_dvd_mul_left ?_)⟩
      have ep : 2 ^ i * 2 ^ (j - i) = 2 ^ j := by rw [← pow_add, Nat.add_sub_of_le hij]
      convert hd using 1
      rw [mul_add, ep]
      ring
    · have hc2 := hc.of_dvd_right ((pow_dvd_pow 2 hji).trans
        ((pow_dvd_pow 2 hi).trans (Nat.dvd_mul_right (2 ^ k) q)))
      refine ⟨i - j, by omega, Or.inr (hc2.dvd_of_dvd_mul_left ?_)⟩
      have ep : 2 ^ j * 2 ^ (i - j) = 2 ^ i := by rw [← pow_add, Nat.add_sub_of_le hji]
      convert hd using 1
      rw [mul_add, mul_one, ← mul_left_comm p, ep]
  · rintro ⟨j, hj, h | h⟩
    all_goals
      have hd := (pow_dvd_pow 2 hj).trans (Nat.dvd_mul_right (2 ^ k) q)
    · exact ⟨1, 2 ^ j, one_dvd _, hd, by simpa using h⟩
    · exact ⟨2 ^ j, 1, hd, one_dvd _, h⟩

/-- A dyadic weighted pair with nonresidue odd part always falls into a
previously excluded rigid family. In the shift case the witness is the
complementary factor of `r` in `p + 2^j`, not `r` itself. -/
theorem rigidPrime_no_dyadic_nonresidue_weighted {p r q k : ℕ} (hp : RigidPrime p)
    (hq : q.Prime) (hr : r % 8 = 7) (hc : r.Coprime (2 ^ k * q))
    (hx : 4 * (2 ^ k * q) = p + r)
    (hpr : jacobiSym (p : ℤ) r = -1) (hqr : jacobiSym (q : ℤ) r = -1) :
    ¬ ∃ e f : ℕ, e ∣ 2 ^ k * q ∧ f ∣ 2 ^ k * q ∧ r ∣ p * e + f := by
  intro hw
  rcases hp with ⟨hp, _, hhard, hshift, hed1, huk⟩
  have hp4 : p % 4 = 1 := by rcases hhard with h | h | h | h | h | h <;> omega
  have hr4 : r % 4 = 3 := by omega
  have hx' : (p + r) / 4 = 2 ^ k * q := by omega
  obtain ⟨j, hj, h | h⟩ := (dyadic_nonresidue_weighted_iff hq hr hc hpr hqr).mp hw
  · by_cases hj0 : j = 0
    · subst j
      exact hed1 r p hr4 (Nat.dvd_mul_right p _) (by simpa using h)
    obtain ⟨t, ht⟩ := h
    by_cases hj1 : j = 1
    · subst j
      have ht' : p + 2 = t * r := by simpa [mul_comm] using ht
      have ht0 : 0 < t := by
        apply Nat.pos_of_ne_zero
        intro e
        simp [e] at ht'
      have htm : t % 4 = 1 := by
        have hm := congrArg (fun n : ℕ => n % 4) ht'
        change (p + 2) % 4 = (t * r) % 4 at hm
        rw [Nat.mul_mod t r 4, hr4] at hm
        omega
      have hquot : (p + 2) / t = r := by rw [ht', Nat.mul_div_cancel_left _ ht0]
      refine huk 2 t (by decide) ht0 ⟨r, ht'⟩ (by omega) (by rw [hquot, hr4]) ?_
      rw [hquot]
      exact Nat.mod_eq_zero_of_dvd (Dvd.dvd.mul_left (Nat.dvd_of_mod_eq_zero
        (show (r + 1) % 8 = 0 by omega)) t)
    · have ha : 4 * 2 ^ (j - 2) = 2 ^ j := by
        rw [show (4 : ℕ) = 2 ^ 2 by decide, ← pow_add, Nat.add_sub_of_le (by omega : 2 ≤ j)]
      have hjx : 2 ^ j ∣ 2 ^ k * q :=
        (pow_dvd_pow 2 hj).trans (Nat.dvd_mul_right (2 ^ k) q)
      have hpadd : 2 ^ j ∣ p + r := by
        rw [← hx]
        exact Dvd.dvd.mul_left hjx 4
      have hre : r * (t + 1) = (p + r) + 2 ^ j := by rw [mul_add, ← ht, mul_one]; omega
      have hdiv : 2 ^ j ∣ t + 1 := (hc.of_dvd_right hjx).symm.dvd_of_dvd_mul_left
        (hre ▸ Nat.dvd_add hpadd (dvd_refl (2 ^ j)))
      apply hshift (2 ^ (j - 2)) t (by positivity)
      · rw [ha]
        exact ⟨r, ht.trans (mul_comm r t)⟩
      · rw [ha]
        exact mod_eq_sub_one_of_succ_mod_eq_zero (by positivity) (Nat.mod_eq_zero_of_dvd hdiv)
  · apply hed1 r (p * 2 ^ j) hr4 _ h
    rw [hx']
    exact Nat.mul_dvd_mul (dvd_refl p)
      ((pow_dvd_pow 2 hj).trans (Nat.dvd_mul_right (2 ^ k) q))

private theorem square_symbol_one {s n r : ℕ} (hs : n = s ^ 2) (hc : n.Coprime r) :
    jacobiSym (n : ℤ) r = 1 := by
  have hsn : s ∣ n := ⟨s, by rw [hs, pow_two]⟩
  have hsr : s.Coprime r := hc.of_dvd_left hsn
  have hgr : (s : ℤ).gcd (r : ℤ) = 1 := by
    rw [Int.gcd_natCast_natCast]
    exact hsr.gcd_eq_one
  rw [hs, Nat.cast_pow]
  exact jacobiSym.sq_one' hgr

/-- A square cannot admit a primitive pair with a coprime first denominator.
This is an obstruction to a construction, not to ES for composite inputs. -/
theorem odd_square_no_primitive_pair {s n r x a u v : ℕ}
    (hs : n = s ^ 2) (hn : n % 8 = 1) (hr : r % 4 = 3)
    (hx : 4 * x = n + r) (hfor : x = a * u * v)
    (ha : 0 < a) (hc : r.Coprime n) (hcx : r.Coprime x) :
    ¬ (r ∣ u + v ∨ r ∣ n * u + v) := by
  have hro : Odd r := Nat.odd_iff.mpr (by omega)
  have hjN := square_symbol_one hs hc.symm
  have hax : a ∣ x := ⟨u * v, by rw [hfor]; ring⟩
  have hca : n.Coprime a := by
    apply Nat.coprime_of_dvd
    intro q hq hqn hqa
    have hqx := hqa.trans hax
    have hqr : q ∣ r := (Nat.dvd_add_iff_right hqn).mpr (hx ▸ Dvd.dvd.mul_left hqx 4)
    exact (hq.coprime_iff_not_dvd.mp (hc.of_dvd_left hqr)) hqn
  have hjA := (jacobi_cofactor_transport hn hr hx ha hax).trans (square_symbol_one hs hca)
  have hr2 : r % 2 = 1 := by omega
  have h2r : (2 : ℕ).Coprime r :=
    Nat.prime_two.coprime_iff_not_dvd.mpr (fun h => by
      have hz := Nat.dvd_iff_mod_eq_zero.mp h
      omega)
  have hj4 : jacobiSym 4 r = 1 := square_symbol_one (s := 2) (by rfl) (h2r.pow_left 2)
  have hjX : jacobiSym (x : ℤ) r = 1 := by
    have hrmod : (4 * (x : ℤ)) ≡ (n : ℤ) [ZMOD (r : ℤ)] := by
      have hx' : 4 * (x : ℤ) = (n : ℤ) + r := by exact_mod_cast hx
      rw [hx']; exact Int.add_modEq_right
    have hj := (jacobiSym.mod_left' hrmod).trans hjN
    rwa [jacobiSym.mul_left, hj4, one_mul] at hj
  have hux : u ∣ x := ⟨a * v, by rw [hfor]; ring⟩
  have hju : jacobiSym (u : ℤ) r ^ 2 = 1 := by
    apply jacobiSym.sq_one
    rw [Int.gcd_natCast_natCast]
    exact (hcx.of_dvd_right hux).symm.gcd_eq_one
  have hprod : jacobiSym (u : ℤ) r * jacobiSym (v : ℤ) r = 1 := by
    rw [hfor, Nat.cast_mul, Nat.cast_mul, jacobiSym.mul_left, jacobiSym.mul_left, hjA, one_mul] at hjX
    exact hjX
  have hneg {w : ℕ} (hd : r ∣ w + v) :
      jacobiSym (v : ℤ) r = -jacobiSym (w : ℤ) r := by
    obtain ⟨k, hk⟩ := hd
    have hm : (v : ℤ) ≡ -(w : ℤ) [ZMOD (r : ℤ)] := by
      apply Int.modEq_iff_dvd.mpr
      have hk' : (w : ℤ) + v = (r : ℤ) * k := by exact_mod_cast hk
      exact ⟨-(k : ℤ), by linear_combination -hk'⟩
    rw [jacobiSym.mod_left' hm, jacobiSym.neg _ hro,
      ZMod.χ₄_nat_eq_if_mod_four, hr2, hr]
    simp
  intro h
  rcases h with h | h
  · rw [hneg h] at hprod
    nlinarith only [hprod, hju]
  · have hv := hneg h
    rw [Nat.cast_mul, jacobiSym.mul_left, hjN, one_mul] at hv
    rw [hv] at hprod
    nlinarith only [hprod, hju]

/-- No coprime-offset primitive witness exists for an odd square. The
coprimality with `x` follows from `4*x = n+r`, and a square is `1 mod 8`. -/
theorem odd_square_coprime_offset_obstruction {s r x a u v : ℕ}
    (hs : Odd s) (hr : r % 4 = 3) (hx : 4 * x = s ^ 2 + r)
    (hfor : x = a * u * v) (ha : 0 < a) (hc : r.Coprime (s ^ 2)) :
    ¬ (r ∣ u + v ∨ r ∣ s ^ 2 * u + v) := by
  have hs2 : s % 2 = 1 := Nat.odd_iff.mp hs
  have hmod : s ^ 2 % 8 = 1 := by
    rw [pow_two, Nat.mul_mod]
    have hm := Nat.mod_lt s (show 0 < 8 by decide)
    have he : (s % 8) % 2 = 1 := by omega
    generalize s % 8 = b at hm he ⊢
    interval_cases b <;> omega
  have hcx : r.Coprime x := by
    apply Nat.coprime_of_dvd
    intro q hq hqr hqx
    have hqn : q ∣ s ^ 2 := (Nat.dvd_add_iff_left hqr).mpr (hx ▸ Dvd.dvd.mul_left hqx 4)
    exact (hq.coprime_iff_not_dvd.mp (hc.of_dvd_left hqr)) hqn
  exact odd_square_no_primitive_pair rfl hmod hr hx hfor ha hc hcx

/-- Every `1 mod M` class contains arbitrarily large squares at which the
coprime-offset primitive construction fails. -/
theorem square_obstructions_in_one_mod (M N : ℕ) (hM : 0 < M) :
    ∃ n : ℕ, N < n ∧ n ≡ 1 [MOD M] ∧
      ¬ ∃ r x a u v : ℕ, r % 4 = 3 ∧ 4 * x = n + r ∧ x = a * u * v ∧
        0 < a ∧ r.Coprime n ∧ (r ∣ u + v ∨ r ∣ n * u + v) := by
  let s := 2 * M * (N + 1) + 1
  have hsm : s ≡ 1 [MOD M] := by
    have hd : M ∣ 2 * M * (N + 1) := ⟨2 * (N + 1), by ring⟩
    simpa [s] using hd.modEq_zero_nat.add_right 1
  have hso : Odd s := ⟨M * (N + 1), by dsimp [s]; ring⟩
  have hNs : N < s := by
    have hh := Nat.mul_le_mul_right (N + 1) (show 1 ≤ 2 * M by omega)
    rw [one_mul] at hh
    dsimp [s]; omega
  have hss : s ≤ s ^ 2 := by
    have h := Nat.mul_le_mul_left s (show 1 ≤ s by omega)
    simpa [pow_two] using h
  refine ⟨s ^ 2, hNs.trans_le hss, by simpa using hsm.pow 2, ?_⟩
  rintro ⟨r, x, a, u, v, hr, hx, hfor, ha, hc, hw⟩
  exact odd_square_coprime_offset_obstruction hso hr hx hfor ha hc hw

/-- A two-parameter divisor criterion. The first branch searches divisors of
`p*t+u`; the second searches divisors of `4*a*u^2+1`. See arXiv:2608.24035v2
for the first criterion and its use in sieving. -/
def DualDivisorWitness (p : ℕ) : Prop :=
  (∃ t u d : ℕ, 0 < t ∧ 0 < u ∧ d ∣ p * t + u ∧
    d % (4 * t * u) = 4 * t * u - 1) ∨
  (∃ a u r : ℕ, 0 < a ∧ 0 < u ∧ 0 < r ∧ r ∣ 4 * a * u ^ 2 + 1 ∧ 4 * a * u ∣ p + r)

private theorem divisor_of_unweighted {p a u v t : ℕ} (ha : 0 < a) (hu : 0 < u)
    (ht : 0 < t) (h : (4 * a * u * t - 1) * v = p * t + u) :
    ∃ d : ℕ, d ∣ p * t + u ∧ d % (4 * t * u) = 4 * t * u - 1 := by
  have hm : 0 < 4 * t * u := by positivity
  let d := 4 * a * u * t - 1
  have hmod : d % (4 * t * u) = 4 * t * u - 1 := by
    have hlt : 4 * t * u - 1 < 4 * t * u := by omega
    have he : d = (4 * t * u - 1) + 4 * t * u * (a - 1) := by
      have hprev : a - 1 + 1 = a := by omega
      have hsum : 4 * t * u * (a - 1) + 4 * t * u = 4 * a * u * t := by
        calc
          _ = 4 * t * u * (a - 1 + 1) := by ring
          _ = _ := by rw [hprev]; ring
      dsimp [d]; omega
    rw [he, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt]
  exact ⟨d, ⟨v, h.symm⟩, hmod⟩

private theorem unweighted_of_divisor {p t u d : ℕ} (ht : 0 < t) (hu : 0 < u)
    (hd : d ∣ p * t + u) (hm : d % (4 * t * u) = 4 * t * u - 1) :
    ∃ a v : ℕ, 0 < a ∧ 0 < v ∧ (4 * a * u * t - 1) * v = p * t + u := by
  obtain ⟨v, hv⟩ := hd
  let a := d / (4 * t * u) + 1
  have hap : 0 < a := Nat.zero_lt_succ _
  have hvp : 0 < v := Nat.pos_of_ne_zero (fun hz => by rw [hz, mul_zero] at hv; omega)
  have hd' := Nat.mod_add_div d (4 * t * u)
  rw [hm] at hd'
  have hmt : 0 < 4 * t * u := by positivity
  have he : 4 * a * u * t =
      4 * t * u * (d / (4 * t * u)) + 4 * t * u := by dsimp [a]; ring
  refine ⟨a, v, hap, hvp, ?_⟩
  have hD : 4 * a * u * t - 1 = d := by omega
  rw [hD, hv]

theorem ES_iff_dual_divisor {p : ℕ} (hp : p.Prime) (hp4 : p % 4 = 1) :
    ES p ↔ DualDivisorWitness p := by
  rw [ES_iff_factor_template hp hp4]
  constructor
  · rintro ⟨a, u, v, t, ha, hu, hv, ht, hw | hw⟩
    · obtain ⟨d, hd, hm⟩ := divisor_of_unweighted ha hu ht hw
      exact Or.inl ⟨t, u, d, ht, hu, hd, hm⟩
    · have hD := weighted_template_prime_dvd hp ha hu ht hw
      obtain ⟨s, hs⟩ := hD
      have hDpos : 0 < 4 * a * u * t - 1 := by
        have := template_denominator_gt ha hu ht
        omega
      have hs' : 4 * a * u * t = p * s + 1 := by omega
      have hsv : s * v = t + u := Nat.eq_of_mul_eq_mul_left hp.pos (by rw [hs] at hw; linear_combination hw)
      let r := 4 * a * u * v - p
      have hpv : p < 4 * a * u * v := by
        apply Nat.lt_of_mul_lt_mul_right (a := s)
        have h : (4 * a * u * v) * s = p * s + (4 * a * u ^ 2 + 1) := by
          calc
            _ = (4 * a * u) * (s * v) := by ring
            _ = _ := by rw [hsv]; linear_combination hs'
        omega
      have hrpos : 0 < r := by dsimp [r]; omega
      have hr : p + r = 4 * a * u * v := by dsimp [r]; omega
      have hrs : r * s = 4 * a * u ^ 2 + 1 := by
        have h : (p + r) * s = p * s + (4 * a * u ^ 2 + 1) := by
          calc
            _ = (4 * a * u) * (s * v) := by rw [hr]; ring
            _ = _ := by rw [hsv]; linear_combination hs'
        rw [Nat.add_mul] at h
        omega
      exact Or.inr ⟨a, u, r, ha, hu, hrpos, ⟨s, hrs.symm⟩, ⟨v, hr⟩⟩
  · rintro (⟨t, u, d, ht, hu, hd, hm⟩ | ⟨a, u, r, ha, hu, hr, hd, hpv⟩)
    · obtain ⟨a, v, ha, hv, hn⟩ := unweighted_of_divisor ht hu hd hm
      exact ⟨a, u, v, t, ha, hu, hv, ht, Or.inl hn⟩
    · obtain ⟨s, hs⟩ := hd
      obtain ⟨v, hv⟩ := hpv
      have hvp : 0 < v := Nat.pos_of_ne_zero (fun hz => by rw [hz, mul_zero] at hv; omega)
      have hx : (4 * a * u) * (s * v) = p * s + (4 * a * u ^ 2 + 1) := by
        calc
          _ = (p + r) * s := by rw [hv]; ring
          _ = _ := by rw [Nat.add_mul, ← hs]
      have hsu : u < s * v := by
        apply Nat.lt_of_mul_lt_mul_left (a := 4 * a * u)
        have hh : (4 * a * u) * u = 4 * a * u ^ 2 := by ring
        omega
      let t := s * v - u
      have ht : 0 < t := by dsimp [t]; omega
      have htu : t + u = s * v := by dsimp [t]; omega
      have hD : 4 * a * u * t = p * s + 1 := by
        rw [← htu, Nat.mul_add] at hx
        have hh : 4 * a * u * u = 4 * a * u ^ 2 := by ring
        omega
      refine ⟨a, u, v, t, ha, hu, hvp, ht, Or.inr ?_⟩
      rw [hD, Nat.add_sub_cancel, htu]
      ring

private def unweightedT1Check409 (u : ℕ) : Bool :=
  scanPositive (fun a => (409 + u) % (4 * a * u - 1) == 0) ((410 + u) / (4 * u))

set_option maxRecDepth 4096 in
private theorem unweightedT1Check409_none : scanPositive unweightedT1Check409 136 = false := by
  rfl

/-- The `t=1` slice misses `409` even when both remaining parameters are
unbounded; `t=2` covers it. This is the first example in Proposition 3.8
of arXiv:2608.24035v2, here checked in the kernel. -/
theorem modulator_two_needed_for_409 :
    (¬ ∃ a u v : ℕ, 0 < a ∧ 0 < u ∧ 0 < v ∧ (4 * a * u - 1) * v = 409 + u) ∧
      DualDivisorWitness 409 := by
  refine ⟨?_, Or.inl ⟨2, 1, 7, by decide, by decide, by decide, by decide⟩⟩
  rintro ⟨a, u, v, ha, hu, hv, hw⟩
  have hle : 4 * a * u - 1 ≤ 409 + u := by
    have h := Nat.mul_le_mul_left (4 * a * u - 1) (show 1 ≤ v by omega)
    simpa only [mul_one, hw] using h
  have hau := Nat.mul_le_mul_right u (show 4 ≤ 4 * a by omega)
  have huB : u ≤ 136 := by omega
  have haB : a ≤ (410 + u) / (4 * u) :=
    (Nat.le_div_iff_mul_le (by omega)).mpr (by
      have he : a * (4 * u) = 4 * a * u := by ring
      omega)
  have hm : (409 + u) % (4 * a * u - 1) = 0 := Nat.dvd_iff_mod_eq_zero.mp ⟨v, hw.symm⟩
  have hhit : scanPositive unweightedT1Check409 136 = true := by
    apply scanPositive_of_hit hu huB
    unfold unweightedT1Check409
    apply scanPositive_of_hit ha haB
    simp [hm]
  rw [unweightedT1Check409_none] at hhit
  contradiction

/-- The ordered conjecture is equivalent to the dual divisor condition for all rigid primes. -/
theorem erdos_242_iff_rigid_dual_divisor :
    (∀ n : ℕ, 2 < n → ∃ x y z : ℕ, 1 ≤ x ∧ x < y ∧ y < z ∧
      (4 / n : ℚ) = 1 / x + 1 / y + 1 / z) ↔
      (∀ p : ℕ, RigidPrime p → DualDivisorWitness p) := by
  rw [erdos_242_iff_rigid]
  have h4 (p : ℕ) (hp : RigidPrime p) : p % 4 = 1 := by
    rcases hp.2.2.1 with hm | hm | hm | hm | hm | hm <;> omega
  exact ⟨fun h p hp => (ES_iff_dual_divisor hp.1 (h4 p hp)).mp (h p hp),
    fun h p hp => (ES_iff_dual_divisor hp.1 (h4 p hp)).mpr (h p hp)⟩

/-- After fixing `x`, both primitive branches use divisors of `x^2`.
The congruence for the weighted branch comes from `p*u+v+r*u = v*(4*d+1)`. -/
theorem offset_branches_iff_square_divisors {p r x : ℕ}
    (hx : 4 * x = p + r) (hx0 : 0 < x) (hc : r.Coprime x) :
    (∃ u v : ℕ, 0 < u ∧ 0 < v ∧ u.Coprime v ∧ u * v ∣ x ∧
      (r ∣ u + v ∨ r ∣ p * u + v)) ↔
    (∃ d : ℕ, 0 < d ∧ d ∣ x ^ 2 ∧ (r ∣ x + d ∨ r ∣ 4 * d + 1)) := by
  have translate {u v a d : ℕ} (hx' : x = a * u * v) (hd : d = a * u ^ 2) :
      (r ∣ u + v ∨ r ∣ p * u + v) ↔ (r ∣ x + d ∨ r ∣ 4 * d + 1) := by
    have hux : a * u ∣ x := ⟨v, hx'⟩
    have hvx : v ∣ x := ⟨a * u, by rw [hx']; ring⟩
    have he : x + d = (a * u) * (u + v) := by rw [hx', hd]; ring
    have hw : p * u + v + r * u = v * (4 * d + 1) := by
      rw [hd]
      have h4 : 4 * (a * u * v) = p + r := by rwa [← hx']
      calc
        _ = (p + r) * u + v := by ring
        _ = (4 * (a * u * v)) * u + v := by rw [h4]
        _ = _ := by ring
    have hplain : r ∣ x + d ↔ r ∣ u + v := by
      rw [he]
      exact (hc.of_dvd_right hux).dvd_mul_left
    have hweighted : r ∣ p * u + v ↔ r ∣ 4 * d + 1 := by
      have hh : r ∣ p * u + v ↔ r ∣ p * u + v + r * u :=
        Nat.dvd_add_iff_left (Nat.dvd_mul_right r u)
      rw [hh, hw]
      exact (hc.of_dvd_right hvx).dvd_mul_left
    rw [hplain, hweighted]
  constructor
  · rintro ⟨u, v, hu, hv, _, ⟨a, ha⟩, h⟩
    have ha0 : 0 < a := Nat.pos_of_ne_zero (fun hz => by rw [hz, mul_zero] at ha; omega)
    have hx' : x = a * u * v := by rw [ha]; ring
    have hd : a * u ^ 2 ∣ x ^ 2 := ⟨a * v ^ 2, by rw [hx']; ring⟩
    exact ⟨a * u ^ 2, by positivity, hd, (translate hx' rfl).mp h⟩
  · rintro ⟨d, hd, hsq, h⟩
    obtain ⟨u, v, a, hu, hv, _, huv, hx', hd'⟩ := square_divisor_normal_form hx0 hd hsq
    exact ⟨u, v, hu, hv, huv, ⟨a, by rw [hx']; ring⟩, (translate hx' hd').mpr h⟩

/-- **Same-offset equivalence without coprimality of the two divisors.**
For `0 < r < p`, `p` prime and `4*x = p + r`, the square-divisor witness
`∃ d > 0, d ∣ x^2, (r ∣ x+d ∨ r ∣ 4*d+1)` is equivalent to a pair of
divisors `e, f` of `x` satisfying the same congruence, with **no** coprimality
assumption on `e, f` and **no** primality assumption on `r`. The only
cancellation used is `r.Coprime x`, which follows from `p` prime and `r < p`.

The forward direction normalizes `d` as `a*u^2` and takes `e = u`, `f = v`.
For the reverse direction, `d = e * (x/f)`; then `x+d = (x/f)*(e+f)` and
`f*(4*d+1) = p*e+f+r*e`, so coprimality of `f` with `r` removes the factor.
This is a conditional equivalence at fixed `(p,r,x)`; it does **not** prove
the existence of such divisors or any unconditional Erdős–Straus statement. -/
theorem offset_branches_iff_x_divisors {p r x : ℕ}
    (hp : p.Prime) (hp4 : p % 4 = 1) (hr : 0 < r) (hrp : r < p)
    (hx : 4 * x = p + r) :
    (∃ d : ℕ, 0 < d ∧ d ∣ x ^ 2 ∧ (r ∣ x + d ∨ r ∣ 4 * d + 1)) ↔
    (∃ e f : ℕ, 0 < e ∧ 0 < f ∧ e ∣ x ∧ f ∣ x ∧
      (r ∣ e + f ∨ r ∣ p * e + f)) := by
  have hx0 : 0 < x := by
    have hp2 := hp.two_le
    omega
  have hcx : r.Coprime x :=
    (offset_coprime hp hp4 hr (by omega) hx).of_dvd_right (Nat.dvd_mul_left x p)
  constructor
  · rintro ⟨d, hd, hsq, hbranch⟩
    obtain ⟨u, v, hu, hv, _, hprod, hsum⟩ :=
      (offset_branches_iff_square_divisors hx hx0 hcx).mpr ⟨d, hd, hsq, hbranch⟩
    exact ⟨u, v, hu, hv, (Nat.dvd_mul_right u v).trans hprod,
      (Nat.dvd_mul_left v u).trans hprod, hsum⟩
  · rintro ⟨e, f, he0, hf0, he, hf, hsum | hsum⟩
    · let q := x / f
      have hfq : f * q = x := Nat.mul_div_cancel' hf
      have hq0 : 0 < q := by
        rcases Nat.eq_zero_or_pos q with hq | hq
        · rw [hq, mul_zero] at hfq
          omega
        · exact hq
      have hqx : q ∣ x := ⟨f, by rw [mul_comm, hfq]⟩
      have hdvd : e * q ∣ x ^ 2 := by
        rw [pow_two]
        exact Nat.mul_dvd_mul he hqx
      have hxd : x + e * q = q * (e + f) := by
        rw [← hfq]
        ring
      refine ⟨e * q, Nat.mul_pos he0 hq0, hdvd, Or.inl ?_⟩
      rw [hxd]
      exact Dvd.dvd.mul_left hsum q
    · let q := x / f
      have hfq : f * q = x := Nat.mul_div_cancel' hf
      have hq0 : 0 < q := by
        rcases Nat.eq_zero_or_pos q with hq | hq
        · rw [hq, mul_zero] at hfq
          omega
        · exact hq
      have hqx : q ∣ x := ⟨f, by rw [mul_comm, hfq]⟩
      have hdvd : e * q ∣ x ^ 2 := by
        rw [pow_two]
        exact Nat.mul_dvd_mul he hqx
      have hfr : r.Coprime f := hcx.of_dvd_right hf
      have hxq : 4 * (f * q) = p + r := by rw [hfq]; exact hx
      have hkey : f * (4 * (e * q) + 1) = (p * e + f) + r * e := by
        calc
          f * (4 * (e * q) + 1) = e * (4 * (f * q)) + f := by ring
          _ = e * (p + r) + f := by rw [hxq]
          _ = (p * e + f) + r * e := by ring
      have hdiv : r ∣ f * (4 * (e * q) + 1) := by
        rw [hkey]
        exact Nat.dvd_add hsum (Nat.dvd_mul_right r e)
      refine ⟨e * q, Nat.mul_pos he0 hq0, hdvd, Or.inr ?_⟩
      exact hfr.dvd_of_dvd_mul_left hdiv

/-- A complete short-offset test that never factors a product containing `p`. -/
theorem ES_iff_short_offset_branches {p : ℕ} (hp : p.Prime) (hp4 : p % 4 = 1) :
    ES p ↔ ∃ r x d : ℕ, 0 < r ∧ r < p ∧ 4 * x = p + r ∧
      0 < d ∧ d ∣ x ^ 2 ∧ (r ∣ x + d ∨ r ∣ 4 * d + 1) := by
  constructor
  · intro hs
    obtain ⟨r, x, d, hr, hb, hx, hd, hsq, hrd⟩ := (ES_iff_short_factor hp hp4).mp hs
    have hx0 : 0 < x := by omega
    have hN := Nat.mul_pos hp.pos hx0
    have hc := offset_coprime hp hp4 hr (by omega) hx
    obtain ⟨u, v, hu, hv, huv, hdiv, hsum⟩ :=
      primitive_pair_of_square_divisor hN hd hsq hc hrd
    obtain ⟨d', hd', hsq', hrd'⟩ :=
      (offset_branches_iff_square_divisors hx hx0 (hc.of_dvd_right (Nat.dvd_mul_left x p))).mp
        (primitive_pair_remove_prime hp hu hv huv hdiv hsum)
    exact ⟨r, x, d', hr, hb, hx, hd', hsq', hrd'⟩
  · rintro ⟨r, x, d, hr, hb, hx, hd, hsq, hrd⟩
    have hc := offset_coprime hp hp4 hr (by omega) hx
    obtain ⟨u, v, hu, hv, _, hprod, hsum | hsum⟩ :=
      (offset_branches_iff_square_divisors hx (by omega)
        (hc.of_dvd_right (Nat.dvd_mul_left x p))).mpr ⟨d, hd, hsq, hrd⟩
    all_goals
      have huX := (Nat.dvd_mul_right u v).trans hprod
      have hvX := (Nat.dvd_mul_left v u).trans hprod
    · exact es_divisor_pair p r x u v hp.pos hr hx hu hv
        (Dvd.dvd.mul_left huX p) (Dvd.dvd.mul_left hvX p) hsum
    · exact es_divisor_pair p r x (p * u) v hp.pos hr hx (Nat.mul_pos hp.pos hu) hv
        (Nat.mul_dvd_mul (dvd_refl p) huX) (Dvd.dvd.mul_left hvX p) hsum

/-- The full ED2 divisibility family, with all three parameters unbounded. -/
def ED2Witness (p : ℕ) : Prop :=
  ∃ a u t : ℕ, 0 < a ∧ 0 < u ∧ 0 < t ∧ (4 * a * u * t - 1) ∣ (p + 4 * a * u ^ 2)

theorem ES_of_ED2Witness {p : ℕ} (hp : 0 < p) (h : ED2Witness p) : ES p := by
  obtain ⟨a, u, t, ha, hu, ht, hd⟩ := h
  exact es_ed2_family p a t u hp ha ht hu (by simpa only [add_comm] using hd)

private theorem divisor_mod24_units {n d : ℕ} (hn : n % 24 = 1) (hd : d ∣ n) :
    d % 24 = 1 ∨ d % 24 = 5 ∨ d % 24 = 7 ∨ d % 24 = 11 ∨
    d % 24 = 13 ∨ d % 24 = 17 ∨ d % 24 = 19 ∨ d % 24 = 23 := by
  have hm : n ≡ 1 [MOD 24] := by unfold Nat.ModEq; simpa using hn
  have hc : n.Coprime 24 := by rw [Nat.coprime_iff_gcd_eq_one, hm.gcd_eq, Nat.gcd_one_left]
  have hdc := (hc.of_dvd_left hd).gcd_eq_one
  rw [← (Nat.mod_modEq d 24).gcd_eq] at hdc
  have hlt := Nat.mod_lt d (by decide : 0 < 24)
  generalize d % 24 = z at hlt hdc ⊢
  interval_cases z <;> norm_num at *

/-- At an exponent-two modulus, the product of two divisor residues is
again a divisor residue. An overlapping gcd disappears as a square. -/
private theorem divisor_mod24_mul {n d e : ℕ} (hn : n % 24 = 1)
    (hd : d ∣ n) (he : e ∣ n) :
    ∃ f : ℕ, f ∣ n ∧ (d * e) ≡ f [MOD 24] := by
  let g := Nat.gcd d e
  let l := Nat.lcm d e
  have hgn : g ∣ n := (Nat.gcd_dvd_left d e).trans hd
  have hgl : g ∣ l := (Nat.gcd_dvd_left d e).trans (Nat.dvd_lcm_left d e)
  obtain ⟨f, hf⟩ := hgl
  have hfn : f ∣ n :=
    (show f ∣ l from ⟨g, hf.trans (mul_comm _ _)⟩).trans (Nat.lcm_dvd hd he)
  have hg : g ^ 2 ≡ 1 [MOD 24] := by
    have hor := divisor_mod24_units hn hgn
    unfold Nat.ModEq
    rw [pow_two, Nat.mul_mod]
    rcases hor with h | h | h | h | h | h | h | h <;> rw [h]
  have hde : d * e = g ^ 2 * f := by
    calc
      _ = g * l := (Nat.gcd_mul_lcm d e).symm
      _ = _ := by rw [hf]; ring
  refine ⟨f, hfn, ?_⟩
  rw [hde]
  simpa only [one_mul] using hg.mul_right f

private theorem residue24_hyperplane (P : ℕ → Prop)
    (h : ∀ a b, P a → P b → P ((a * b) % 24)) (hn : ¬ P 23) :
    (¬ P 13 ∧ ¬ P 17 ∧ ¬ P 19) ∨ (¬ P 7 ∧ ¬ P 11 ∧ ¬ P 19) ∨
    (¬ P 5 ∧ ¬ P 11 ∧ ¬ P 17) ∨ (¬ P 5 ∧ ¬ P 7 ∧ ¬ P 13) := by
  have h1 : ¬ (P 5 ∧ P 19) := fun ⟨a,b⟩ => hn (h 5 19 a b)
  have h2 : ¬ (P 7 ∧ P 17) := fun ⟨a,b⟩ => hn (h 7 17 a b)
  have h3 : ¬ (P 11 ∧ P 13) := fun ⟨a,b⟩ => hn (h 11 13 a b)
  have h4 : P 5 → P 7 → P 11 := h 5 7
  have h7 : P 5 → P 11 → P 7 := h 5 11
  have h9 : P 7 → P 11 → P 5 := h 7 11
  have h11 : P 13 → P 17 → P 5 := h 13 17
  by_cases hP5 : P 5
  · by_cases hP7 : P 7
    · exact Or.inl ⟨fun a => h3 ⟨h4 hP5 hP7, a⟩,
        fun a => h2 ⟨hP7, a⟩, fun a => h1 ⟨hP5, a⟩⟩
    · exact Or.inr (Or.inl ⟨hP7, fun a => hP7 (h7 hP5 a), fun a => h1 ⟨hP5, a⟩⟩)
  · by_cases hP7 : P 7
    · exact Or.inr (Or.inr (Or.inl ⟨hP5, fun a => hP5 (h9 hP7 a), fun a => h2 ⟨hP7, a⟩⟩))
    · by_cases hP13 : P 13
      · exact Or.inr (Or.inr (Or.inl ⟨hP5, fun a => h3 ⟨a, hP13⟩, fun a => hP5 (h11 hP13 a)⟩))
      · exact Or.inr (Or.inr (Or.inr ⟨hP5, hP7, hP13⟩))

/-- All divisors live in one of the four index-two subgroups of the
unit residues modulo 24 that do not contain `-1`. -/
def DivisorResidues24Restricted (n : ℕ) : Prop :=
  (∀ d : ℕ, d ∣ n → d % 24 = 1 ∨ d % 24 = 5 ∨ d % 24 = 7 ∨ d % 24 = 11) ∨
  (∀ d : ℕ, d ∣ n → d % 24 = 1 ∨ d % 24 = 5 ∨ d % 24 = 13 ∨ d % 24 = 17) ∨
  (∀ d : ℕ, d ∣ n → d % 24 = 1 ∨ d % 24 = 7 ∨ d % 24 = 13 ∨ d % 24 = 19) ∨
  (∀ d : ℕ, d ∣ n → d % 24 = 1 ∨ d % 24 = 11 ∨ d % 24 = 17 ∨ d % 24 = 19)

theorem divisor_residue_24_restricted_of_no_minus_one {n : ℕ} (hn : n % 24 = 1)
    (hbad : ¬ ∃ d : ℕ, d ∣ n ∧ d % 24 = 23) : DivisorResidues24Restricted n := by
  let P := fun z => ∃ d : ℕ, d ∣ n ∧ d % 24 = z
  have hp : ∀ a b, P a → P b → P ((a * b) % 24) := by
    rintro a b ⟨d, hd, rfl⟩ ⟨e, he, rfl⟩
    obtain ⟨f, hf, hm⟩ := divisor_mod24_mul hn hd he
    refine ⟨f, hf, ?_⟩
    rw [← Nat.mul_mod]
    exact hm.symm
  have hor := residue24_hyperplane P hp hbad
  rcases hor with he | he | he | he
  · left
    intro d hd
    have hunit := divisor_mod24_units hn hd
    have hn13 : d % 24 ≠ 13 := fun h => he.1 ⟨d, hd, h⟩
    have hn17 : d % 24 ≠ 17 := fun h => he.2.1 ⟨d, hd, h⟩
    have hn19 : d % 24 ≠ 19 := fun h => he.2.2 ⟨d, hd, h⟩
    have hn23 : d % 24 ≠ 23 := fun h => hbad ⟨d, hd, h⟩
    omega
  · right; left
    intro d hd
    have hunit := divisor_mod24_units hn hd
    have hn7 : d % 24 ≠ 7 := fun h => he.1 ⟨d, hd, h⟩
    have hn11 : d % 24 ≠ 11 := fun h => he.2.1 ⟨d, hd, h⟩
    have hn19 : d % 24 ≠ 19 := fun h => he.2.2 ⟨d, hd, h⟩
    have hn23 : d % 24 ≠ 23 := fun h => hbad ⟨d, hd, h⟩
    omega
  · right; right; left
    intro d hd
    have hunit := divisor_mod24_units hn hd
    have hn5 : d % 24 ≠ 5 := fun h => he.1 ⟨d, hd, h⟩
    have hn11 : d % 24 ≠ 11 := fun h => he.2.1 ⟨d, hd, h⟩
    have hn17 : d % 24 ≠ 17 := fun h => he.2.2 ⟨d, hd, h⟩
    have hn23 : d % 24 ≠ 23 := fun h => hbad ⟨d, hd, h⟩
    omega
  · right; right; right
    intro d hd
    have hunit := divisor_mod24_units hn hd
    have hn5 : d % 24 ≠ 5 := fun h => he.1 ⟨d, hd, h⟩
    have hn7 : d % 24 ≠ 7 := fun h => he.2.1 ⟨d, hd, h⟩
    have hn13 : d % 24 ≠ 13 := fun h => he.2.2 ⟨d, hd, h⟩
    have hn23 : d % 24 ≠ 23 := fun h => hbad ⟨d, hd, h⟩
    omega

theorem ED2Witness_of_shift24 {p u d : ℕ} (hu : u ∣ 6)
    (hd : d ∣ p + 24 * u) (hm : d % 24 = 23) : ED2Witness p := by
  obtain ⟨a, ha⟩ := hu
  have ha0 : 0 < a := Nat.pos_of_ne_zero fun e => by rw [e, mul_zero] at ha; omega
  have hu0 : 0 < u := Nat.pos_of_ne_zero fun e => by rw [e, zero_mul] at ha; omega
  let t := d / 24 + 1
  have ht : 0 < t := by dsimp [t]; omega
  have he : 4 * a * u = 24 := by
    calc
      _ = 4 * (u * a) := by ring
      _ = _ := by rw [← ha]
  have he' : 4 * a * u ^ 2 = 24 * u := by
    calc
      _ = (4 * a * u) * u := by ring
      _ = _ := by rw [he]
  have ht' : (4 * a * u * t - 1) = d := by
    have hd' := Nat.mod_add_div d 24
    rw [hm] at hd'
    dsimp [t]
    rw [he]
    omega
  exact ⟨a, u, t, ha0, hu0, ht, by rwa [ht', he']⟩

/-- Failure of ED2 forces four simultaneous restrictions on shifted
integers, without a bound on `p` or on their divisors. -/
theorem ed2_failure_restricts_four_shifts {p : ℕ} (hp24 : p % 24 = 1)
    (h : ¬ ED2Witness p) :
    ∀ u : ℕ, u ∣ 6 → DivisorResidues24Restricted (p + 24 * u) := by
  intro u hu
  apply divisor_residue_24_restricted_of_no_minus_one
  · rwa [Nat.add_mul_mod_self_left]
  · rintro ⟨d, hd, hm⟩
    exact h (ED2Witness_of_shift24 hu hd hm)

/-- A divisor `7 mod 8` of `p+2` is an ED2 witness, not just an ES witness. -/
theorem ED2Witness_of_p2_divisor_seven {p r : ℕ} (hd : r ∣ p + 2)
    (hr : r % 8 = 7) : ED2Witness p := by
  let a := (r + 1) / 8
  have ha : 0 < a := by dsimp [a]; omega
  have he : 8 * a = r + 1 := by dsimp [a]; omega
  have hq : 4 * a * 2 * 1 - 1 = r := by omega
  have h16 : 4 * a * 2 ^ 2 = 2 * (r + 1) := by
    calc
      _ = 2 * (8 * a) := by ring
      _ = _ := by rw [he]
  refine ⟨a, 2, 1, ha, by decide, by decide, ?_⟩
  rw [hq, h16, show p + 2 * (r + 1) = (p + 2) + 2 * r by ring]
  exact Nat.dvd_add hd (Nat.dvd_mul_left r 2)

/-- The `u=1, v=2` weighted slice was already covered by ED2. -/
theorem ED2Witness_of_weighted_unit_cofactor_two {p a r : ℕ}
    (hp8 : p % 8 = 1) (hx : 8 * a = p + r) (hd : r ∣ 4 * a + 1) :
    ED2Witness p := by
  have hr : r % 8 = 7 := by omega
  have he : 2 * (4 * a + 1) = (p + 2) + r := by omega
  have h := (Nat.dvd_add_iff_left (dvd_refl r)).mpr (he ▸ Dvd.dvd.mul_left hd 2)
  exact ED2Witness_of_p2_divisor_seven h hr

/-- The restriction on `p+2` follows from failure of ED2 alone. -/
theorem ed2_failure_restricts_p2_divisors {p : ℕ} (hp8 : p % 8 = 1)
    (hno : ¬ ED2Witness p) :
    ∀ q : ℕ, q ∣ p + 2 → q % 8 = 1 ∨ q % 8 = 3 := by
  intro q hq
  have h7 : q % 8 ≠ 7 := fun h => hno (ED2Witness_of_p2_divisor_seven hq h)
  have h5 : q % 8 ≠ 5 := by
    intro h
    obtain ⟨b, hb⟩ := hq
    have hm := congrArg (fun n : ℕ => n % 8) hb
    change (p + 2) % 8 = (q * b) % 8 at hm
    rw [Nat.mul_mod, h] at hm
    exact hno (ED2Witness_of_p2_divisor_seven ⟨q, hb.trans (mul_comm q b)⟩ (by omega))
  have ho : q % 2 = 1 := by
    by_contra he
    have h2q : 2 ∣ q := Nat.dvd_of_mod_eq_zero (by omega)
    have hz := Nat.mod_eq_zero_of_dvd (h2q.trans hq)
    omega
  omega

private def primeSubproducts : List ℕ → List ℕ
  | [] => [1]
  | q :: qs => primeSubproducts qs ++ (primeSubproducts qs).map (q * ·)

private theorem mem_primeSubproducts_of_dvd_prod {qs : List ℕ} {d : ℕ}
    (hq : ∀ q ∈ qs, q.Prime) (hd : d ∣ qs.prod) : d ∈ primeSubproducts qs := by
  induction qs generalizing d with
  | nil =>
    have he : d = 1 := Nat.dvd_one.mp (by simpa using hd)
    simp [primeSubproducts, he]
  | cons q qs ih =>
    rw [List.prod_cons] at hd
    obtain ⟨a, b, ha, hb, rfl⟩ := exists_dvd_and_dvd_of_dvd_mul hd
    have hq' := hq q (List.mem_cons_self)
    have hbm := ih (fun q h => hq q (List.mem_cons_of_mem _ h)) hb
    rcases hq'.eq_one_or_self_of_dvd a ha with he | he
    · exact List.mem_append_left _ (by simpa [he] using hbm)
    · exact List.mem_append_right _ (List.mem_map.mpr ⟨b, hbm, by rw [he]⟩)

private theorem no_23_divisor_of_certified_factors {n : ℕ} (qs : List ℕ)
    (hprod : qs.prod = n) (hpr : ∀ q ∈ qs, q.Prime)
    (hcheck : (primeSubproducts qs).all (fun d => d % 24 != 23) = true) :
    ¬ ∃ d : ℕ, d ∣ n ∧ d % 24 = 23 := by
  rintro ⟨d, hd, hm⟩
  have hmem := mem_primeSubproducts_of_dvd_prod hpr (hprod.symm ▸ hd)
  have hc := List.all_eq_true.mp hcheck d hmem
  simp [hm] at hc

/-- The four mod-24 constraints are compatible, even on a hard residue
prime: the separate divisor of `p+2` settles this example. -/
theorem shift24_restrictions_compatible :
    (1007161 : ℕ).Prime ∧ 1007161 % 840 = 1 ∧
    (∀ u : ℕ, u ∣ 6 → DivisorResidues24Restricted (1007161 + 24 * u)) ∧
    ED2Witness 1007161 := by
  refine ⟨by norm_num, by decide, ?_, ED2Witness_of_p2_divisor_seven
    (r := 7143) (by decide) (by decide)⟩
  intro u hu
  have hu0 : 0 < u := by
    apply Nat.pos_of_ne_zero
    intro he
    simp [he] at hu
  have hul := Nat.le_of_dvd (by decide : 0 < 6) hu
  apply divisor_residue_24_restricted_of_no_minus_one (by omega)
  interval_cases u
  · exact no_23_divisor_of_certified_factors [5, 201437] (by decide)
      (by intro q h; simp at h; rcases h with rfl | rfl <;> norm_num) (by decide)
  · exact no_23_divisor_of_certified_factors [7, 19, 7573] (by decide)
      (by intro q h; simp at h; rcases h with rfl | rfl | rfl <;> norm_num) (by decide)
  · exact no_23_divisor_of_certified_factors [17, 179, 331] (by decide)
      (by intro q h; simp at h; rcases h with rfl | rfl | rfl <;> norm_num) (by decide)
  · exact False.elim ((by decide : ¬ 4 ∣ 6) hu)
  · exact False.elim ((by decide : ¬ 5 ∣ 6) hu)
  · exact no_23_divisor_of_certified_factors [5, 13, 15497] (by decide)
      (by intro q h; simp at h; rcases h with rfl | rfl | rfl <;> norm_num) (by decide)

/-- An unweighted short-offset witness belongs to ED2. In primitive
coordinates the ED2 divisor is `4*a*u*t-1`, where `u+v = r*t`. -/
theorem ED2Witness_of_unweighted_square {p r x d : ℕ} (hp : 0 < p)
    (hr : 0 < r) (hx : 4 * x = p + r) (hc : r.Coprime x)
    (hd : 0 < d) (hdx : d ∣ x ^ 2) (h : r ∣ x + d) : ED2Witness p := by
  obtain ⟨u, v, a, hu, hv, _, _, hxa, hda⟩ :=
    square_divisor_normal_form (by omega : 0 < x) hd hdx
  have hax : a * u ∣ x := ⟨v, hxa⟩
  have hsum : x + d = (a * u) * (u + v) := by rw [hxa, hda]; ring
  rw [hsum] at h
  obtain ⟨t, ht⟩ := (hc.of_dvd_right hax).dvd_of_dvd_mul_left h
  have ht0 : 0 < t := Nat.pos_of_ne_zero fun e => by rw [e, mul_zero] at ht; omega
  have ha : 0 < a := Nat.pos_of_ne_zero fun e => by
    rw [e, zero_mul, zero_mul] at hxa
    omega
  refine ⟨a, u, t, ha, hu, ht0, ⟨r, ?_⟩⟩
  have hpos : 1 ≤ 4 * a * u * t := Nat.succ_le_of_lt (by positivity)
  have hmul : (4 * a * u * t) * r = (p + r) + 4 * a * u ^ 2 := by
    calc
      _ = 4 * a * u * (r * t) := by ring
      _ = (p + r) + 4 * a * u ^ 2 := by rw [← ht, ← hx, hxa]; ring
  have hsub : (4 * a * u * t - 1) * r + r = (4 * a * u * t) * r := by
    calc
      _ = (4 * a * u * t - 1 + 1) * r := by ring
      _ = _ := by rw [Nat.sub_add_cancel hpos]
  omega

/-- Recover the short-offset coordinates before choosing which of the
two unweighted factors to put on the squared side. -/
private theorem ed2_unweighted_coordinates {p a u t : ℕ} (hp : 0 < p)
    (ha : 0 < a) (hu : 0 < u) (ht : 0 < t)
    (h : (4 * a * u * t - 1) ∣ p + 4 * a * u ^ 2) :
    ∃ r v : ℕ, 0 < r ∧ 0 < v ∧ 4 * a * u * v = p + r ∧ r * t = u + v := by
  obtain ⟨r, hr⟩ := h
  have hr0 : 0 < r := Nat.pos_of_ne_zero fun e => by rw [e, mul_zero] at hr; omega
  have hpos : 1 ≤ 4 * a * u * t := Nat.succ_le_of_lt (by positivity)
  have hsum : (4 * a * u) * (r * t) = (p + r) + 4 * a * u ^ 2 := by
    calc
      _ = (4 * a * u * t - 1 + 1) * r := by rw [Nat.sub_add_cancel hpos]; ring
      _ = _ := by rw [Nat.add_mul, ← hr, one_mul]; ring
  have hlt : u < r * t := by
    apply Nat.lt_of_mul_lt_mul_left (a := 4 * a * u)
    have he : (4 * a * u) * u = 4 * a * u ^ 2 := by ring
    omega
  let v := r * t - u
  have hv : 0 < v := by dsimp [v]; omega
  have hrv : r * t = u + v := by dsimp [v]; omega
  have hx : 4 * a * u * v = p + r := by
    rw [hrv, Nat.mul_add] at hsum
    have he : (4 * a * u) * u = 4 * a * u ^ 2 := by ring
    omega
  exact ⟨r, v, hr0, hv, hx, hrv⟩

/-- Swapping the unweighted factors if necessary bounds both ED2 moduli.
The modulus `q = 4*a*u*t-1` need not be prime. -/
theorem ED2Witness_short_moduli {p : ℕ} (hp : 3 < p) (hp4 : p % 4 = 1)
    (h : ED2Witness p) : ∃ a u t v r q : ℕ,
      0 < a ∧ 0 < u ∧ 0 < t ∧ u ≤ v ∧ 0 < r ∧ r < p ∧ 0 < q ∧ q < p ∧
      4 * a * u * v = p + r ∧ r * t = u + v ∧ q + 1 = 4 * a * u * t ∧
      q * r = p + 4 * a * u ^ 2 ∧ r * (q - 1) ≤ 2 * p := by
  obtain ⟨a, u, t, ha, hu, ht, hd⟩ := h
  obtain ⟨r, v, hr, hv, hx, hrt⟩ := ed2_unweighted_coordinates (by omega) ha hu ht hd
  have hnorm {b c : ℕ} (hb : 0 < b) (hbc : b ≤ c)
      (hxb : 4 * a * b * c = p + r) (hs : r * t = b + c) :
      ∃ q : ℕ, r < p ∧ 0 < q ∧ q < p ∧ q + 1 = 4 * a * b * t ∧
        q * r = p + 4 * a * b ^ 2 ∧ r * (q - 1) ≤ 2 * p := by
    let q := 4 * a * b * t - 1
    have h4 : 4 ≤ 4 * a * b * t := by
      have hpos : 1 ≤ a * b * t := Nat.succ_le_of_lt (by positivity)
      have hh := Nat.mul_le_mul_left 4 hpos
      simpa only [one_mul, mul_assoc, mul_one] using hh
    have hq : q + 1 = 4 * a * b * t := by dsimp [q]; omega
    have hq3 : 3 ≤ q := by omega
    have hr4 : r % 4 = 3 := by
      have hz : (p + r) % 4 = 0 := Nat.mod_eq_zero_of_dvd ⟨a * b * c, by rw [← hxb]; ring⟩
      omega
    have hr3 : 3 ≤ r := by omega
    have hqr : q * r = p + 4 * a * b ^ 2 := by
      have hsum : (q + 1) * r = (p + r) + 4 * a * b ^ 2 := by
        calc
          _ = (4 * a * b) * (r * t) := by rw [hq]; ring
          _ = _ := by rw [hs, ← hxb]; ring
      rw [Nat.add_mul, one_mul] at hsum
      omega
    have hle : 4 * a * b ^ 2 ≤ p + r := by
      rw [← hxb, pow_two, ← mul_assoc]
      exact Nat.mul_le_mul_left (4 * a * b) hbc
    have hpred : r * (q - 1) + r = q * r := by
      calc
        _ = r * (q - 1 + 1) := by rw [Nat.mul_add, mul_one]
        _ = _ := by rw [Nat.sub_add_cancel (by omega : 1 ≤ q), Nat.mul_comm]
    have hs' : r * (q - 1) ≤ 2 * p := by omega
    have hrl := Nat.mul_le_mul_left r (by omega : 2 ≤ q - 1)
    have hql := Nat.mul_le_mul_right (q - 1) hr3
    exact ⟨q, by omega, by omega, by omega, hq, hqr, hs'⟩
  rcases le_total u v with huv | hvu
  · obtain ⟨q, hrp, hq, hqp, hqq, hqr, hbound⟩ := hnorm hu huv hx hrt
    exact ⟨a, u, t, v, r, q, ha, hu, ht, huv, hr, hrp, hq, hqp, hx, hrt, hqq, hqr, hbound⟩
  · have hxe : 4 * a * v * u = p + r := by rw [← hx]; ring
    have hre : r * t = v + u := by rw [hrt, add_comm]
    obtain ⟨q, hrp, hq, hqp, hqq, hqr, hbound⟩ := hnorm hv hvu hxe hre
    exact ⟨a, v, t, u, r, q, ha, hv, ht, hvu, hr, hrp, hq, hqp, hxe, hre, hqq, hqr, hbound⟩

/-- Any positive factor pair for a dual divisor gives an ED2 witness. -/
theorem ED2Witness_of_dual_factors {p d e f : ℕ} (he : 0 < e) (hf : 0 < f)
    (hA : 4*e*f ∣ d+1) (hB : d ∣ p*f+e) : ED2Witness p := by
  obtain ⟨a, ha⟩ := hA
  have ha0 : 0 < a := Nat.pos_of_ne_zero (fun hz => by simp [hz] at ha)
  have heq : 4*a*e*f = d+1 := by rw [ha]; ring
  have hd : 4*a*e*f-1 = d := by omega
  have hc : d.Coprime f := (Nat.coprime_add_self_right.mpr (Nat.coprime_one_right d)).of_dvd_right
    ⟨4*a*e, by rw [add_comm, ← heq]; ring⟩
  have hsum : f*(p+4*a*e^2) = (p*f+e)+d*e := by
    calc
      _ = p*f+(4*a*e*f)*e := by ring
      _ = _ := by rw [heq]; ring
  refine ⟨a, e, f, ha0, he, hf, ?_⟩
  rw [hd]
  exact hc.dvd_of_dvd_mul_left (hsum ▸ (hB.add (Nat.dvd_mul_right d e)))

private theorem dual_line_no_wrap {d u v e f z k : ℕ}
    (hu2 : 2 ≤ u) (hv2 : 2 ≤ v) (hc : u.Coprime v)
    (he : 0 < e) (hf : 0 < f) (hk : 0 < k)
    (hlarge : u*u*v < 4*d) (hprod : 4*e*f*z = d+1)
    (heq : u*e = v*f+d*k) : False := by
  have huz : u ≤ d := by
    have h1 : 4*u ≤ u*u*v := by
      calc
        4*u = u*(2*2) := by ring
        _ ≤ u*(u*v) := Nat.mul_le_mul_left u (Nat.mul_le_mul hu2 hv2)
        _ = _ := by ring
    omega
  have hd : 0 < d := by omega
  have hz : 1 ≤ z := by
    by_contra hn
    have hez : z = 0 := by omega
    simp [hez] at hprod
  have hprodle : 4*e*f ≤ d+1 := by
    have hle := Nat.mul_le_mul_left (4*e*f) hz
    simpa only [mul_one, hprod] using hle
  have hde : d ≤ u*e := by
    have hle := Nat.le_mul_of_pos_right d hk
    omega
  have h4kf : 4*k*f ≤ u := by
    by_contra hn
    have hle : (u+1)*d ≤ (4*k*f)*d :=
      Nat.mul_le_mul_right d (by omega)
    have hp : u*(d+1) ≥ u*(4*e*f) := Nat.mul_le_mul_left u hprodle
    have hmul := congrArg (fun n : ℕ => n*(4*f)) heq
    have hpos : 0 < 4*(v*f)*f := by positivity
    have h' : u*e*(4*f) = (v*f+d*k)*(4*f) := hmul
    nlinarith only [hle, hp, h', hpos, huz]
  have h4f : 4*f ≤ 4*k*f := by
    calc
      _ = (4*f)*1 := by ring
      _ ≤ (4*f)*k := Nat.mul_le_mul_left _ hk
      _ = _ := by ring
  have h4k : 4*k ≤ 4*k*f := Nat.le_mul_of_pos_right _ hf
  have huv : u*v < 4*e := by
    apply Nat.lt_of_mul_lt_mul_left (a := u)
    calc
      u*(u*v) = u*u*v := by ring
      _ < 4*d := hlarge
      _ ≤ u*(4*e) := by
        rw [show u*(4*e) = 4*(u*e) by ring]
        exact Nat.mul_le_mul_left _ hde
  have hvfl : v*f < e := by
    have hl := Nat.mul_le_mul_right v (h4f.trans h4kf)
    rw [show 4*f*v = 4*(v*f) by ring] at hl
    omega
  have hkl : k < e := by
    have hl := (h4k.trans h4kf).trans (Nat.le_mul_of_pos_right u (by omega : 0 < v))
    omega
  have hprod' : d+1 = 4*e*f*z := hprod.symm
  have hE : u*e+k = v*f+(4*f*z*k)*e := by
    have hh := congrArg (fun n : ℕ => n*k) hprod'
    have hh' : (d+1)*k = (4*e*f*z)*k := hh
    nlinarith only [hh', heq]
  have hkEq : k = v*f := by
    have hm := congrArg (fun n : ℕ => n%e) hE
    change (u*e+k)%e = (v*f+(4*f*z*k)*e)%e at hm
    rw [Nat.add_mod (u*e), Nat.add_mod (v*f), Nat.mul_mod_left, Nat.mul_mod_left,
      zero_add, add_zero, Nat.mod_mod, Nat.mod_mod,
      Nat.mod_eq_of_lt hkl, Nat.mod_eq_of_lt hvfl] at hm
    exact hm
  rw [hkEq] at hE
  have hEq : u*e = (4*f*z*(v*f))*e := by omega
  have huvD : v ∣ u := ⟨4*f*z*f, by rw [Nat.eq_of_mul_eq_mul_right he hEq]; ring⟩
  exact (not_le_of_gt (show 1 < v by omega))
    (Nat.le_of_dvd (by decide : 0 < 1) (hc.symm.dvd_of_dvd_mul_left (by simpa using huvD)))

/-- For large divisors on a coprime linear slice, testing other dual factors
cannot improve the class `-1 mod 4uv`. -/
theorem dual_on_linear_slice_iff {p d u v : ℕ} (hu : 2 ≤ u) (hv : 2 ≤ v)
    (hc : u.Coprime v) (hU : u*u*v < 4*d) (hV : v*v*u < 4*d) (hd : d ∣ p*u+v) :
    (∃ e f : ℕ, 0 < e ∧ 0 < f ∧ 4*e*f ∣ d+1 ∧ d ∣ p*f+e) ↔ 4*u*v ∣ d+1 := by
  refine ⟨?_, fun h => ⟨v, u, by omega, by omega, by simpa only [mul_assoc, mul_comm v u] using h, hd⟩⟩
  rintro ⟨e, f, he, hf, hA, hB⟩
  have hm : u*e ≡ v*f [MOD d] := by
    have h1 : u*(p*f+e) ≡ 0 [MOD d] := (hB.mul_left u).modEq_zero_nat
    have h2 : f*(p*u+v) ≡ 0 [MOD d] := (hd.mul_left f).modEq_zero_nat
    have h1' : p*u*f+u*e = u*(p*f+e) := by ring
    have h2' : p*u*f+v*f = f*(p*u+v) := by ring
    exact Nat.ModEq.add_left_cancel' (p*u*f) ((h1' ▸ h1).trans (h2' ▸ h2).symm)
  have hE : u*e = v*f := by
    obtain ⟨z, hz⟩ := hA
    rcases lt_trichotomy (u*e) (v*f) with h | h | h
    · obtain ⟨k, hk⟩ := (Nat.modEq_iff_dvd' h.le).mp hm
      have hk0 : 0 < k := Nat.pos_of_ne_zero (fun eq => by simp [eq] at hk; omega)
      exact False.elim (dual_line_no_wrap hv hu hc.symm hf he hk0 hV
        (by rw [show 4*f*e*z = 4*e*f*z by ring, ← hz]) (by omega))
    · exact h
    · obtain ⟨k, hk⟩ := (Nat.modEq_iff_dvd' h.le).mp hm.symm
      have hk0 : 0 < k := Nat.pos_of_ne_zero (fun eq => by simp [eq] at hk; omega)
      exact False.elim (dual_line_no_wrap hu hv hc he hf hk0 hU hz.symm (by omega))
  have hef : v ∣ e := hc.symm.dvd_of_dvd_mul_left (hE ▸ Nat.dvd_mul_right v f)
  obtain ⟨k, hk⟩ := hef
  have hF : f = u*k := by
    apply Nat.eq_of_mul_eq_mul_left (by omega : 0 < v)
    calc
      v*f = u*e := hE.symm
      _ = v*(u*k) := by rw [hk]; ring
  exact (show 4*u*v ∣ 4*e*f from ⟨k*k, by rw [hk, hF]; ring⟩).trans hA

/-- An aligned weighted pair already gives a dual ED2 witness. -/
theorem weighted_line_predecessor_to_ED2 {p a r u v : ℕ} (hp : 0 < p)
    (hu : 0 < u) (hv : 0 < v) (hx : 4*a*u*v = p+r) (hr : r ∣ p*u+v)
    (hpre : 4*u*v ∣ p-1) : ED2Witness p := by
  have hsum : 4*u*v ∣ (p-1)+(r+1) := by
    rw [show (p-1)+(r+1) = p+r by omega, ← hx]
    exact ⟨a, by ring⟩
  have hd := (Nat.dvd_add_iff_right hpre).mpr hsum
  exact ED2Witness_of_dual_factors hv hu (by simpa only [mul_assoc, mul_comm v u] using hd) hr

/-- On the `1 mod 4*B!` fibre, no bounded weighted cofactor product can
supply a witness outside ED2, even with unrestricted coefficient and offset. -/
theorem weighted_line_factorial_escape {p B a r u v : ℕ} (hp : 0 < p)
    (hpM : p ≡ 1 [MOD 4*B.factorial]) (hED : ¬ ED2Witness p)
    (hu : 0 < u) (hv : 0 < v) (hx : 4*a*u*v = p+r) (hr : r ∣ p*u+v) : B < u*v := by
  by_contra hn
  have hfact : u*v ∣ B.factorial := Nat.dvd_factorial (Nat.mul_pos hu hv) (by omega)
  have hper : 4*u*v ∣ 4*B.factorial := by
    rw [mul_assoc]
    exact Nat.mul_dvd_mul_left 4 hfact
  have hpre : 4*u*v ∣ p-1 := (Nat.modEq_iff_dvd' hp).mp (hpM.of_dvd hper).symm
  exact hED (weighted_line_predecessor_to_ED2 hp hu hv hx hr hpre)

def SmallOffsetED2 (p : ℕ) : Prop :=
  ∃ r x d : ℕ, 0 < r ∧ r < p ∧ r * (r - 1) ≤ 2 * p ∧ 4 * x = p + r ∧
    0 < d ∧ d ∣ x ^ 2 ∧ r ∣ x + d

def SmallDualED2 (p : ℕ) : Prop :=
  ∃ q h u t : ℕ, 0 < q ∧ q < p ∧ q * (q - 1) ≤ 2 * p ∧ 4 * h = q + 1 ∧
    0 < u ∧ 0 < t ∧ u * t ∣ h ∧ q ∣ p * t + u

private theorem ED2Witness_of_smallDual {p : ℕ} (h : SmallDualED2 p) : ED2Witness p := by
  obtain ⟨q, h, u, t, hq, _, _, hh, hu, ht, ⟨a, ha⟩, hd⟩ := h
  have ha0 : 0 < a := Nat.pos_of_ne_zero fun e => by rw [ha, e, mul_zero, mul_zero] at hh; omega
  have he : 4 * a * u * t = q + 1 := by rw [← hh, ha]; ring
  have hqt : q.Coprime t :=
    (Nat.coprime_add_self_right.mpr (Nat.coprime_one_right q)).of_dvd_right
      (by rw [add_comm, ← he]; exact Nat.dvd_mul_left t _)
  have hsum : t * (p + 4 * a * u ^ 2) = (p * t + u) + q * u := by
    calc
      _ = p * t + (4 * a * u * t) * u := by ring
      _ = _ := by rw [he]; ring
  have hdvd : q ∣ p + 4 * a * u ^ 2 := hqt.dvd_of_dvd_mul_left
    (by rw [hsum]; exact Nat.dvd_add hd (Nat.dvd_mul_right q u))
  have hq' : 4 * a * u * t - 1 = q := by omega
  exact ⟨a, u, t, ha0, hu, ht, by rwa [hq']⟩

/-- The unbounded ED2 clause is completely searchable from one of two
moduli with a square-root bound. -/
theorem ed2_iff_small_side {p : ℕ} (hp : p.Prime) (hp4 : p % 4 = 1) :
    ED2Witness p ↔ SmallOffsetED2 p ∨ SmallDualED2 p := by
  have hp3 : 3 < p := by have := hp.two_le; omega
  constructor
  · intro h
    obtain ⟨a, u, t, v, r, q, ha, hu, ht, huv, hr, hrp, hq, hqp, hx, hs, hqq, hqr, hb⟩ :=
      ED2Witness_short_moduli hp3 hp4 h
    by_cases hrq : r ≤ q
    · left
      let x := a * u * v
      let d := a * u ^ 2
      have hdx : d ∣ x ^ 2 := ⟨a * v ^ 2, by dsimp [d, x]; ring⟩
      have he : x + d = r * ((a * u) * t) := by
        calc
          _ = (a * u) * (u + v) := by dsimp [x, d]; ring
          _ = (a * u) * (r * t) := by rw [hs]
          _ = _ := by ring
      refine ⟨r, x, d, hr, hrp, (Nat.mul_le_mul_left r (show r - 1 ≤ q - 1 by omega)).trans hb,
        by simpa [x, mul_assoc] using hx, by dsimp [d]; positivity, hdx, ⟨_, he⟩⟩
    · right
      have hsum : (p * t + u) + q * u = q * (r * t) := by
        calc
          _ = p * t + (q + 1) * u := by ring
          _ = p * t + (4 * a * u * t) * u := by rw [hqq]
          _ = (p + 4 * a * u ^ 2) * t := by ring
          _ = _ := by rw [← hqr]; ring
      have hdiv : q ∣ p * t + u := (Nat.dvd_add_iff_left (Nat.dvd_mul_right q u)).mpr ⟨_, hsum⟩
      exact ⟨q, a * u * t, u, t, hq, hqp,
        (Nat.mul_le_mul_right (q - 1) (show q ≤ r by omega)).trans hb,
        by rw [hqq]; ring, hu, ht, ⟨a, by ring⟩, hdiv⟩
  · rintro (⟨r, x, d, hr, hrp, _, hx, hd, hdx, hdiv⟩ | he)
    · exact ED2Witness_of_unweighted_square hp.pos hr hx
        ((offset_coprime hp hp4 hr (by omega) hx).of_dvd_right (Nat.dvd_mul_left x p)) hd hdx hdiv
    · exact ED2Witness_of_smallDual he

/-- Removing the full ED2 family leaves only the weighted short-offset
condition, which does not require circumscribing a finite parameter box. -/
theorem ES_iff_weighted_short_offset_of_not_ED2 {p : ℕ} (hp : p.Prime)
    (hp4 : p % 4 = 1) (hED2 : ¬ ED2Witness p) :
    ES p ↔ ∃ r x d : ℕ, 0 < r ∧ r < p ∧ 4 * x = p + r ∧
      0 < d ∧ d ∣ x ^ 2 ∧ r ∣ 4 * d + 1 := by
  constructor
  · intro h
    obtain ⟨r, x, d, hr, hrp, hx, hd, hdx, hb | hb⟩ :=
      (ES_iff_short_offset_branches hp hp4).mp h
    · exact False.elim (hED2 (ED2Witness_of_unweighted_square hp.pos hr hx
        ((offset_coprime hp hp4 hr (by omega) hx).of_dvd_right (Nat.dvd_mul_left x p)) hd hdx hb))
    · exact ⟨r, x, d, hr, hrp, hx, hd, hdx, hb⟩
  · rintro ⟨r, x, d, hr, hrp, hx, hd, hdx, hb⟩
    exact (ES_iff_short_offset_branches hp hp4).mpr ⟨r, x, d, hr, hrp, hx, hd, hdx, Or.inr hb⟩

/-- A short factor of the quadratic `p^2 + 4*a*v^2`, in the class `-p`
modulo `4*a*v`. The modulus and the quadratic depend on the same parameters. -/
def WeightedQuadraticWitness (p : ℕ) : Prop :=
  ∃ a v r : ℕ, 0 < a ∧ 1 < v ∧ 0 < r ∧ r < p ∧
    r ∣ p ^ 2 + 4 * a * v ^ 2 ∧ 4 * a * v ∣ p + r

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem least_nonresidue_3361_grid : ∀ m : Fin 153, ∀ c : Fin 13,
    77 ≤ m.val → 0 < c.val → c.val ∣ m.val →
    (1 < c.val → ¬ (44 * m.val - 3361) ∣ (3361 ^ 2 + 44 * c.val ^ 2)) ∧
    (1 < m.val / c.val → ¬ (44 * m.val - 3361) ∣ (3361 ^ 2 + 44 * (m.val / c.val) ^ 2)) := by
  decide

private theorem no_quadratic_coefficient_11_at_3361 : ¬ ∃ v r : ℕ,
    1 < v ∧ 0 < r ∧ r < 3361 ∧
    r ∣ 3361 ^ 2 + 4 * 11 * v ^ 2 ∧ 4 * 11 * v ∣ 3361 + r := by
  rintro ⟨v, r, hv, hr, hrp, hq, ⟨u, hu⟩⟩
  let m := u * v
  have hm : 44 * m = 3361 + r := by dsimp [m]; rw [hu]; ring
  have hml : 77 ≤ m := by omega
  have hmh : m < 153 := by omega
  have hrr : r = 44 * m - 3361 := by omega
  have hu0 : 0 < u := Nat.pos_of_ne_zero (fun e => by simp [e] at hu)
  by_cases hv' : v < 13
  · exact (least_nonresidue_3361_grid ⟨m, hmh⟩ ⟨v, hv'⟩ hml
      (Nat.zero_lt_of_lt hv) (Nat.dvd_mul_left _ _)).1 hv (hrr ▸ hq)
  · have hu' : u < 13 := by
      by_contra hn
      have hle := Nat.mul_le_mul (Nat.le_of_not_gt hn) (Nat.le_of_not_gt hv')
      change 169 ≤ m at hle
      exact (Nat.not_le_of_gt (hmh.trans (by decide : 153 < 169))) hle
    have hmv : m / u = v := by dsimp [m]; exact Nat.mul_div_cancel_left _ hu0
    exact (least_nonresidue_3361_grid ⟨m, hmh⟩ ⟨u, hu'⟩ hml hu0
        (Nat.dvd_mul_right _ _)).2 (by simpa [hmv] using hv) (by simpa [hmv, ← hrr] using hq)

/-- Choosing the least quadratic nonresidue as the entire coefficient is
not sufficient, even when another prime coefficient gives a short witness. -/
theorem least_nonresidue_coefficient_counterexample :
    Nat.Prime 3361 ∧ 3361 % 840 = 1 ∧ Nat.Prime 11 ∧ jacobiSym 11 3361 = -1 ∧
    (∀ a : ℕ, a < 11 → jacobiSym (a : ℤ) 3361 ≠ -1) ∧
    (¬ ∃ v r : ℕ, 1 < v ∧ 0 < r ∧ r < 3361 ∧
      r ∣ 3361 ^ 2 + 4 * 11 * v ^ 2 ∧ 4 * 11 * v ∣ 3361 + r) ∧
    WeightedQuadraticWitness 3361 := by
  refine ⟨by norm_num, by decide, by decide, by norm_num, ?_,
    no_quadratic_coefficient_11_at_3361, ⟨13, 8, 383, by decide, by decide, by decide,
      by decide, by decide, by decide⟩⟩
  intro a ha
  interval_cases a <;> norm_num

private theorem quadratic_shift_modEq (p r n : ℕ) :
    (p + r) ^ 2 + n ≡ p ^ 2 + n [MOD r] :=
  ((Nat.add_modEq_right : p + r ≡ p [MOD r]).pow 2).add_right n

/-- The quadratic criterion is equivalent to the weighted short-offset
condition on the rigid branch. The condition `v > 1` drops exactly a case
which would already give ED1. -/
theorem rigid_weighted_short_iff_quadratic {p : ℕ} (hp : RigidPrime p) :
    (∃ r x d : ℕ, 0 < r ∧ r < p ∧ 4 * x = p + r ∧
      0 < d ∧ d ∣ x ^ 2 ∧ r ∣ 4 * d + 1) ↔ WeightedQuadraticWitness p := by
  have hp4 : p % 4 = 1 := by rcases hp.2.2.1 with h | h | h | h | h | h <;> omega
  constructor
  · rintro ⟨r, x, d, hr, hrp, hx, hd, hdx, hrd⟩
    have hx0 : 0 < x := by omega
    obtain ⟨u, v, a, hu, hv, _, _, hxa, hda⟩ := square_divisor_normal_form hx0 hd hdx
    have ha : 0 < a := Nat.pos_of_ne_zero fun e => by
      rw [e, zero_mul, zero_mul] at hxa
      omega
    have hv1 : 1 < v := by
      by_contra h
      have he : v = 1 := by omega
      have hsum : p * u + 1 + r * u = 4 * d + 1 := by
        have hx' : 4 * (a * u) = p + r := by simpa [hxa, he] using hx
        calc
          _ = (p + r) * u + 1 := by ring
          _ = _ := by rw [← hx', hda]; ring
      have huX : u ∣ x := ⟨a * v, by rw [hxa]; ring⟩
      have hx' : (p + r) / 4 = x := by omega
      apply hp.2.2.2.2.1 r (p * u) (by omega) (by
        rw [hx']
        exact Nat.mul_dvd_mul (dvd_refl p) huX)
      exact (Nat.dvd_add_iff_left (Nat.dvd_mul_right r u)).mpr (hsum ▸ hrd)
    have hb : 4 * a * v ∣ p + r := ⟨u, by rw [← hx, hxa]; ring⟩
    have hprod : (p + r) ^ 2 + 4 * a * v ^ 2 = (4 * a * v ^ 2) * (4 * d + 1) := by
      rw [← hx, hxa, hda]
      ring
    have hsum : r ∣ (p + r) ^ 2 + 4 * a * v ^ 2 := by
      rw [hprod]
      exact Dvd.dvd.mul_left hrd _
    exact ⟨a, v, r, ha, hv1, hr, hrp,
      Nat.modEq_zero_iff_dvd.mp ((quadratic_shift_modEq p r _).symm.trans hsum.modEq_zero_nat), hb⟩
  · rintro ⟨a, v, r, ha, hv, hr, hrp, hq, ⟨u, hu⟩⟩
    let x := a * u * v
    let d := a * u ^ 2
    have hx : 4 * x = p + r := by rw [hu]; dsimp [x]; ring
    have hu0 : 0 < u := Nat.pos_of_ne_zero fun e => by
      rw [e, mul_zero] at hu
      omega
    have hc : r.Coprime x :=
      (offset_coprime hp.1 hp4 hr (by omega) hx).of_dvd_right (Nat.dvd_mul_left x p)
    have haX : a ∣ x := ⟨u * v, by dsimp [x]; ring⟩
    have hvX : v ∣ x := ⟨a * u, by dsimp [x]; ring⟩
    have h4 : r.Coprime 4 := by
      simpa only [show (2 : ℕ) ^ 2 = 4 by decide] using
        (Nat.coprime_two_right.mpr (Nat.odd_iff.mpr (by omega : r % 2 = 1))).pow_right 2
    have hc' : r.Coprime (4 * a * v ^ 2) :=
      (h4.mul_right (hc.of_dvd_right haX)).mul_right ((hc.of_dvd_right hvX).pow_right 2)
    have hsum : r ∣ (p + r) ^ 2 + 4 * a * v ^ 2 :=
      Nat.modEq_zero_iff_dvd.mp ((quadratic_shift_modEq p r _).trans hq.modEq_zero_nat)
    have hprod : (p + r) ^ 2 + 4 * a * v ^ 2 = (4 * a * v ^ 2) * (4 * d + 1) := by
      rw [← hx]
      dsimp [x, d]
      ring
    have hdsq : d ∣ x ^ 2 := ⟨a * v ^ 2, by dsimp [x, d]; ring⟩
    exact ⟨r, x, d, hr, hrp, hx, by dsimp [d]; positivity, hdsq,
      hc'.dvd_of_dvd_mul_left (hprod ▸ hsum)⟩

/-- A short quadratic witness has a complementary factor strictly above
`p`; both factors have the same residue modulo `4*a*v`. -/
theorem weighted_quadratic_complement {p a v r : ℕ} (hp : p.Prime)
    (ha : 0 < a) (hv : 0 < v) (hr : 0 < r) (hrp : r < p)
    (hq : r ∣ p ^ 2 + 4 * a * v ^ 2) (hm : 4 * a * v ∣ p + r) :
    ∃ R : ℕ, p < R ∧ r * R = p ^ 2 + 4 * a * v ^ 2 ∧
      4 * a * v ∣ p + R ∧ 4 * a * v < 2 * p := by
  obtain ⟨R, hR⟩ := hq
  have hRp : p < R := by
    by_contra h
    have h1 := Nat.mul_le_mul_left r (show R ≤ p by omega)
    have h2 := Nat.mul_lt_mul_of_pos_right hrp hp.pos
    have h3 : 0 < 4 * a * v ^ 2 := by positivity
    rw [← hR] at h1
    rw [pow_two] at h1
    omega
  have hcrp : r.Coprime p := (Nat.coprime_of_lt_prime hr hrp hp).symm
  have hcrsum : r.Coprime (p + r) := Nat.coprime_add_self_right.mpr hcrp
  have hc : (4 * a * v).Coprime r := (hcrsum.of_dvd_right hm).symm
  have he : r * (p + R) = p * (p + r) + (4 * a * v) * v := by
    rw [mul_add, ← hR]
    ring
  refine ⟨R, hRp, hR.symm, hc.dvd_of_dvd_mul_left ?_, ?_⟩
  · rw [he]
    exact Nat.dvd_add (Dvd.dvd.mul_left hm p) (Nat.dvd_mul_right _ v)
  · have hle := Nat.le_of_dvd (by omega : 0 < p + r) hm
    omega

/-- A quadratic witness requires a prime in the coefficient on which
`p` has character `-1`. This prime also bounds the size of the perturbation
of `p^2` in the quadratic. -/
theorem weighted_quadratic_nonresidue_bound {p a v r : ℕ} (hp : p.Prime)
    (hp8 : p % 8 = 1) (ha : 0 < a) (hv : 0 < v) (hr : 0 < r) (hrp : r < p)
    (hq : r ∣ p ^ 2 + 4 * a * v ^ 2) (hm : 4 * a * v ∣ p + r) :
    ∃ q : ℕ, q.Prime ∧ q ∣ a ∧ jacobiSym (p : ℤ) q = -1 ∧
      q * (4 * a * v ^ 2) < p ^ 2 := by
  obtain ⟨u, hu⟩ := hm
  let x := a * v * u
  have hx : 4 * x = p + r := by rw [hu]; dsimp [x]; ring
  have hr4 : r % 4 = 3 := by omega
  have hro : Odd r := Nat.odd_iff.mpr (by omega)
  have hcrp := (Nat.coprime_of_lt_prime hr hrp hp).symm
  have hcrsum := Nat.coprime_add_self_right.mpr hcrp
  have hvm : v ∣ 4 * a * v := Nat.dvd_mul_left v _
  have hcrv := hcrsum.of_dvd_right (hvm.trans (show 4 * a * v ∣ p + r from ⟨u, hu⟩))
  have h4 : jacobiSym 4 r = 1 :=
    square_symbol_one (s := 2) (by decide) ((Nat.coprime_two_left.mpr hro).pow_left 2)
  have hpsq : jacobiSym ((p : ℤ) ^ 2) r = 1 := by
    apply jacobiSym.sq_one'
    rw [Int.gcd_natCast_natCast]
    exact hcrp.symm.gcd_eq_one
  have hvsq : jacobiSym ((v : ℤ) ^ 2) r = 1 := by
    apply jacobiSym.sq_one'
    rw [Int.gcd_natCast_natCast]
    exact hcrv.symm.gcd_eq_one
  have hmod : -((4 : ℤ) * a * (v : ℤ) ^ 2) ≡ (p : ℤ) ^ 2 [ZMOD (r : ℤ)] := by
    obtain ⟨w, hw⟩ := hq
    have he : (p : ℤ) ^ 2 + 4 * a * (v : ℤ) ^ 2 = (r : ℤ) * w := by exact_mod_cast hw
    exact Int.modEq_iff_dvd.mpr ⟨(w : ℤ), by linarith⟩
  have hneg := jacobiSym.mod_left' hmod
  rw [jacobiSym.neg _ hro, jacobiSym.mul_left, jacobiSym.mul_left, hpsq, hvsq,
    h4, ZMod.χ₄_nat_eq_if_mod_four, hr4] at hneg
  have hchar : jacobiSym (a : ℤ) r = -1 := by
    simp [Nat.odd_iff.mp hro] at hneg
    linarith
  have haX : a ∣ x := ⟨v * u, by dsimp [x]; ring⟩
  have hpa : jacobiSym (p : ℤ) a = -1 :=
    (jacobi_cofactor_transport hp8 hr4 hx ha haX).symm.trans hchar
  obtain ⟨q, hqp, hqa, hqc⟩ := jacobiSym.eq_neg_one_at_prime_divisor_of_eq_neg_one hpa
  have hmle : 4 * a * v ≤ p + r := Nat.le_of_dvd (by omega) ⟨u, hu⟩
  have hmle' : 2 * (2 * a * v) ≤ p + r := by
    calc
      _ = 4 * a * v := by ring
      _ ≤ _ := hmle
  have hav : 2 * a * v < p := by omega
  have hb : a * (4 * a * v ^ 2) < p ^ 2 := by
    calc
      _ = (2 * a * v) ^ 2 := by ring
      _ < _ := by
        rw [pow_two, pow_two]
        exact Nat.mul_lt_mul_of_lt_of_le hav hav.le hp.pos
  exact ⟨q, hqp, hqa, hqc,
    (Nat.mul_le_mul_right _ (Nat.le_of_dvd ha hqa)).trans_lt hb⟩

private theorem jacobi_neg_shift_flip {q b : ℕ} (hq : Odd q) (hb : b % 4 = 3) :
    jacobiSym (-(b : ℤ)) q = jacobiSym (q : ℤ) b := by
  have hb2 : b % 2 = 1 := by omega
  have hq2 := Nat.odd_iff.mp hq
  have h := jacobiSym.quadratic_reciprocity_if hb2 hq2
  rw [show -(b : ℤ) = -1 * (b : ℤ) by ring, jacobiSym.mul_left,
    jacobiSym.at_neg_one hq, ZMod.χ₄_nat_eq_if_mod_four, ← h]
  rcases Nat.odd_mod_four_iff.mp hq2 with h1 | h3
  · simp [hb, h1, hq2]
  · simp [hb, h3, hq2]

private theorem jacobi_of_shift_dvd (p q b : ℕ) (h : q ∣ p + b) :
    jacobiSym (p : ℤ) q = jacobiSym (-(b : ℤ)) q := by
  apply jacobiSym.mod_left'
  have hd : (q : ℤ) ∣ (p : ℤ) + (b : ℤ) := by exact_mod_cast h
  apply Int.ModEq.symm
  exact Int.modEq_iff_dvd.mpr (by simpa only [sub_neg_eq_add] using hd)

/-- Even when the prime factor is selected adaptively, the indicated nearby
integers cannot supply a negative-character coefficient on the residual branch. -/
theorem residual_one_mod_840_nearby_prime_character {p q : ℕ} (hp : RigidPrime p)
    (hp840 : p % 840 = 1) (he : ¬ ED2Witness p) (hq : q.Prime)
    (hd : q ∣ p - 1 ∨ q ∣ p + 1 ∨ q ∣ p + 2 ∨ q ∣ p + 3 ∨ q ∣ p + 4 ∨ q ∣ p + 7) :
    jacobiSym (p : ℤ) q = 1 := by
  rcases hq.eq_two_or_odd' with rfl | hodd
  · exact (jacobiSym.mod_left' (by omega : (p : ℤ) % 2 = 1 % 2)).trans (jacobiSym.one_left 2)
  have hq2 := Nat.odd_iff.mp hodd
  have hcop := (Nat.coprime_two_right.mpr hodd).pow_right 2
  change q.Coprime 4 at hcop
  have hneg : q % 4 = 1 → jacobiSym (-1) q = 1 := by
    intro h
    rw [jacobiSym.at_neg_one hodd, ZMod.χ₄_nat_eq_if_mod_four, h]
    simp [hq2]
  rcases hd with h | h | h | h | h | h
  · have hZ : (q : ℤ) ∣ (p : ℤ) - 1 := by
      change (q : ℤ) ∣ (p : ℤ) - ((1 : ℕ) : ℤ)
      rw [← Int.ofNat_sub (show 1 ≤ p from hp.1.pos)]
      exact_mod_cast h
    exact (jacobiSym.mod_left' (Int.modEq_iff_dvd.mpr hZ).symm).trans (jacobiSym.one_left q)
  · have hq4 : q % 4 = 1 := by
      rcases Nat.odd_mod_four_iff.mp hq2 with h1 | h3
      · exact h1
      · exfalso
        let a := (q + 1) / 4
        have ha : 4 * a = q + 1 := by dsimp [a]; omega
        have hqa : q ∣ p + 4 * a := by
          rw [ha, show p + (q + 1) = (p + 1) + q by ring]
          exact h.add (dvd_refl q)
        apply hp.2.2.2.1 a q (by omega) hqa
        rw [ha, Nat.mod_eq_of_lt (show q < q + 1 by omega)]
        omega
    exact (jacobi_of_shift_dvd p q 1 h).trans (hneg hq4)
  · obtain h1 | h3 := ed2_failure_restricts_p2_divisors (by omega : p % 8 = 1) he q h
    all_goals
      rw [jacobi_of_shift_dvd p q 2 h]
      change jacobiSym (-2 : ℤ) q = 1
      rw [show -(2 : ℤ) = -1 * 2 by norm_num,
        jacobiSym.mul_left, jacobiSym.at_neg_one hodd, jacobiSym.at_two hodd,
        ZMod.χ₄_nat_eq_if_mod_four, ZMod.χ₈_nat_eq_if_mod_eight]
    · have h4 : q % 4 = 1 := by omega
      simp [hq2, h4, h1]
    · have h4 : q % 4 = 3 := by omega
      simp [hq2, h4, h3]
  · have hqx : q ∣ (p + 3) / 4 := hcop.dvd_of_dvd_mul_left (by
      rwa [Nat.mul_div_cancel' (by omega : 4 ∣ p + 3)])
    have hq3 : q % 3 = 1 := by
      have hn0 : q % 3 ≠ 0 := fun h0 => by
        have hh := Nat.dvd_iff_mod_eq_zero.mp ((Nat.dvd_of_mod_eq_zero h0).trans h)
        omega
      have hn2 : q % 3 ≠ 2 := fun h2 =>
        hp.2.2.2.2.1 3 q (by decide) (Dvd.dvd.mul_left hqx p)
          (Nat.dvd_of_mod_eq_zero (by omega))
      omega
    rw [jacobi_of_shift_dvd p q 3 h, jacobi_neg_shift_flip hodd (show 3 % 4 = 3 by decide),
      jacobiSym.mod_left _ 3]
    rw [← Int.natCast_mod, hq3]
    exact jacobiSym.one_left 3
  · have hq4 : q % 4 = 1 := by
      rcases Nat.odd_mod_four_iff.mp hq2 with h1 | h3
      · exact h1
      · exact False.elim (hp.2.2.2.1 1 q (by decide) h h3)
    rw [jacobi_of_shift_dvd p q 4 h]
    change jacobiSym (-4 : ℤ) q = 1
    rw [show -(4 : ℤ) = -1 * (2 ^ 2) by norm_num,
      jacobiSym.mul_left, hneg hq4, one_mul]
    exact square_symbol_one (s := 2) (by decide) (Nat.coprime_two_left.mpr hodd |>.pow_left 2)
  · have hqx : q ∣ (p + 7) / 4 := hcop.dvd_of_dvd_mul_left (by
      rwa [Nat.mul_div_cancel' (by omega : 4 ∣ p + 7)])
    have hn0 : q % 7 ≠ 0 := fun h0 => by
      have hh := Nat.dvd_iff_mod_eq_zero.mp ((Nat.dvd_of_mod_eq_zero h0).trans h)
      omega
    have hn : ¬ (q % 7 = 3 ∨ q % 7 = 5 ∨ q % 7 = 6) := by
      intro hn
      obtain ⟨d, hd, hrd⟩ := ed1_offset7_of_nonresidue (by omega : p % 56 = 1) hq hqx hn
      exact hp.2.2.2.2.1 7 d (by decide) hd hrd
    have hqr : q % 7 = 1 ∨ q % 7 = 2 ∨ q % 7 = 4 := by omega
    rw [jacobi_of_shift_dvd p q 7 h, jacobi_neg_shift_flip hodd (show 7 % 4 = 3 by decide),
      jacobiSym.mod_left _ 7]
    rw [← Int.natCast_mod]
    rcases hqr with h1 | h2 | h4
    · rw [h1]; norm_num [jacobiSym.one_left]
    · rw [h2]; norm_num
    · rw [h4]; norm_num

/-- On the residual class `1 mod 840`, no short quadratic construction can
source all its coefficient primes from these nearby factorizations. -/
theorem residual_one_mod_840_weighted_coefficient_escapes {p a v r : ℕ}
    (hp : RigidPrime p) (hp840 : p % 840 = 1) (he : ¬ ED2Witness p)
    (ha : 0 < a) (hv : 0 < v) (hr : 0 < r) (hrp : r < p)
    (hQ : r ∣ p ^ 2 + 4 * a * v ^ 2) (hM : 4 * a * v ∣ p + r) :
    ∃ q : ℕ, q.Prime ∧ q ∣ a ∧ jacobiSym (p : ℤ) q = -1 ∧
      ¬ q ∣ (p - 1) * (p + 1) * (p + 2) * (p + 3) * (p + 4) * (p + 7) := by
  obtain ⟨q, hq, hqa, hneg, _⟩ :=
    weighted_quadratic_nonresidue_bound hp.1 (by omega) ha hv hr hrp hQ hM
  refine ⟨q, hq, hqa, hneg, ?_⟩
  intro hd
  simp only [hq.dvd_mul] at hd
  have hc := residual_one_mod_840_nearby_prime_character hp hp840 he hq (by tauto)
  rw [hc] at hneg
  norm_num at hneg

/-- Even with free `v` and `r`, bounding the prime factors of `a` cannot
give a universal construction in the class `1 mod 840`. -/
theorem hard_primes_force_large_weighted_quadratic_coefficient_prime (B N : ℕ) :
    ∃ p : ℕ, p.Prime ∧ N < p ∧ p % 840 = 1 ∧
      ∀ a v r : ℕ, 0 < a → 0 < v → 0 < r → r < p →
        r ∣ p ^ 2 + 4 * a * v ^ 2 → 4 * a * v ∣ p + r →
        ∃ q : ℕ, B < q ∧ q.Prime ∧ q ∣ a ∧ jacobiSym (p : ℤ) q = -1 := by
  let M := 840 * Nat.factorial B
  have hM : M ≠ 0 := (Nat.mul_pos (by decide) (Nat.factorial_pos _)).ne'
  obtain ⟨p, hp, hpn, hmod⟩ := Nat.exists_prime_gt_modEq_one N hM
  have hp840 : p % 840 = 1 := hmod.of_dvd (show 840 ∣ M from Nat.dvd_mul_right _ _)
  refine ⟨p, hp, hpn, hp840, ?_⟩
  intro a v r ha hv hr hrp hd hm
  obtain ⟨q, hqp, hqa, hqc, _⟩ :=
    weighted_quadratic_nonresidue_bound hp (by omega) ha hv hr hrp hd hm
  refine ⟨q, ?_, hqp, hqa, hqc⟩
  by_contra hb
  have hqM : q ∣ M := (Nat.dvd_factorial hqp.pos (by omega)).trans (Nat.dvd_mul_left _ _)
  have hqmod : (p : ℤ) ≡ 1 [ZMOD (q : ℤ)] :=
    Int.natCast_modEq_iff.mpr (hmod.of_dvd hqM)
  rw [jacobiSym.mod_left' hqmod, jacobiSym.one_left] at hqc
  norm_num at hqc

/-- Factor `p^2 + 4*w` for a single perturbation parameter `w`.
Modulo a short factor `r`, the remaining tests are on `p+r` and its square. -/
def WeightedPerturbationWitness (p : ℕ) : Prop :=
  ∃ w r : ℕ, 0 < w ∧ 0 < r ∧ r < p ∧ r % 4 = 3 ∧ r ∣ p ^ 2 + 4 * w ∧
    16 * w ∣ (p + r) ^ 2 ∧ ¬ 4 * w ∣ p + r

private theorem weighted_perturbation_match {p r x w d : ℕ}
    (hx : 4 * x = p + r) (hf : x ^ 2 = d * w) (hc : r.Coprime (4 * w)) :
    r ∣ 4 * d + 1 ↔ r ∣ p ^ 2 + 4 * w := by
  have h : (p + r) ^ 2 + 4 * w = (4 * w) * (4 * d + 1) := by
    rw [← hx, mul_pow, hf]
    ring
  have hm := quadratic_shift_modEq p r (4 * w)
  constructor
  · intro hd
    have hs : r ∣ (p + r) ^ 2 + 4 * w := h ▸ Dvd.dvd.mul_left hd (4 * w)
    exact Nat.modEq_zero_iff_dvd.mp (hm.symm.trans hs.modEq_zero_nat)
  · intro hn
    have hs : r ∣ (p + r) ^ 2 + 4 * w := Nat.modEq_zero_iff_dvd.mp
      (hm.trans hn.modEq_zero_nat)
    exact hc.dvd_of_dvd_mul_left (h ▸ hs)

/-- The perturbation variable is the complementary divisor of `d` in
`x^2`. If that complementary divisor divides `x`, the witness is ED1. -/
theorem rigid_weighted_short_iff_perturbation {p : ℕ} (hp : RigidPrime p) :
    (∃ r x d : ℕ, 0 < r ∧ r < p ∧ 4 * x = p + r ∧
      0 < d ∧ d ∣ x ^ 2 ∧ r ∣ 4 * d + 1) ↔ WeightedPerturbationWitness p := by
  have hp4 : p % 4 = 1 := by rcases hp.2.2.1 with h | h | h | h | h | h <;> omega
  have hc {r x w : ℕ} (hr : 0 < r) (hrp : r < p) (hx : 4 * x = p + r)
      (hw : w ∣ x ^ 2) : r.Coprime (4 * w) := by
    have h2 := Nat.coprime_two_right.mpr (Nat.odd_iff.mpr (by omega : r % 2 = 1))
    have h4 : r.Coprime 4 := by simpa only [show (2 : ℕ)^2 = 4 by decide] using h2.pow_right 2
    have hx' := (offset_coprime hp.1 hp4 hr (by omega) hx).of_dvd_right (Nat.dvd_mul_left x p)
    exact h4.mul_right ((hx'.pow_right 2).of_dvd_right hw)
  constructor
  · rintro ⟨r, x, d, hr, hrp, hx, hd, ⟨w, hw⟩, hrd⟩
    have hx0 : 0 < x := by omega
    have hw0 : 0 < w := Nat.pos_of_ne_zero fun e => by
      have hxx : 0 < x ^ 2 := by positivity
      rw [hw, e, mul_zero] at hxx
      simp at hxx
    have hwd : w ∣ x ^ 2 := ⟨d, hw.trans (mul_comm d w)⟩
    have hnot : ¬ 4 * w ∣ p + r := by
      rintro ⟨t, ht⟩
      have hxt : x = w * t := by
        apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 4)
        rw [hx, ht, mul_assoc]
      have hdt : d = x * t := by
        apply Nat.eq_of_mul_eq_mul_right hw0
        calc
          d * w = x ^ 2 := hw.symm
          _ = x * x := pow_two _
          _ = x * (w * t) := congrArg (fun y => x * y) hxt
          _ = (x * t) * w := by ring
      have hsum : 4 * d + 1 = p * t + 1 + r * t := by
        calc
          _ = (4 * x) * t + 1 := by rw [hdt]; ring
          _ = _ := by rw [hx]; ring
      have hdiv := (Nat.dvd_add_iff_left (Nat.dvd_mul_right r t)).mpr (hsum ▸ hrd)
      have hEq : (p + r) / 4 = x := by omega
      apply hp.2.2.2.2.1 r (p * t) (by omega) _ hdiv
      rw [hEq]
      exact Nat.mul_dvd_mul (dvd_refl p) ⟨w, hxt.trans (mul_comm w t)⟩
    have hs : 16 * w ∣ (p + r) ^ 2 := ⟨d, by rw [← hx, mul_pow, hw]; ring⟩
    exact ⟨w, r, hw0, hr, hrp, by omega,
      (weighted_perturbation_match hx hw (hc hr hrp hx hwd)).mp hrd, hs, hnot⟩
  · rintro ⟨w, r, hw, hr, hrp, hr4, hnorm, hs, _⟩
    let x := (p + r) / 4
    have hx : 4 * x = p + r := by dsimp [x]; omega
    have hx0 : 0 < x := by omega
    obtain ⟨d, hd⟩ := hs
    have hwd : x ^ 2 = w * d := by
      apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 16)
      calc
        _ = (p + r) ^ 2 := by rw [← hx, mul_pow]; ring
        _ = _ := by rw [hd]; ring
    have hf := hwd.trans (mul_comm w d)
    have hd0 : 0 < d := Nat.pos_of_ne_zero fun e => by
      have hxx : 0 < x ^ 2 := by positivity
      rw [hwd, e, mul_zero] at hxx
      simp at hxx
    exact ⟨r, x, d, hr, hrp, hx, hd0, ⟨w, hf⟩,
      (weighted_perturbation_match hx hf (hc hr hrp hx ⟨d, hwd⟩)).mpr hnorm⟩

/-- For a fixed perturbation `a*v^2` the squarefree coefficient and the
positive square factor are unique. -/
theorem squarefree_coefficient_pair_unique {a b v w : ℕ} (ha : 0 < a) (hb : 0 < b)
    (hv : 0 < v) (hw : 0 < w) (hsa : Squarefree a) (hsb : Squarefree b)
    (he : a * v ^ 2 = b * w ^ 2) : a = b ∧ v = w := by
  have hfac := congrArg Nat.factorization he
  rw [Nat.factorization_mul ha.ne' (pow_ne_zero _ hv.ne'),
    Nat.factorization_mul hb.ne' (pow_ne_zero _ hw.ne'),
    Nat.factorization_pow, Nat.factorization_pow] at hfac
  have hab : a = b := by
    apply Nat.factorization_inj ha.ne' hb.ne'
    ext q
    have hq := congrArg (fun f : ℕ →₀ ℕ => f q) hfac
    simp only [Finsupp.add_apply, Finsupp.smul_apply, nsmul_eq_mul] at hq
    have ha1 := hsa.natFactorization_le_one q
    have hb1 := hsb.natFactorization_le_one q
    omega
  exact ⟨hab, Nat.pow_left_injective (by decide : 2 ≠ 0)
    (Nat.eq_of_mul_eq_mul_left hb (by simpa only [hab] using he))⟩

/-- The perturbation is unchanged by absorbing the square part of `a`
into `v`; the divisibility modulus can only decrease. -/
theorem weighted_quadratic_squarefree_normalization {p a v r : ℕ}
    (ha : 0 < a) (hv : 1 < v) (hq : r ∣ p ^ 2 + 4 * a * v ^ 2)
    (hm : 4 * a * v ∣ p + r) :
    ∃ b w : ℕ, 0 < b ∧ Squarefree b ∧ 1 < w ∧ b * w ^ 2 = a * v ^ 2 ∧
      r ∣ p ^ 2 + 4 * b * w ^ 2 ∧ 4 * b * w ∣ p + r := by
  obtain ⟨b, k, hb, hk, he, hsf⟩ := Nat.sq_mul_squarefree_of_pos ha
  let w := k * v
  have hw : 1 < w := by
    have hle : v ≤ w := by
      simpa only [one_mul, w] using Nat.mul_le_mul_right v (show 1 ≤ k from hk)
    exact hv.trans_le hle
  have hsame : b * w ^ 2 = a * v ^ 2 := by rw [← he]; dsimp [w]; ring
  have hnorm : p ^ 2 + 4 * b * w ^ 2 = p ^ 2 + 4 * a * v ^ 2 := by
    simp only [mul_assoc, hsame]
  have hdiv : 4 * b * w ∣ 4 * a * v := ⟨k, by rw [← he]; dsimp [w]; ring⟩
  exact ⟨b, w, hb, hsf, hw, hsame, hnorm.symm ▸ hq, hdiv.trans hm⟩

/-- The squarefree quadratic chart retains the nonresidue prime and
the sharper size bound supplied by its coefficient. -/
def CanonicalWeightedQuadraticWitness (p : ℕ) : Prop :=
  ∃ a v r q : ℕ, 0 < a ∧ Squarefree a ∧ 1 < v ∧ 0 < r ∧ r < p ∧
    r ∣ p ^ 2 + 4 * a * v ^ 2 ∧ 4 * a * v ∣ p + r ∧ a * (4 * a * v ^ 2) < p ^ 2 ∧
    q.Prime ∧ q ∣ a ∧ jacobiSym (p : ℤ) q = -1

theorem weighted_quadratic_iff_canonical {p : ℕ} (hp : p.Prime) (hp8 : p % 8 = 1) :
    WeightedQuadraticWitness p ↔ CanonicalWeightedQuadraticWitness p := by
  constructor
  · rintro ⟨a, v, r, ha, hv, hr, hrp, hq, hm⟩
    obtain ⟨b, w, hb, hsf, hw, _, hn, hd⟩ :=
      weighted_quadratic_squarefree_normalization ha hv hq hm
    obtain ⟨q, hqp, hqb, hqc, _⟩ :=
      weighted_quadratic_nonresidue_bound hp hp8 hb (by omega) hr hrp hn hd
    have hle : 2 * (2 * b * w) ≤ p + r := by
      rw [show 2 * (2 * b * w) = 4 * b * w by ring]
      exact Nat.le_of_dvd (by omega) hd
    have hlt : 2 * b * w < p := by omega
    have hbound : b * (4 * b * w ^ 2) < p ^ 2 := by
      calc
        _ = (2 * b * w) ^ 2 := by ring
        _ < _ := by
          rw [pow_two, pow_two]
          exact Nat.mul_lt_mul_of_lt_of_le hlt hlt.le hp.pos
    exact ⟨b, w, r, q, hb, hsf, hw, hr, hrp, hn, hd, hbound, hqp, hqb, hqc⟩
  · rintro ⟨a, v, r, q, ha, _, hv, hr, hrp, hq, hm, _, _⟩
    exact ⟨a, v, r, ha, hv, hr, hrp, hq, hm⟩

/-- A factor in the class 1 can be stripped from a quadratic witness
without changing either its perturbation or its divisibility modulus. -/
theorem weighted_quadratic_strip_factor {p a v r c : ℕ} (hr : 0 < r) (hc : 1 < c)
    (hcr : c ∣ r) (hc1 : c ≡ 1 [MOD 4 * a * v])
    (hn : r ∣ p ^ 2 + 4 * a * v ^ 2) (hm : 4 * a * v ∣ p + r) :
    ∃ k : ℕ, 0 < k ∧ k < r ∧ k ∣ p ^ 2 + 4 * a * v ^ 2 ∧
      4 * a * v ∣ p + k := by
  obtain ⟨k, hk⟩ := hcr
  have hk0 : 0 < k := Nat.pos_of_ne_zero fun e => by rw [e, mul_zero] at hk; omega
  have hkr : k < r := by
    rw [hk]
    simpa only [one_mul] using Nat.mul_lt_mul_of_pos_right hc hk0
  have he : r ≡ k [MOD 4 * a * v] := by rw [hk]; simpa only [one_mul] using hc1.mul_right k
  exact ⟨k, hk0, hkr, (show k ∣ r from ⟨c, by rw [hk, mul_comm]⟩).trans hn,
    ((he.add_left p).dvd_iff (dvd_refl (4 * a * v))).mp hm⟩

/-- A minimal short factor, with the canonical coefficient and
perturbation fixed, has no nontrivial divisor congruent to one. -/
theorem canonical_quadratic_has_irredundant_factor {p : ℕ} (h : CanonicalWeightedQuadraticWitness p) :
    ∃ a v r q : ℕ, 0 < a ∧ Squarefree a ∧ 1 < v ∧ 0 < r ∧ r < p ∧
      r ∣ p ^ 2 + 4 * a * v ^ 2 ∧ 4 * a * v ∣ p + r ∧ a * (4 * a * v ^ 2) < p ^ 2 ∧
      q.Prime ∧ q ∣ a ∧ jacobiSym (p : ℤ) q = -1 ∧
      ∀ c : ℕ, 1 < c → c ∣ r → ¬ c ≡ 1 [MOD 4 * a * v] := by
  classical
  obtain ⟨a, v, r, q, ha, hs, hv, hr, hrp, hn, hm, hb, hqp, hqa, hqc⟩ := h
  let P (r : ℕ) := 0 < r ∧ r < p ∧ r ∣ p ^ 2 + 4 * a * v ^ 2 ∧ 4 * a * v ∣ p + r
  have hex : ∃ r, P r := ⟨r, hr, hrp, hn, hm⟩
  let r₀ := Nat.find hex
  have hr₀ : P r₀ := Nat.find_spec hex
  obtain ⟨hr₀pos, hr₀p, hr₀n, hr₀m⟩ := hr₀
  refine ⟨a, v, r₀, q, ha, hs, hv, hr₀pos, hr₀p, hr₀n, hr₀m, hb, hqp, hqa, hqc, ?_⟩
  intro c hc hcd hc1
  obtain ⟨k, hk, hkr, hkn, hkm⟩ :=
    weighted_quadratic_strip_factor hr₀pos hc hcd hc1 hr₀n hr₀m
  exact (Nat.find_min hex hkr) ⟨hk, hkr.trans hr₀p, hkn, hkm⟩

/-- Distinct prefix products of the prime factors fit inside the unit group.
Equal prefixes would expose a nonempty removable factor. -/
theorem primeFactors_length_lt_totient_of_no_unit_factor {r m : ℕ} (hr : 0 < r)
    (hm : 0 < m) (hc : r.Coprime m) (h : ∀ d : ℕ, 1 < d → d ∣ r → ¬ d ≡ 1 [MOD m]) :
    r.primeFactorsList.length < m.totient := by
  classical
  letI : NeZero m := ⟨hm.ne'⟩
  let L := r.primeFactorsList
  have hL : L.prod = r := Nat.prod_primeFactorsList hr.ne'
  have hpre (i : ℕ) : (L.take i).prod ∣ r :=
    ⟨(L.drop i).prod, by rw [← List.prod_append, List.take_append_drop, hL]⟩
  let f (i : Fin (L.length + 1)) : (ZMod m)ˣ :=
    ZMod.unitOfCoprime (L.take i.val).prod (hc.of_dvd_left (hpre i.val))
  have hneq {i j : Fin (L.length + 1)} (hij : i.val < j.val) (he : f i = f j) : False := by
    let B := (L.drop i.val).take (j.val - i.val)
    have htake : L.take j.val = L.take i.val ++ B := by
      dsimp only [B]
      rw [← List.take_add, Nat.add_sub_of_le hij.le]
    have hprod : (L.take j.val).prod = (L.take i.val).prod * B.prod := by
      rw [htake, List.prod_append]
    have hd : B.prod ∣ r :=
      (show B.prod ∣ (L.take j.val).prod from ⟨(L.take i.val).prod, hprod.trans (mul_comm _ _)⟩).trans
        (hpre j.val)
    have hne : B ≠ [] := by
      intro e
      have hh := congrArg List.length htake
      rw [e, List.append_nil, List.length_take, List.length_take,
        Nat.min_eq_left (by have := j.isLt; omega : j.val ≤ L.length),
        Nat.min_eq_left (by have := i.isLt; omega : i.val ≤ L.length)] at hh
      omega
    obtain ⟨q, hq⟩ := List.exists_mem_of_ne_nil B hne
    have hqp : Nat.Prime q :=
      Nat.prime_of_mem_primeFactorsList (List.mem_of_mem_drop (List.mem_of_mem_take hq))
    have hB0 : 0 < B.prod := Nat.pos_of_ne_zero fun e => by
      obtain ⟨k, hk⟩ := hd
      rw [e, zero_mul] at hk
      omega
    have hB1 : 1 < B.prod := hqp.one_lt.trans_le (Nat.le_of_dvd hB0 (List.dvd_prod hq))
    have he' := congrArg (fun a : (ZMod m)ˣ => (a : ZMod m)) he
    have hm' : (L.take i.val).prod ≡ (L.take j.val).prod [MOD m] := by
      apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
      simpa only [f, ZMod.coe_unitOfCoprime] using he'
    rw [hprod] at hm'
    have hc' := (hc.of_dvd_left (hpre i.val)).symm.gcd_eq_one
    have hunit : B.prod ≡ 1 [MOD m] :=
      Nat.ModEq.cancel_left_of_coprime hc' (by simpa only [mul_one] using hm'.symm)
    exact h _ hB1 hd hunit
  have hinj : Function.Injective f := by
    intro i j he
    rcases lt_trichotomy i.val j.val with hij | hij | hij
    · exact False.elim (hneq hij he)
    · exact Fin.ext hij
    · exact False.elim (hneq hij he.symm)
  have hcard := Fintype.card_le_of_injective f hinj
  rw [Fintype.card_fin, ZMod.card_units_eq_totient] at hcard
  exact hcard

/-- The canonical witness with a factor from which no unit block can
be removed; its prime-factor length is strictly below the totient. -/
def IrredundantWeightedQuadraticWitness (p : ℕ) : Prop :=
  ∃ a v r q : ℕ, 0 < a ∧ Squarefree a ∧ 1 < v ∧ 0 < r ∧ r < p ∧
    r ∣ p ^ 2 + 4 * a * v ^ 2 ∧ 4 * a * v ∣ p + r ∧ a * (4 * a * v ^ 2) < p ^ 2 ∧
    q.Prime ∧ q ∣ a ∧ jacobiSym (p : ℤ) q = -1 ∧
    r.primeFactorsList.length < (4 * a * v).totient ∧
    ∀ c : ℕ, 1 < c → c ∣ r → ¬ c ≡ 1 [MOD 4 * a * v]

theorem canonical_weighted_iff_irredundant {p : ℕ} (hp : p.Prime) :
    CanonicalWeightedQuadraticWitness p ↔ IrredundantWeightedQuadraticWitness p := by
  constructor
  · intro h
    obtain ⟨a, v, r, q, ha, hs, hv, hr, hrp, hn, hm, hb, hqp, hqa, hqc, he⟩ :=
      canonical_quadratic_has_irredundant_factor h
    have hc := (Nat.coprime_of_lt_prime hr hrp hp).symm
    have hcr := (Nat.coprime_add_self_right.mpr hc).of_dvd_right hm
    have hlen := primeFactors_length_lt_totient_of_no_unit_factor hr (by positivity) hcr he
    exact ⟨a, v, r, q, ha, hs, hv, hr, hrp, hn, hm, hb, hqp, hqa, hqc, hlen, he⟩
  · rintro ⟨a, v, r, q, ha, hs, hv, hr, hrp, hn, hm, hb, hqp, hqa, hqc, _⟩
    exact ⟨a, v, r, q, ha, hs, hv, hr, hrp, hn, hm, hb, hqp, hqa, hqc⟩

/-- A weighted short-offset witness on the rigid branch must have a
composite odd part in its first denominator. -/
theorem rigid_weighted_composite_odd_part {p r x d : ℕ} (hp : RigidPrime p)
    (hr : 0 < r) (hrp : r < p) (hx : 4 * x = p + r)
    (hd : 0 < d) (hdx : d ∣ x ^ 2) (hdiv : r ∣ 4 * d + 1) :
    ∃ k m : ℕ, Odd m ∧ 1 < m ∧ ¬ m.Prime ∧ x = 2 ^ k * m := by
  have hp8 : p % 8 = 1 := by rcases hp.2.2.1 with h | h | h | h | h | h <;> omega
  have hp4 : p % 4 = 1 := by omega
  have hx0 : 0 < x := by omega
  have hr4 : r % 4 = 3 := by omega
  have hro : Odd r := Nat.odd_iff.mpr (by omega)
  have hc : r.Coprime x :=
    (offset_coprime hp.1 hp4 hr (by omega) hx).of_dvd_right (Nat.dvd_mul_left x p)
  have hfour : jacobiSym 4 r = 1 := by
    exact square_symbol_one (s := 2) (by decide) ((Nat.coprime_two_left.mpr hro).pow_left 2)
  have hmod : (4 * (d : ℤ)) ≡ -1 [ZMOD (r : ℤ)] := by
    obtain ⟨w, hw⟩ := hdiv
    have h : 4 * (d : ℤ) + 1 = (r : ℤ) * w := by exact_mod_cast hw
    exact Int.modEq_iff_dvd.mpr ⟨-(w : ℤ), by linarith⟩
  have hsign := jacobiSym.mod_left' hmod
  rw [jacobiSym.mul_left, hfour, one_mul, jacobiSym.at_neg_one hro,
    ZMod.χ₄_nat_eq_if_mod_four, hr4] at hsign
  have hneg : jacobiSym (d : ℤ) r = -1 := by simpa [Nat.odd_iff.mp hro] using hsign
  obtain ⟨k, m, hm, hxm⟩ := Nat.exists_eq_two_pow_mul_odd hx0.ne'
  have hr8 (hk : 0 < k) : r % 8 = 7 := by
    have hke : 2 ^ k = 2 * 2 ^ (k - 1) := by
      conv_lhs => rw [show k = k - 1 + 1 by omega]
      rw [pow_succ']
    have hh : 4 * x = 8 * (2 ^ (k - 1) * m) := by rw [hxm, hke]; ring
    omega
  have htwo (hk : 0 < k) : jacobiSym 2 r = 1 := by
    rw [jacobiSym.at_two hro, ZMod.χ₈_nat_eq_if_mod_eight, hr8 hk]
    simp [Nat.odd_iff.mp hro]
  have hpow {i : ℕ} (hi : i ≤ 2 * k) : jacobiSym (2 ^ i) r = 1 := by
    by_cases hk : 0 < k
    · rw [jacobiSym.pow_left, htwo hk, one_pow]
    · have hi0 : i = 0 := by omega
      simp [hi0, jacobiSym.one_left]
  have hshape : x ^ 2 = 2 ^ (2 * k) * m ^ 2 := by
    rw [hxm, mul_pow, ← pow_mul, Nat.mul_comm k 2]
  have hdx' : d ∣ 2 ^ (2 * k) * m ^ 2 := hshape ▸ hdx
  obtain ⟨s, b, hs, hb, hdb⟩ := exists_dvd_and_dvd_of_dvd_mul hdx'
  obtain ⟨i, hi, rfl⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hs
  have hbneg : jacobiSym (b : ℤ) r = -1 := by
    rw [hdb, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, jacobiSym.mul_left, hpow hi, one_mul] at hneg
    exact hneg
  refine ⟨k, m, hm, ?_, ?_, hxm⟩
  · have hm0 : 0 < m := Nat.pos_of_ne_zero (fun e => by rw [e, mul_zero] at hxm; omega)
    by_contra h
    have hm1 : m = 1 := by omega
    have hb1 : b = 1 := Nat.dvd_one.mp (by simpa [hm1] using hb)
    norm_num [hb1, jacobiSym.one_left] at hbneg
  · intro hmprime
    obtain ⟨j, hj, rfl⟩ := (Nat.dvd_prime_pow hmprime).mp hb
    have hj1 : j = 1 := by
      rw [Nat.cast_pow, jacobiSym.pow_left] at hbneg
      interval_cases j
      · simp at hbneg
      · rfl
      · nlinarith [sq_nonneg (jacobiSym (m : ℤ) r)]
    subst j
    simp only [pow_one] at hdb hbneg
    by_cases hk : 0 < k
    · have hpmod : (p : ℤ) ≡ 4 * (x : ℤ) [ZMOD (r : ℤ)] := by
        have hh : 4 * (x : ℤ) = (p : ℤ) + r := by exact_mod_cast hx
        exact Int.modEq_iff_dvd.mpr ⟨1, by omega⟩
      have hpneg : jacobiSym (p : ℤ) r = -1 := by
        rw [jacobiSym.mod_left' hpmod, jacobiSym.mul_left, hfour, one_mul, hxm,
          Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, jacobiSym.mul_left,
          jacobiSym.pow_left, htwo hk, one_pow, one_mul, hbneg]
      obtain ⟨u, v, a, _, _, _, _, hxa, hda⟩ := square_divisor_normal_form hx0 hd hdx
      have huv : u * v ∣ x := ⟨a, by rw [hxa]; ring⟩
      have he : p * u + v + r * u = v * (4 * d + 1) := by
        calc
          _ = (p + r) * u + v := by ring
          _ = 4 * x * u + v := by rw [hx]
          _ = _ := by rw [hxa, hda]; ring
      have hw : r ∣ p * u + v := (Nat.dvd_add_iff_left (Nat.dvd_mul_right r u)).mpr
        (he ▸ Dvd.dvd.mul_left hdiv v)
      rw [hxm] at huv hc hx
      exact rigidPrime_no_dyadic_nonresidue_weighted hp hmprime (hr8 hk) hc hx hpneg hbneg
        ⟨u, v, (Nat.dvd_mul_right u v).trans huv, (Nat.dvd_mul_left v u).trans huv, hw⟩
    · have hk0 : k = 0 := by omega
      have hi0 : i = 0 := by omega
      have he : d = x := by rw [hdb, hxm, hi0, hk0]
      have hpd : r ∣ p + 1 := by
        rw [he, hx] at hdiv
        exact (Nat.dvd_add_iff_left (dvd_refl r)).mpr
          (by simpa only [add_assoc, add_comm r 1] using hdiv)
      exact hp.2.2.2.2.1 r p hr4 (Nat.dvd_mul_right p _) hpd

/-- At `r=55` the unweighted congruence works for `p=2521` but the weighted one fails. -/
theorem offset55_only_unweighted_2521 :
    (∃ d : ℕ, 0 < d ∧ d ∣ 644 ^ 2 ∧ 55 ∣ 644 + d) ∧
      ¬ ∃ d : ℕ, d ∣ 644 ^ 2 ∧ 55 ∣ 4 * d + 1 := by
  refine ⟨⟨16, by decide, by decide, by decide⟩, ?_⟩
  rintro ⟨d, hd, hs⟩
  change d ∣ 2 ^ 4 * (7 ^ 2 * 23 ^ 2) at hd
  obtain ⟨a, b, ha, hb, rfl⟩ := exists_dvd_and_dvd_of_dvd_mul hd
  obtain ⟨c, e, hc, he, rfl⟩ := exists_dvd_and_dvd_of_dvd_mul hb
  obtain ⟨i, hi, rfl⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp ha
  obtain ⟨j, hj, rfl⟩ := (Nat.dvd_prime_pow (show Nat.Prime 7 by decide)).mp hc
  obtain ⟨k, hk, rfl⟩ := (Nat.dvd_prime_pow (show Nat.Prime 23 by decide)).mp he
  interval_cases i <;> interval_cases j <;> interval_cases k <;> norm_num at hs

/-- At `r=87` the weighted congruence works for `p=2521` but the unweighted one fails. -/
theorem offset87_only_weighted_2521 :
    (∃ d : ℕ, 0 < d ∧ d ∣ 652 ^ 2 ∧ 87 ∣ 4 * d + 1) ∧
      ¬ ∃ d : ℕ, d ∣ 652 ^ 2 ∧ 87 ∣ 652 + d := by
  refine ⟨⟨326, by decide, by decide, by decide⟩, ?_⟩
  rintro ⟨d, hd, hs⟩
  change d ∣ 2 ^ 4 * 163 ^ 2 at hd
  obtain ⟨a, b, ha, hb, rfl⟩ := exists_dvd_and_dvd_of_dvd_mul hd
  obtain ⟨i, hi, rfl⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp ha
  obtain ⟨j, hj, rfl⟩ := (Nat.dvd_prime_pow (show Nat.Prime 163 by norm_num)).mp hb
  interval_cases i <;> interval_cases j <;> norm_num at hs

/-- A factored short-offset proof target for the full ordered conjecture. -/
theorem erdos_242_iff_rigid_short_offset_branches :
    (∀ n : ℕ, 2 < n → ∃ x y z : ℕ, 1 ≤ x ∧ x < y ∧ y < z ∧
      (4 / n : ℚ) = 1 / x + 1 / y + 1 / z) ↔
      (∀ p : ℕ, RigidPrime p → ∃ r x d : ℕ, 0 < r ∧ r < p ∧ 4 * x = p + r ∧
        0 < d ∧ d ∣ x ^ 2 ∧ (r ∣ x + d ∨ r ∣ 4 * d + 1)) := by
  rw [erdos_242_iff_rigid]
  have h4 (p : ℕ) (hp : RigidPrime p) : p % 4 = 1 := by
    rcases hp.2.2.1 with hm | hm | hm | hm | hm | hm <;> omega
  exact ⟨fun h p hp => (ES_iff_short_offset_branches hp.1 (h4 p hp)).mp (h p hp),
    fun h p hp => (ES_iff_short_offset_branches hp.1 (h4 p hp)).mpr (h p hp)⟩

inductive ResidueRule where
  | weighted (a u r c : ℕ)
  | unweighted (t u d c : ℕ)

def ResidueRule.period : ResidueRule → ℕ
  | .weighted a u _ _ => 4 * a * u
  | .unweighted _ _ d _ => d

def ResidueRule.residue : ResidueRule → ℕ
  | .weighted _ _ _ c | .unweighted _ _ _ c => c

def ResidueRule.matches (p : ℕ) (w : ResidueRule) : Bool :=
  p % w.period == w.residue

def ResidueRule.valid : ResidueRule → Bool
  | .weighted a u r c => decide (0 < a ∧ 0 < u ∧ 0 < r ∧
      r ∣ 4 * a * u ^ 2 + 1 ∧ 4 * a * u ∣ c + r)
  | .unweighted t u d c => decide (0 < t ∧ 0 < u ∧
      d % (4 * t * u) = 4 * t * u - 1 ∧ d ∣ c * t + u)

/-- The complementary factor of the weighted numerator certifies the inverse
residue at the same period. -/
theorem ResidueRule.weighted_inverse_valid {a u r R c c' : ℕ}
    (hw : (ResidueRule.weighted a u r c).valid = true)
    (hR : r * R = 4 * a * u ^ 2 + 1) (hi : c * c' ≡ 1 [MOD 4 * a * u]) :
    (ResidueRule.weighted a u R c').valid = true := by
  unfold ResidueRule.valid at hw ⊢
  obtain ⟨ha, hu, hr, _, hd⟩ := of_decide_eq_true hw
  let m := 4 * a * u
  have hR0 : 0 < R := Nat.pos_of_ne_zero fun e => by rw [e, mul_zero] at hR; omega
  have hcr : (c : ZMod m) + (r : ZMod m) = 0 := by
    exact_mod_cast (ZMod.natCast_zmod_eq_zero_iff_dvd (c + r) m).mpr hd
  have hci : (c : ZMod m) * (c' : ZMod m) = 1 := by
    exact_mod_cast (ZMod.natCast_eq_natCast_iff (c * c') 1 m).mpr hi
  have hrr : (r : ZMod m) * (R : ZMod m) = 1 := by
    have hz : m ∣ 4 * a * u ^ 2 := ⟨u, by dsimp [m]; ring⟩
    have he := (ZMod.natCast_zmod_eq_zero_iff_dvd (4 * a * u ^ 2) m).mpr hz
    rw [← Nat.cast_mul, hR, Nat.cast_add, he, Nat.cast_one, zero_add]
  have he : (c : ZMod m) * ((c' : ZMod m) + (R : ZMod m)) = 0 := by
    linear_combination hci + (R : ZMod m) * hcr - hrr
  have hzero : (c' : ZMod m) + (R : ZMod m) = 0 := by
    linear_combination (c' : ZMod m) * he - ((c' : ZMod m) + (R : ZMod m)) * hci
  refine decide_eq_true_eq.mpr ⟨ha, hu, hR0, ⟨r, hR.symm.trans (mul_comm r R)⟩, ?_⟩
  exact (ZMod.natCast_zmod_eq_zero_iff_dvd (c' + R) m).mp (by push_cast; exact hzero)

/-- Swapping the two ED2 factors certifies the inverse residue. -/
theorem ResidueRule.unweighted_inverse_valid {t u d c c' : ℕ}
    (hw : (ResidueRule.unweighted t u d c).valid = true)
    (hi : c * c' ≡ 1 [MOD d]) :
    (ResidueRule.unweighted u t d c').valid = true := by
  unfold ResidueRule.valid at hw ⊢
  obtain ⟨ht, hu, hm, hd⟩ := of_decide_eq_true hw
  have hcu : (c : ZMod d) * (t : ZMod d) + (u : ZMod d) = 0 := by
    exact_mod_cast (ZMod.natCast_zmod_eq_zero_iff_dvd (c * t + u) d).mpr hd
  have hci : (c : ZMod d) * (c' : ZMod d) = 1 := by
    exact_mod_cast (ZMod.natCast_eq_natCast_iff (c * c') 1 d).mpr hi
  have hz : (c' : ZMod d) * (u : ZMod d) + (t : ZMod d) = 0 := by
    linear_combination (c' : ZMod d) * hcu - (t : ZMod d) * hci
  refine decide_eq_true_eq.mpr ⟨hu, ht, ?_, ?_⟩
  · simpa only [mul_assoc, mul_comm t u] using hm
  · exact (ZMod.natCast_zmod_eq_zero_iff_dvd (c' * u + t) d).mp (by push_cast; exact hz)

/-- A character modulus for a certificate. On the weighted branch this
can be strictly smaller than the period of the certificate. -/
def ResidueRule.characterModulus : ResidueRule → ℕ
  | .weighted a _ _ _ => a
  | .unweighted _ _ d _ => d

private theorem jacobi_neg_of_add_dvd {r b n : ℕ} (hr4 : r % 4 = 3)
    (hb : jacobiSym (b : ℤ) r = 1) (hd : r ∣ n + b) :
    jacobiSym (n : ℤ) r = -1 := by
  obtain ⟨j, hj⟩ := hd
  have hr2 : r % 2 = 1 := by omega
  have hm : (n : ℤ) ≡ -(b : ℤ) [ZMOD (r : ℤ)] := by
    have he : (n : ℤ) + b = (r : ℤ) * j := by exact_mod_cast hj
    exact Int.modEq_iff_dvd.mpr ⟨-(j : ℤ), by linarith⟩
  rw [jacobiSym.mod_left' hm, jacobiSym.neg _ (Nat.odd_iff.mpr hr2),
    ZMod.χ₄_nat_eq_if_mod_four, hr2, hr4, hb]
  norm_num

/-- Every matched rule forces a negative Jacobi symbol, not merely a
nontrivial residue. No primality of the input is used. -/
theorem ResidueRule.character_of_matches {n : ℕ} (hn : n % 8 = 1)
    (w : ResidueRule) (hw : w.valid = true) (hm : w.matches n = true) :
    jacobiSym (n : ℤ) w.characterModulus = -1 := by
  cases w with
  | weighted a u r c =>
    unfold ResidueRule.valid at hw
    obtain ⟨ha, hu, hr, hdr, hdc⟩ := of_decide_eq_true hw
    have hnmod : n % (4 * a * u) = c := beq_iff_eq.mp hm
    have hdiv : 4 * a * u ∣ n + r := by
      apply Nat.dvd_of_mod_eq_zero
      rw [← Nat.mod_add_mod, hnmod]
      exact Nat.mod_eq_zero_of_dvd hdc
    obtain ⟨v, hv⟩ := hdiv
    have hx : 4 * (a * u * v) = n + r := by rw [hv]; ring
    have hr4 : r % 4 = 3 := by omega
    have hro : Odd r := Nat.odd_iff.mpr (by omega)
    have huN : u ∣ 4 * a * u ^ 2 := ⟨4 * a * u, by ring⟩
    have hcu : u.Coprime r := by
      apply Nat.coprime_of_dvd
      intro q hq hqu hqr
      exact hq.not_dvd_one ((Nat.dvd_add_iff_right (hqu.trans huN)).mpr (hqr.trans hdr))
    have h4 : jacobiSym 4 r = 1 :=
      square_symbol_one (s := 2) (by decide) ((Nat.coprime_two_left.mpr hro).pow_left 2)
    have hu2 : jacobiSym ((u : ℤ)^2) r = 1 := by
      apply jacobiSym.sq_one'
      rw [Int.gcd_natCast_natCast]
      exact hcu.gcd_eq_one
    have hneg := jacobi_neg_of_add_dvd hr4 (jacobiSym.one_left r) hdr
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat,
      jacobiSym.mul_left, jacobiSym.mul_left, h4, hu2, one_mul, mul_one] at hneg
    exact (jacobi_cofactor_transport hn hr4 hx ha ⟨u * v, by ring⟩).symm.trans hneg
  | unweighted t u d c =>
    unfold ResidueRule.valid at hw
    obtain ⟨ht, hu, hdc, hdiv⟩ := of_decide_eq_true hw
    let L := 4 * t * u
    have hL : 0 < L := by dsimp [L]; positivity
    have hdL : L ∣ d + 1 := by
      have h := Nat.mod_add_div d L
      change d % L = L - 1 at hdc
      rw [hdc] at h
      exact ⟨d / L + 1, by rw [Nat.mul_add, mul_one]; omega⟩
    obtain ⟨v, hv⟩ := hdL
    have hx : 4 * (t * u * v) = 1 + d := by rw [add_comm 1 d, hv]; dsimp [L]; ring
    have hd4 : d % 4 = 3 := by omega
    have hjt : jacobiSym (t : ℤ) d = 1 :=
      (jacobi_cofactor_transport (by decide : 1 % 8 = 1) hd4 hx ht ⟨u * v, by ring⟩).trans
        (jacobiSym.one_left t)
    have hju : jacobiSym (u : ℤ) d = 1 :=
      (jacobi_cofactor_transport (by decide : 1 % 8 = 1) hd4 hx hu ⟨t * v, by ring⟩).trans
        (jacobiSym.one_left u)
    have hnc : n % d = c := beq_iff_eq.mp hm
    have hnc' : n ≡ c [MOD d] := hnc ▸ (Nat.mod_modEq n d).symm
    have hdv := (((hnc'.mul_right t).add_right u).dvd_iff (dvd_refl d)).mpr hdiv
    have hneg := jacobi_neg_of_add_dvd hd4 hju hdv
    rw [Nat.cast_mul, jacobiSym.mul_left, hjt, mul_one] at hneg
    exact hneg

/-- An odd square cannot match either kind of valid certificate. -/
theorem ResidueRule.misses_odd_square {b : ℕ} (hb : Odd b) (w : ResidueRule)
    (hw : w.valid = true) : w.matches (b ^ 2) = false := by
  by_cases hm : w.matches (b ^ 2) = true
  · have hn : b ^ 2 % 8 = 1 := by
      have hb2 : b % 2 = 1 := Nat.odd_iff.mp hb
      rw [pow_two, Nat.mul_mod]
      have hlt := Nat.mod_lt b (by decide : 0 < 8)
      have he : (b % 8) % 2 = 1 := by omega
      generalize b % 8 = k at hlt he ⊢
      interval_cases k <;> omega
    have h := w.character_of_matches hn hw hm
    rw [Nat.cast_pow, jacobiSym.pow_left] at h
    nlinarith only [h, sq_nonneg (jacobiSym (b : ℤ) w.characterModulus)]
  · simp [hm]

/-- A finite table is evaded by arbitrarily large primes in `1 mod 840`.
Only its character moduli, not the full certificate periods, are needed. -/
theorem hard_primes_evade_finite_residue_rules (ws : List ResidueRule)
    (hv : ∀ w ∈ ws, w.valid = true) (N : ℕ) :
    ∃ p : ℕ, p.Prime ∧ N < p ∧ p % 840 = 1 ∧
      ∀ w ∈ ws, w.matches p = false := by
  let ms := ws.map ResidueRule.characterModulus
  have hpos (w : ResidueRule) (hw : w ∈ ws) : 0 < w.characterModulus := by
    have hh := hv w hw
    cases w with
    | weighted a u r c =>
      unfold ResidueRule.valid at hh
      exact (of_decide_eq_true hh).1
    | unweighted t u d c =>
      unfold ResidueRule.valid at hh
      obtain ⟨ht, hu, hd, _⟩ := of_decide_eq_true hh
      have hL : 4 ≤ 4 * t * u := by nlinarith [Nat.mul_pos ht hu]
      change 0 < d
      by_cases he : d = 0
      · simp [he] at hd
        omega
      · omega
  have hprod : ∀ l : List ℕ, (∀ z ∈ l, 0 < z) → 0 < l.prod := by
    intro l
    induction l with
    | nil => simp
    | cons z l ih =>
      intro h
      rw [List.prod_cons]
      exact Nat.mul_pos (h z (by simp)) (ih (fun b hb => h b (by simp [hb])))
  have hms : 0 < ms.prod := hprod ms (by
    intro z hz
    obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hz
    exact hpos w hw)
  let M := 840 * ms.prod
  have hM : M ≠ 0 := (Nat.mul_pos (by decide) hms).ne'
  obtain ⟨p, hp, hpn, hmod⟩ := Nat.exists_prime_gt_modEq_one N hM
  have hp840 : p % 840 = 1 := hmod.of_dvd (show 840 ∣ M from Nat.dvd_mul_right _ _)
  refine ⟨p, hp, hpn, hp840, ?_⟩
  intro w hw
  by_cases he : w.matches p = true
  · have hj := w.character_of_matches (by omega) (hv w hw) he
    have hd : w.characterModulus ∣ M :=
      (List.dvd_prod (List.mem_map.mpr ⟨w, hw, rfl⟩ : w.characterModulus ∈ ms)).trans
        (Nat.dvd_mul_left _ _)
    have hh : (p : ℤ) ≡ 1 [ZMOD (w.characterModulus : ℤ)] :=
      Int.natCast_modEq_iff.mpr (hmod.of_dvd hd)
    rw [jacobiSym.mod_left' hh, jacobiSym.one_left] at hj
    norm_num at hj
  · simp [he]

private theorem ResidueRule.sound {p : ℕ} (hp : p.Prime) (hp4 : p % 4 = 1)
    (w : ResidueRule) (hw : w.valid = true) (hm : w.matches p = true) : ES p := by
  apply (ES_iff_dual_divisor hp hp4).mpr
  cases w with
  | weighted a u r c =>
    unfold ResidueRule.valid at hw
    obtain ⟨ha, hu, hr, hdr, hdc⟩ := of_decide_eq_true hw
    have hpc : p % (4 * a * u) = c := beq_iff_eq.mp hm
    have he : (p + r) % (4 * a * u) = 0 := by
      rw [← Nat.mod_add_mod p (4 * a * u) r, hpc]
      exact Nat.dvd_iff_mod_eq_zero.mp hdc
    exact Or.inr ⟨a, u, r, ha, hu, hr, hdr, Nat.dvd_iff_mod_eq_zero.mpr he⟩
  | unweighted t u d c =>
    unfold ResidueRule.valid at hw
    obtain ⟨ht, hu, hmod, hdc⟩ := of_decide_eq_true hw
    have hpc : p % d = c := beq_iff_eq.mp hm
    have hpc' : p ≡ c [MOD d] := hpc ▸ (Nat.mod_modEq p d).symm
    have hdu := (((hpc'.mul_right t).add_right u).dvd_iff (dvd_refl d)).mpr hdc
    exact Or.inl ⟨t, u, d, ht, hu, hdu, hmod⟩

private def rules9240 : List ResidueRule :=
  [.unweighted 3 1 11 7, .unweighted 1 3 11 8, .weighted 33 2 23 241,
   .unweighted 2 7 55 24, .unweighted 7 2 55 39,
   .weighted 11 35 339 1201, .weighted 11 35 159 1381]

private def rules120120 : List ResidueRule :=
  [.weighted 26 1 15 89, .weighted 26 1 7 97,
   .weighted 195 1 71 709, .weighted 195 1 11 769,
   .weighted 91 2 47 681, .weighted 91 2 31 697,
   .weighted 91 5 479 1341, .weighted 91 5 19 1801,
   .unweighted 9 4 143 79, .unweighted 4 9 143 105,
   .unweighted 18 2 143 127, .unweighted 2 18 143 134,
   .weighted 13 11 203 369, .weighted 13 11 31 541,
   .weighted 13 55 8279 301, .weighted 13 55 19 2841,
   .weighted 13 231 33431 2605, .weighted 13 231 83 11929,
   .weighted 858 5 359 16801, .weighted 858 5 239 16921,
   .weighted 11 91 13495 2521, .weighted 11 91 27 3977,
   .weighted 429 7 335 11677, .weighted 429 7 251 11761,
   .weighted 858 7 1007 23017, .weighted 858 7 167 23857]

private def hard840 : List ℕ := [1, 121, 169, 289, 361, 529]

private def liftResidues (m k : ℕ) (cs : List ℕ) : List ℕ :=
  cs.flatMap fun c => (List.range k).map fun j => c + m * j

def remaining9240 : List ℕ :=
  (liftResidues 840 11 hard840).filter fun c => c % 11 != 0 && !(rules9240.any (ResidueRule.matches c))

def remaining120120 : List ℕ :=
  (liftResidues 9240 13 remaining9240).filter fun c =>
    c % 13 != 0 && !(rules120120.any (ResidueRule.matches c))

private theorem rules9240_checked :
    rules9240.all (fun w => w.valid && decide (w.period ∣ 9240)) = true := by decide

private theorem rules120120_checked :
    rules120120.all (fun w => w.valid && decide (w.period ∣ 120120)) = true := by decide

private theorem mem_liftResidues {m k c : ℕ} {cs : List ℕ} (hm : 0 < m)
    (hc : c < m * k) (h : c % m ∈ cs) : c ∈ liftResidues m k cs := by
  apply List.mem_flatMap.mpr
  refine ⟨c % m, h, List.mem_map.mpr ⟨c / m, ?_, Nat.mod_add_div c m⟩⟩
  exact List.mem_range.mpr ((Nat.div_lt_iff_lt_mul hm).mpr (by simpa [Nat.mul_comm] using hc))

private theorem prime_mod_ne_zero_of_lt {p q : ℕ} (hp : p.Prime)
    (hq : 1 < q) (hqp : q < p) : p % q ≠ 0 := by
  intro h
  rcases hp.eq_one_or_self_of_dvd q (Nat.dvd_iff_mod_eq_zero.mpr h) with h | h <;> omega

private theorem es_of_checked_rule {p m : ℕ} {rules : List ResidueRule} (hp : p.Prime)
    (hp4 : p % 4 = 1) (hcheck : rules.all (fun w => w.valid && decide (w.period ∣ m)) = true)
    (hmatch : rules.any (ResidueRule.matches (p % m)) = true) : ES p := by
  obtain ⟨w, hw, hm⟩ := List.any_eq_true.mp hmatch
  have hchecks := List.all_eq_true.mp hcheck w hw
  rw [Bool.and_eq_true] at hchecks
  obtain ⟨hv, hperiod⟩ := hchecks
  have he : (p % m) % w.period = p % w.period :=
    Nat.mod_mod_of_dvd _ (of_decide_eq_true hperiod)
  apply w.sound hp hp4 hv
  simpa only [ResidueRule.matches, he] using hm

theorem es_or_remaining120120 {p : ℕ} (hp : p.Prime) (hp13 : 13 < p)
    (hhard : p % 840 ∈ hard840) : ES p ∨ p % 120120 ∈ remaining120120 := by
  have hp4 : p % 4 = 1 := by
    simp [hard840] at hhard
    rcases hhard with h | h | h | h | h | h <;> omega
  by_cases h9 : rules9240.any (ResidueRule.matches (p % 9240)) = true
  · exact Or.inl (es_of_checked_rule hp hp4 rules9240_checked h9)
  by_cases h12 : rules120120.any (ResidueRule.matches (p % 120120)) = true
  · exact Or.inl (es_of_checked_rule hp hp4 rules120120_checked h12)
  have hs9 : p % 9240 ∈ remaining9240 := by
    unfold remaining9240
    apply List.mem_filter.mpr
    refine ⟨mem_liftResidues (by decide) (show p % 9240 < 9240 from Nat.mod_lt p (by decide)) ?_, ?_⟩
    · rwa [Nat.mod_mod_of_dvd _ (by decide : 840 ∣ 9240)]
    · have h11 := prime_mod_ne_zero_of_lt hp (q := 11) (by decide) (by omega)
      simp [Nat.mod_mod_of_dvd _ (by decide : 11 ∣ 9240), h11, h9]
  right
  unfold remaining120120
  apply List.mem_filter.mpr
  refine ⟨mem_liftResidues (by decide) (show p % 120120 < 120120 from Nat.mod_lt p (by decide)) ?_, ?_⟩
  · rwa [Nat.mod_mod_of_dvd _ (by decide : 9240 ∣ 120120)]
  · have h13 := prime_mod_ne_zero_of_lt hp (q := 13) (by decide) hp13
    simp [Nat.mod_mod_of_dvd _ (by decide : 13 ∣ 120120), h13, h12]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem checked_residue_counts : remaining9240.length = 34 ∧ remaining120120.length = 246 :=
  ⟨by rfl, by rfl⟩

/-- A residue-certified reduction of the ordered conjecture. -/
theorem erdos_242_iff_rigid_remaining120120 :
    (∀ n : ℕ, 2 < n → ∃ x y z : ℕ, 1 ≤ x ∧ x < y ∧ y < z ∧
      (4 / n : ℚ) = 1 / x + 1 / y + 1 / z) ↔
      (∀ p : ℕ, RigidPrime p → p % 120120 ∈ remaining120120 → ES p) := by
  rw [erdos_242_iff_rigid]
  refine ⟨fun h p hp _ => h p hp, ?_⟩
  intro h p hp
  have hhard := hp.2.2.1
  have hp2 := hp.1.two_le
  have hp13 : 13 < p := by rcases hhard with hs | hs | hs | hs | hs | hs <;> omega
  have hh : p % 840 ∈ hard840 := by simpa [hard840] using hhard
  exact (es_or_remaining120120 hp.1 hp13 hh).elim id (h p hp)

/-- In this interval, no sum of two divisors of `x` is a multiple of `r`. -/
private theorem no_unweighted_between_offset_ratios {r x : ℕ}
    (hlo : 4 * x < 3 * r) (hhi : 2 * r < 3 * x) :
    ¬ ∃ e f : ℕ, 0 < e ∧ 0 < f ∧ e ∣ x ∧ f ∣ x ∧ r ∣ e + f := by
  have hx : 0 < x := by omega
  have hr : 0 < r := by omega
  have hxr : x < r := by omega
  have hproper {d : ℕ} (hd : d ∣ x) (hlt : d < x) : 2 * d ≤ x := by
    obtain ⟨t, ht⟩ := hd
    have ht2 : 2 ≤ t := by
      apply Classical.byContradiction
      intro h
      have ht01 : t = 0 ∨ t = 1 := by omega
      rcases ht01 with h0 | h1
      · simp [h0] at ht
        omega
      · simp [h1] at ht
        omega
    rw [ht]
    simpa [mul_comm] using Nat.mul_le_mul_left d ht2
  have hfull {d : ℕ} (hd : d ∣ x) (hd0 : 0 < d) (h : r ∣ x + d) : False := by
    have hle := Nat.le_of_dvd hx hd
    obtain ⟨t, ht⟩ := h
    have ht1 : t = 1 := by
      by_cases hzero : t = 0
      · simp [hzero] at ht
        omega
      · apply Classical.byContradiction
        intro hn
        have hh := Nat.mul_le_mul_left r (show 2 ≤ t by omega)
        omega
    simp [ht1] at ht
    obtain ⟨k, hk⟩ := hd
    have hlo' : 2 * d < x := by omega
    have hhi' : x < 3 * d := by omega
    by_cases hk3 : 3 ≤ k
    · have hh := Nat.mul_le_mul_left d hk3
      omega
    · have hh := Nat.mul_le_mul_left d (show k ≤ 2 by omega)
      omega
  rintro ⟨e, f, he0, hf0, he, hf, hsum⟩
  by_cases heq : e = x
  · exact hfull hf hf0 (heq ▸ hsum)
  by_cases hfq : f = x
  · exact hfull he he0 (by simpa [hfq, add_comm] using hsum)
  have h1 := hproper he (lt_of_le_of_ne (Nat.le_of_dvd hx he) heq)
  have h2 := hproper hf (lt_of_le_of_ne (Nat.le_of_dvd hx hf) hfq)
  have h3 := Nat.le_of_dvd (by omega : 0 < e + f) hsum
  omega

/-- The parameters `(K+1,K,2*K-1)` give a weighted witness at a moving
offset. The interval for this offset excludes every unweighted pair there. -/
private theorem moving_weighted_only_of_parameters {K p a : ℕ} (hK : 12 ≤ K)
    (hp : 5 * K < p) (h : 3 * p + 1 = 4 * a * (K + 1) * (2 * K - 1)) :
    ∃ r x : ℕ, 0 < r ∧ r < p ∧ 4 * x = p + r ∧
      (2 * K - 1) * r = p * (K + 1) + K ∧
      (K + 1) ∣ x ∧ K ∣ x ∧ r ∣ p * (K + 1) + K ∧
      4 * x < 3 * r ∧
      ¬ ∃ e f : ℕ, 0 < e ∧ 0 < f ∧ e ∣ x ∧ f ∣ x ∧ r ∣ e + f := by
  let t := 2 * K - 1
  let x := a * (K + 1) * K
  have ht0 : 0 < t := by dsimp [t]; omega
  have ht : t + (K + 1) = 3 * K := by dsimp [t]; omega
  have hx' : (4 * x) * t = p * t + (p * (K + 1) + K) := by
    calc
      _ = (4 * a * (K + 1) * t) * K := by dsimp [x]; ring
      _ = (3 * p + 1) * K := by rw [h]
      _ = p * (3 * K) + K := by ring
      _ = _ := by rw [← ht]; ring
  have hxp : p < 4 * x := Nat.lt_of_mul_lt_mul_right (by
    rw [hx']
    have hpos : 0 < p * (K + 1) + K := by positivity
    omega)
  let r := 4 * x - p
  have hr : 0 < r := by dsimp [r]; omega
  have hx : 4 * x = p + r := by dsimp [r]; omega
  have hre : t * r = p * (K + 1) + K := by
    rw [hx, Nat.add_mul] at hx'
    rw [mul_comm]
    omega
  have hrp : r < p := by
    have hlt : p * (K + 1) + K < t * p := by
      have ht' : K + 2 ≤ t := by dsimp [t]; omega
      have hmul := Nat.mul_le_mul_right p ht'
      have hrew : (K + 2) * p = p * (K + 1) + p := by ring
      rw [hrew] at hmul
      omega
    exact Nat.lt_of_mul_lt_mul_left (hre.symm ▸ hlt)
  have hlo : 4 * x < 3 * r := by
    rw [hx]
    have ht' : t < 2 * (K + 1) := by dsimp [t]; omega
    have hm := Nat.mul_lt_mul_of_pos_left ht' (show 0 < p by omega)
    have hrew : 2 * (t * r) = 2 * (p * (K + 1)) + 2 * K := by rw [hre]; ring
    have hp2 : p < 2 * r := by
      apply Nat.lt_of_mul_lt_mul_right (a := t)
      calc
        p * t < p * (2 * (K + 1)) := hm
        _ = 2 * (p * (K + 1)) := by ring
        _ < 2 * (t * r) := by omega
        _ = (2 * r) * t := by ring
    omega
  have hhi : 2 * r < 3 * x := by
    have ht' : 5 * (K + 1) + 1 ≤ 3 * t := by dsimp [t]; omega
    have hm := Nat.mul_le_mul_right p ht'
    have hl : (5 * (K + 1) + 1) * p = 5 * (p * (K + 1)) + p := by ring
    have hr' : (3 * t) * p = 3 * (t * p) := by ring
    rw [hl, hr'] at hm
    have hp3 : 5 * r < 3 * p := by
      apply Nat.lt_of_mul_lt_mul_left (a := t)
      calc
        t * (5 * r) = 5 * (t * r) := by ring
        _ = 5 * (p * (K + 1)) + 5 * K := by rw [hre]; ring
        _ < 3 * (t * p) := by omega
        _ = t * (3 * p) := by ring
    omega
  exact ⟨r, x, hr, hrp, hx, hre, ⟨a * K, by dsimp [x]; ring⟩,
    ⟨a * (K + 1), by dsimp [x]; ring⟩, ⟨t, hre.symm.trans (mul_comm t r)⟩,
    hlo, no_unweighted_between_offset_ratios hlo hhi⟩

/-- At the moving offset the only possible divisor for the `p`-multiple
ED1 chart is `1+(r+1)/K`; it would have to divide a constant depending on K. -/
private theorem moving_offset_no_ED1 {p r x K : ℕ} (hp : p.Prime) (hK : 12 ≤ K)
    (hpK : p ≡ 1 [MOD K]) (hbig : 2 * (K * (3 * K ^ 2 + 4 * K)) + 5 * K < p)
    (hr : 0 < r) (hrp : r < p) (hx : 4 * x = p + r) (hlo : 4 * x < 3 * r)
    (hre : (2 * K - 1) * r = p * (K + 1) + K) (hKx : K ∣ x) :
    ¬ ∃ d : ℕ, d ∣ p * x ∧ r ∣ d + 1 := by
  let C := 3 * K ^ 2 + 4 * K
  have hC : 0 < C := by dsimp [C]; positivity
  have hCr : K * C < r := by change 2 * (K * C) + 5 * K < p at hbig; omega
  have hr4 : 4 < r := by
    have hKC := Nat.mul_le_mul_left K (show 1 ≤ C from hC)
    simp only [mul_one] at hKC
    omega
  have hx0 : 0 < x := by omega
  have hKr : K ∣ r + 1 := by
    have hm : K ∣ p + r := by rw [← hx]; exact Dvd.dvd.mul_left hKx 4
    simpa only [add_comm 1 r] using ((hpK.add_right r).dvd_iff (dvd_refl K)).mp hm
  have hcK : r.Coprime K := (Nat.coprime_add_self_right.mpr (Nat.coprime_one_right r)).of_dvd_right
    (by simpa only [add_comm r 1] using hKr)
  obtain ⟨s, hs⟩ := hKr
  let b := s + 1
  have hb : K * b = r + (K + 1) := by dsimp [b]; rw [mul_add, ← hs, mul_one]; omega
  have hbC : C < b := by
    have hlt : K * C < K * s := by rw [← hs]; omega
    have h := Nat.lt_of_mul_lt_mul_left hlt
    dsimp [b]; omega
  have hbr : b < r := by
    have hle := Nat.mul_le_mul_right s (by omega : 2 ≤ K)
    rw [← hs] at hle
    dsimp [b]; omega
  have hbmod : r ∣ p * b + 1 := by
    have he : K * (p * b + 1) = r * (p + (2 * K - 1)) := by
      calc
        _ = p * (K * b) + K := by ring
        _ = p * r + (p * (K + 1) + K) := by rw [hb]; ring
        _ = _ := by rw [← hre]; ring
    exact hcK.dvd_of_dvd_mul_left ⟨_, he⟩
  have hrel : 4 * (K + 1) * x + K = 3 * K * r := by
    calc
      _ = (K + 1) * (4 * x) + K := by ring
      _ = (K + 1) * r + (p * (K + 1) + K) := by rw [hx]; ring
      _ = ((K + 1) + (2 * K - 1)) * r := by rw [← hre]; ring
      _ = _ := by congr 1 <;> omega
  have hXC : 4 * (K + 1) * x + C = 3 * K ^ 2 * b := by
    calc
      _ = (4 * (K + 1) * x + K) + 3 * K * (K + 1) := by dsimp only [C]; ring
      _ = 3 * K * (r + (K + 1)) := by rw [hrel]; ring
      _ = _ := by rw [← hb]; ring
  rintro ⟨d, hd, hdiv⟩
  obtain ⟨c, e, hcp, hex, rfl⟩ := exists_dvd_and_dvd_of_dvd_mul hd
  have hel := Nat.le_of_dvd hx0 hex
  rcases hp.eq_one_or_self_of_dvd c hcp with h | h
  · rw [h, one_mul] at hdiv
    exact (not_lt_of_ge (Nat.le_of_dvd (by omega) hdiv)) (by omega)
  · rw [h] at hdiv
    have hm : p * e ≡ p * b [MOD r] := Nat.ModEq.add_right_cancel' 1
      (hdiv.modEq_zero_nat.trans hbmod.zero_modEq_nat)
    have hcop : r.Coprime p := (Nat.coprime_of_lt_prime hr hrp hp).symm
    have heq := Nat.ModEq.cancel_left_of_coprime hcop.gcd_eq_one hm
    have he : e = b := by
      unfold Nat.ModEq at heq
      rw [Nat.mod_eq_of_lt (by omega : e < r), Nat.mod_eq_of_lt hbr] at heq
      exact heq
    have h1 : b ∣ 4 * (K + 1) * x := Dvd.dvd.mul_left (he ▸ hex) _
    have h2 : b ∣ 4 * (K + 1) * x + C := by rw [hXC]; exact Nat.dvd_mul_left b _
    exact (not_lt_of_ge (Nat.le_of_dvd hC ((Nat.dvd_add_iff_right h1).mpr h2))) hbC

/-- The particular moving parameters are not globally rigid when `M` is
even: the multiplier `6*M-1` gives a shift witness at a different offset. -/
theorem moving_weighted_parameters_not_rigid {M p a : ℕ} (hM : 4 ≤ M)
    (heven : Even M) (h : 3 * p + 1 = 4 * a * (3 * M + 1) * (6 * M - 1)) :
    ¬ RigidPrime p := by
  intro hp
  let α := M / 2
  let t := 6 * M - 1
  have hα : 0 < α := by dsimp [α]; omega
  have hMα : M = 2 * α := by
    have hm := Nat.even_iff.mp heven
    dsimp [α]
    omega
  have ht0 : 0 < t := by dsimp [t]; omega
  have ht3 : t % 3 = 2 := by dsimp [t]; omega
  have hc : t.Coprime 3 := by
    apply Nat.coprime_of_dvd
    intro q hq hqt hq3
    have he : q = 3 :=
      ((show Nat.Prime 3 by decide).eq_one_or_self_of_dvd q hq3).resolve_left hq.ne_one
    subst q
    have hz := Nat.mod_eq_zero_of_dvd hqt
    omega
  have hd : t ∣ 3 * p + 1 := ⟨4 * a * (3 * M + 1), by rw [h]; dsimp only [t]; ring⟩
  have he : 3 * (p + 4 * α) = (3 * p + 1) + t := by dsimp only [t]; omega
  have hd' : t ∣ p + 4 * α := hc.dvd_of_dvd_mul_left (he ▸ Nat.dvd_add hd (dvd_refl t))
  have hs : 4 * α ∣ t + 1 := ⟨3, by dsimp only [t]; omega⟩
  exact hp.2.2.2.1 α t hα hd'
    (mod_eq_sub_one_of_succ_mod_eq_zero (by omega) (Nat.mod_eq_zero_of_dvd hs))

/-- In every progression `1 mod M`, arbitrarily large primes have a
moving weighted offset with neither an unweighted pair nor an ED1 witness
at that offset. Other offsets are not constrained. -/
theorem arbitrarily_large_primes_with_moving_weighted_no_local_ED1 {M : ℕ} (hM : 4 ≤ M)
    (N : ℕ) :
    ∃ p r x : ℕ, p.Prime ∧ N < p ∧ p ≡ 1 [MOD 3 * M] ∧
      0 < r ∧ r < p ∧ 4 * x = p + r ∧
      (6 * M - 1) * r = p * (3 * M + 1) + 3 * M ∧
      (3 * M + 1) ∣ x ∧ (3 * M) ∣ x ∧ r ∣ p * (3 * M + 1) + 3 * M ∧
      (¬ ∃ e f : ℕ, 0 < e ∧ 0 < f ∧ e ∣ x ∧ f ∣ x ∧ r ∣ e + f) ∧
      (¬ ∃ d : ℕ, d ∣ p * x ∧ r ∣ d + 1) ∧ ES p := by
  let K := 3 * M
  let u := K + 1
  let t := 2 * K - 1
  let c := 4 * K * M - 1
  let b := 1 + (4 * K) * c
  let L := (4 * K) * (u * t)
  let B := 2 * (K * (3 * K ^ 2 + 4 * K)) + 5 * K
  have hK : 12 ≤ K := by dsimp [K]; omega
  have hK3 : 1 ≤ 2 * K := by omega
  have ht : 0 < t := by dsimp [t]; omega
  have hu : 0 < u := by dsimp [u]; omega
  have hc : 1 ≤ 4 * K * M := Nat.succ_le_of_lt
    (Nat.mul_pos (Nat.mul_pos (by decide) (by omega)) (by omega))
  have hb : 3 * b + 1 = 4 * t * u * t := by
    calc
      _ = 4 * (1 + 3 * K * c) := by dsimp only [b]; ring
      _ = _ := by
        dsimp only [c, u, t]
        zify [hc, hK3]
        have hk : (K : ℤ) = 3 * (M : ℤ) := by exact_mod_cast (show K = 3 * M from rfl)
        rw [hk]
        ring
  have hcopM : b.Coprime (4 * K) := by
    apply Nat.coprime_of_dvd
    intro q hq hqb hqM
    have hd : q ∣ (4 * K) * c := Dvd.dvd.mul_right hqM c
    have he : q ∣ 1 + (4 * K) * c := hqb
    exact hq.not_dvd_one ((Nat.dvd_add_iff_left hd).mpr he)
  have hcoput : b.Coprime (u * t) := by
    apply Nat.coprime_of_dvd
    intro q hq hqb hqut
    have hd : q ∣ 3 * b := Dvd.dvd.mul_left hqb 3
    have he : q ∣ 3 * b + 1 := by
      rw [hb, mul_assoc]
      exact Dvd.dvd.mul_left hqut (4 * t)
    exact hq.not_dvd_one ((Nat.dvd_add_iff_right hd).mpr he)
  have hL : 0 < L := by dsimp [L]; positivity
  letI : NeZero L := ⟨hL.ne'⟩
  have hbu : IsUnit (b : ZMod L) :=
    (ZMod.isUnit_iff_coprime _ _).mpr (hcopM.mul_right hcoput)
  obtain ⟨p, hpbound, hp, hpb⟩ := Nat.forall_exists_prime_gt_and_eq_mod hbu (max N B)
  have hpm := (ZMod.natCast_eq_natCast_iff p b L).mp hpb
  have hN : N < p := (le_max_left _ _).trans_lt hpbound
  have hbig : B < p := (le_max_right _ _).trans_lt hpbound
  have hP : 5 * K < p := by dsimp only [B] at hbig; omega
  have hML : K ∣ L := ⟨4 * (u * t), by dsimp [L]; ring⟩
  have hbp : b ≡ 1 [MOD K] := by
    have hdiv : K ∣ (4 * K) * c := ⟨4 * c, by ring⟩
    change 1 + (4 * K) * c ≡ 1 [MOD K]
    simpa using hdiv.modEq_zero_nat.add_left 1
  have hpM : p ≡ 1 [MOD K] := (hpm.of_dvd hML).trans hbp
  have hD : 4 * u * t ∣ L := ⟨K, by dsimp [L]; ring⟩
  have hbD : 4 * u * t ∣ 3 * b + 1 := ⟨t, by rw [hb]; ring⟩
  have hd : 4 * u * t ∣ 3 * p + 1 :=
    ((((hpm.of_dvd hD).mul_left 3).add_right 1).dvd_iff (dvd_refl (4 * u * t))).mpr hbD
  obtain ⟨a, ha⟩ := hd
  have he : 3 * p + 1 = 4 * a * (K + 1) * (2 * K - 1) := by rw [ha]; dsimp [u, t]; ring
  obtain ⟨r, x, hr, hrp, hx, hre, huX, htX, hw, hlo, hn⟩ :=
    moving_weighted_only_of_parameters hK hP he
  have hned1 := moving_offset_no_ED1 hp hK hpM hbig hr hrp hx hlo hre htX
  have hes := es_divisor_pair p r x (p * (K + 1)) K hp.pos hr hx (Nat.mul_pos hp.pos hu)
    (by omega) (Nat.mul_dvd_mul (dvd_refl p) huX) (Dvd.dvd.mul_left htX p) hw
  have hK6 : 2 * K = 6 * M := by dsimp [K]; ring
  rw [hK6] at hre
  exact ⟨p, r, x, hp, hN, hpM, hr, hrp, hx, hre, huX, htX, hw, hn, hned1, hes⟩

/-- The moving-weighted construction projected to the original progression. -/
theorem arbitrarily_large_primes_with_moving_weighted_only {M : ℕ} (hM : 4 ≤ M)
    (N : ℕ) :
    ∃ p r x : ℕ, p.Prime ∧ N < p ∧ p ≡ 1 [MOD M] ∧
      0 < r ∧ r < p ∧ 4 * x = p + r ∧
      (6 * M - 1) * r = p * (3 * M + 1) + 3 * M ∧
      (3 * M + 1) ∣ x ∧ (3 * M) ∣ x ∧ r ∣ p * (3 * M + 1) + 3 * M ∧
      (¬ ∃ e f : ℕ, 0 < e ∧ 0 < f ∧ e ∣ x ∧ f ∣ x ∧ r ∣ e + f) ∧ ES p := by
  obtain ⟨p, r, x, hp, hN, hpM, hr, hrp, hx, hre, hu, hv, hw, hn, _, hes⟩ :=
    arbitrarily_large_primes_with_moving_weighted_no_local_ED1 hM N
  exact ⟨p, r, x, hp, hN, hpM.of_dvd (Nat.dvd_mul_left M 3),
    hr, hrp, hx, hre, hu, hv, hw, hn, hes⟩

/-- Every reduced progression compatible with `1 mod 4` contains arbitrarily
large primes with a single short-offset divisor satisfying both branches. -/
theorem arbitrarily_large_primes_with_both_branches
    {M c : ℕ} (h4 : 4 ∣ M) (hc : c < M) (hc4 : c % 4 = 1) (hcM : c.Coprime M)
    (N : ℕ) :
    ∃ p r x d : ℕ, p.Prime ∧ N < p ∧ p ≡ c [MOD M] ∧
      0 < r ∧ r < p ∧ 4 * x = p + r ∧ 0 < d ∧ d ∣ x ^ 2 ∧
      r ∣ x + d ∧ r ∣ 4 * d + 1 ∧ ES p := by
  -- Set K = 3*r-1 with r = M-c. Choose p = -r mod M*K and p = 1 mod r.
  let r := M - c
  have hcr : c + r = M := by dsimp [r]; omega
  have hM4 : M % 4 = 0 := Nat.dvd_iff_mod_eq_zero.mp h4
  have hr4 : r % 4 = 3 := by omega
  have hr0 : 0 < r := by omega
  let K := 3 * r - 1
  have hK : K + 1 = 3 * r := by dsimp [K]; omega
  have hK0 : 0 < K := by omega
  have hrK : r.Coprime K := by
    apply Nat.coprime_of_dvd
    intro q hq hqr hqK
    have hh : q ∣ K + 1 := by rw [hK]; exact Dvd.dvd.mul_left hqr 3
    exact hq.not_dvd_one ((Nat.dvd_add_iff_right hqK).mpr hh)
  have hrM : r.Coprime M := (Nat.coprime_self_sub_left hc.le).mpr hcM
  let L := M * K
  have hLr : L.Coprime r := (hrM.mul_right hrK).symm
  have hrL : r ≤ L := by
    have hm := Nat.mul_le_mul_left M (show 1 ≤ K by omega)
    simpa only [mul_one] using (show r ≤ M by omega).trans (by simpa only [mul_one] using hm)
  have hLb : (L - r).Coprime L := (Nat.coprime_self_sub_left hrL).mpr hLr.symm
  let b := Nat.chineseRemainder hLr (L - r) 1
  have hbL : b.val.Coprime L := by
    change b.val.gcd L = 1
    rw [b.prop.1.gcd_eq]
    exact hLb.gcd_eq_one
  have hbr : b.val.Coprime r := by
    change b.val.gcd r = 1
    rw [b.prop.2.gcd_eq]
    exact Nat.gcd_one_left r
  have hL0 : 0 < L := Nat.mul_pos (by omega) hK0
  letI : NeZero (L * r) := ⟨(Nat.mul_pos hL0 hr0).ne'⟩
  have hunit : IsUnit (b.val : ZMod (L * r)) :=
    (ZMod.isUnit_iff_coprime _ _).mpr (hbL.mul_right hbr)
  obtain ⟨p, hlarge, hp, hbp⟩ := Nat.forall_exists_prime_gt_and_eq_mod hunit (max N r)
  have hpm := (ZMod.natCast_eq_natCast_iff p b.val (L * r)).mp hbp
  have hpL : p ≡ L - r [MOD L] :=
    (hpm.of_dvd (Nat.dvd_mul_right L r)).trans b.prop.1
  have hpr : p ≡ 1 [MOD r] :=
    (hpm.of_dvd (Nat.dvd_mul_left r L)).trans b.prop.2
  have hpL' : p + r ≡ L [MOD L] := by
    have he : L - r + r = L := by omega
    simpa only [he] using hpL.add_right r
  have hpc : p ≡ c [MOD M] := by
    have hM' : M ∣ L := Nat.dvd_mul_right M K
    have he : L ≡ c + r [MOD M] := by
      rw [hcr]
      exact hM'.modEq_zero_nat.trans (dvd_refl M).zero_modEq_nat
    exact ((hpL'.of_dvd hM').trans he).add_right_cancel' r
  have hdiv : K ∣ p + r := by
    have hL' : L ∣ p + r := Nat.modEq_zero_iff_dvd.mp
      (hpL'.trans (dvd_refl L).modEq_zero_nat)
    exact (Nat.dvd_mul_left K M).trans hL'
  obtain ⟨v, hv⟩ := hdiv
  let a := K / 4
  have hak : 4 * a = K := by dsimp [a]; omega
  have ha0 : 0 < a := by omega
  let x := a * v
  have hx : 4 * x = p + r := by dsimp [x]; rw [← mul_assoc, hak, hv]
  have hx0 : 0 < x := by omega
  have hsv : p + v + r = 3 * r * v := by
    calc
      _ = (p + r) + v := by ring
      _ = (K + 1) * v := by rw [hv]; ring
      _ = _ := by rw [hK]
  have hrv : r ∣ p + v :=
    (Nat.dvd_add_iff_left (dvd_refl r)).mpr ⟨3 * v, by rw [hsv]; ring⟩
  have hv1 : r ∣ 1 + v := ((hpr.add_right v).dvd_iff (dvd_refl r)).mp hrv
  have hplain : r ∣ x + a := by
    have he : x + a = a * (1 + v) := by dsimp [x]; ring
    rw [he]
    exact Dvd.dvd.mul_left hv1 a
  have hweighted : r ∣ 4 * a + 1 := ⟨3, by rw [hak, hK, Nat.mul_comm]⟩
  have hd : a ∣ x ^ 2 :=
    (Nat.dvd_mul_right a v).trans ⟨x, by rw [pow_two]⟩
  have hp4 : p % 4 = 1 := calc
    p % 4 = c % 4 := hpc.of_dvd h4
    _ = 1 := hc4
  have hrp : r < p := (le_max_right N r).trans_lt hlarge
  have hes := (ES_iff_short_offset_branches hp hp4).mpr
    ⟨r, x, a, hr0, hrp, hx, ha0, hd, Or.inl hplain⟩
  exact ⟨p, r, x, a, hp, (le_max_left N r).trans_lt hlarge, hpc,
    hr0, hrp, hx, ha0, hd, hplain, hweighted, hes⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem remaining120120_reduced :
    remaining120120.all
      (fun c => decide (c < 120120 ∧ c % 4 = 1 ∧ c.Coprime 120120)) = true := by
  rfl

theorem remaining120120_has_arbitrarily_large_solutions {c : ℕ}
    (hc : c ∈ remaining120120) (N : ℕ) :
    ∃ p r x d : ℕ, p.Prime ∧ N < p ∧ p % 120120 = c ∧
      0 < r ∧ r < p ∧ 4 * x = p + r ∧ 0 < d ∧ d ∣ x ^ 2 ∧
      r ∣ x + d ∧ r ∣ 4 * d + 1 ∧ ES p := by
  obtain ⟨hclt, hc4, hcM⟩ := of_decide_eq_true (List.all_eq_true.mp remaining120120_reduced c hc)
  obtain ⟨p, r, x, d, hp, hN, hm, h⟩ :=
    arbitrarily_large_primes_with_both_branches (by decide : 4 ∣ 120120) hclt hc4 hcM N
  have hmod : p % 120120 = c := calc
    p % 120120 = c % 120120 := hm
    _ = c := Nat.mod_eq_of_lt hclt
  exact ⟨p, r, x, d, hp, hN, hmod, h⟩

/-- Simultaneous witnesses force the offset to divide `p-1`. This extra
restriction is not required when only one branch is used. -/
theorem simultaneous_offset_iff {p r x d : ℕ}
    (hp4 : p % 4 = 1) (hx : 4 * x = p + r) :
    (r ∣ x + d ∧ r ∣ 4 * d + 1) ↔ (r ∣ p - 1 ∧ r ∣ 4 * d + 1) := by
  have hr4 : r % 4 = 3 := by omega
  have hcop2 : (2 : ℕ).Coprime r := Nat.prime_two.coprime_iff_not_dvd.mpr (by
    intro h
    have := Nat.dvd_iff_mod_eq_zero.mp h
    omega)
  have hcop4 : r.Coprime 4 := hcop2.symm.pow_right 2
  have he : 4 * (x + d) = (p - 1) + (4 * d + 1) + r := by
    rw [Nat.mul_add, hx]
    omega
  constructor
  · rintro ⟨h, hw⟩
    have h4 := Dvd.dvd.mul_left h 4
    rw [he] at h4
    exact ⟨(Nat.dvd_add_iff_left hw).mpr
      ((Nat.dvd_add_iff_left (dvd_refl r)).mpr h4), hw⟩
  · rintro ⟨h, hw⟩
    have h4 : r ∣ 4 * (x + d) := by
      rw [he]
      exact (h.add hw).add (dvd_refl r)
    exact ⟨hcop4.dvd_of_dvd_mul_left h4, hw⟩

private theorem simultaneous_offset_candidates5569 {r : ℕ} (hr4 : r % 4 = 3)
    (hd : r ∣ 5568) : r = 3 ∨ r = 87 := by
  have hcop2 : (2 : ℕ).Coprime r := Nat.prime_two.coprime_iff_not_dvd.mpr (by
    intro h
    have := Nat.dvd_iff_mod_eq_zero.mp h
    omega)
  change r ∣ 2 ^ 6 * (3 * 29) at hd
  obtain ⟨a, b, ha, hb, rfl⟩ := exists_dvd_and_dvd_of_dvd_mul
    ((hcop2.symm.pow_right 6).dvd_of_dvd_mul_left hd)
  rcases (show Nat.Prime 3 by decide).eq_one_or_self_of_dvd a ha with ha' | ha' <;>
    rcases (show Nat.Prime 29 by decide).eq_one_or_self_of_dvd b hb with hb' | hb' <;>
    subst a <;> subst b <;> norm_num at hr4 ⊢

private theorem no_weighted5569_offset3 {d : ℕ} (hd : d ∣ 1393 ^ 2) :
    ¬ (3 : ℕ) ∣ 4 * d + 1 := by
  intro hs
  change d ∣ 7 ^ 2 * 199 ^ 2 at hd
  obtain ⟨a, b, ha, hb, rfl⟩ := exists_dvd_and_dvd_of_dvd_mul hd
  obtain ⟨i, hi, rfl⟩ := (Nat.dvd_prime_pow (show Nat.Prime 7 by decide)).mp ha
  obtain ⟨j, hj, rfl⟩ := (Nat.dvd_prime_pow (show Nat.Prime 199 by norm_num)).mp hb
  interval_cases i <;> interval_cases j <;> norm_num at hs

private theorem no_weighted5569_offset87 {d : ℕ} (hd : d ∣ 1414 ^ 2) :
    ¬ (87 : ℕ) ∣ 4 * d + 1 := by
  intro hs
  change d ∣ 2 ^ 2 * (7 ^ 2 * 101 ^ 2) at hd
  obtain ⟨a, b, ha, hb, rfl⟩ := exists_dvd_and_dvd_of_dvd_mul hd
  obtain ⟨c, e, hc, he, rfl⟩ := exists_dvd_and_dvd_of_dvd_mul hb
  obtain ⟨i, hi, rfl⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp ha
  obtain ⟨j, hj, rfl⟩ := (Nat.dvd_prime_pow (show Nat.Prime 7 by decide)).mp hc
  obtain ⟨k, hk, rfl⟩ := (Nat.dvd_prime_pow (show Nat.Prime 101 by norm_num)).mp he
  interval_cases i <;> interval_cases j <;> interval_cases k <;> norm_num at hs

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
/-- A prime in the current residue sieve has a solution but no simultaneous
witness, even if the offset and divisor are unrestricted. -/
theorem no_simultaneous_witness_5569 :
    (5569 : ℕ).Prime ∧ 5569 % 120120 ∈ remaining120120 ∧ ES 5569 ∧
      ¬ ∃ r x d : ℕ, 4 * x = 5569 + r ∧ d ∣ x ^ 2 ∧
        r ∣ x + d ∧ r ∣ 4 * d + 1 := by
  have hp : Nat.Prime 5569 := by norm_num
  have hmem : 5569 % 120120 ∈ remaining120120 := by decide
  have hES : ES 5569 := (ES_iff_short_offset_branches hp (by decide)).mpr
    ⟨7, 1394, 34, by decide, by decide, by decide, by decide, by decide, Or.inl (by decide)⟩
  refine ⟨hp, hmem, hES, ?_⟩
  rintro ⟨r, x, d, hx, hd, hu, hw⟩
  have hr4 : r % 4 = 3 := by omega
  obtain ⟨hr, _⟩ := (simultaneous_offset_iff (by decide : 5569 % 4 = 1) hx).mp ⟨hu, hw⟩
  rcases simultaneous_offset_candidates5569 hr4 hr with rfl | rfl
  · have hx' : x = 1393 := by omega
    subst x
    exact no_weighted5569_offset3 hd hw
  · have hx' : x = 1414 := by omega
    subst x
    exact no_weighted5569_offset87 hd hw

/-- At a prime offset Euclid's lemma makes a single product test exact. -/
theorem prime_offset_product_iff {r x d : ℕ} (hr : r.Prime) :
    (r ∣ (x + d) * (4 * d + 1)) ↔ (r ∣ x + d ∨ r ∣ 4 * d + 1) :=
  hr.dvd_mul

/-- The same product test is exact at a prime-power offset if its prime
does not divide `p-1`, so the two factors cannot split its valuation. -/
theorem prime_power_offset_product_iff {p q k x d : ℕ}
    (hq : q.Prime) (hk : 0 < k) (hp : 0 < p) (hn : ¬ q ∣ p - 1)
    (hx : 4 * x = p + q ^ k) :
    (q ^ k ∣ (x + d) * (4 * d + 1)) ↔ (q ^ k ∣ x + d ∨ q ^ k ∣ 4 * d + 1) := by
  have hqk : q ∣ q ^ k := dvd_pow_self q hk.ne'
  have he : 4 * (x + d) = (p - 1) + (4 * d + 1) + q ^ k := by
    rw [Nat.mul_add, hx]
    omega
  constructor
  · intro h
    by_cases hqA : q ∣ x + d
    · have hqB : ¬ q ∣ 4 * d + 1 := by
        intro hb
        have h4 := Dvd.dvd.mul_left hqA 4
        rw [he] at h4
        exact hn ((Nat.dvd_add_iff_left hb).mpr ((Nat.dvd_add_iff_left hqk).mpr h4))
      exact Or.inl (((hq.coprime_iff_not_dvd.mpr hqB).pow_left k).dvd_of_dvd_mul_right h)
    · exact Or.inr (((hq.coprime_iff_not_dvd.mpr hqA).pow_left k).dvd_of_dvd_mul_left h)
  · rintro (h | h)
    · exact Dvd.dvd.mul_right h _
    · exact Dvd.dvd.mul_left h _

/-- A short prime-power offset produces a solution with a single product test. -/
theorem ES_of_short_prime_power_product {p q k x d : ℕ}
    (hp : p.Prime) (hp4 : p % 4 = 1) (hq : q.Prime) (hk : 0 < k)
    (hb : q ^ k < p) (hx : 4 * x = p + q ^ k)
    (hd : 0 < d) (hsq : d ∣ x ^ 2)
    (hn : k = 1 ∨ ¬ q ∣ p - 1)
    (h : q ^ k ∣ (x + d) * (4 * d + 1)) : ES p := by
  apply (ES_iff_short_offset_branches hp hp4).mpr
  refine ⟨q ^ k, x, d, pow_pos hq.pos _, hb, hx, hd, hsq, ?_⟩
  rcases hn with rfl | hn
  · simpa only [pow_one] using (prime_offset_product_iff hq).mp (by simpa only [pow_one] using h)
  · exact (prime_power_offset_product_iff hq hk hp.pos hn hx).mp h

/-- A composite offset can divide the product even though neither branch
admits any square divisor at that offset, even with `gcd(r,p-1)=1`. -/
theorem product_false_positive_5569_offset55 :
    (Nat.Coprime 55 (5569 - 1) ∧ 4 * 1406 = 5569 + 55) ∧
      (∃ d : ℕ, 0 < d ∧ d ∣ 1406 ^ 2 ∧ 55 ∣ (1406 + d) * (4 * d + 1)) ∧
      ¬ ∃ d : ℕ, d ∣ 1406 ^ 2 ∧ (55 ∣ 1406 + d ∨ 55 ∣ 4 * d + 1) := by
  refine ⟨⟨by decide, by decide⟩, ⟨19, by decide, by decide, by decide⟩, ?_⟩
  rintro ⟨d, hd, h⟩
  change d ∣ 2 ^ 2 * (19 ^ 2 * 37 ^ 2) at hd
  obtain ⟨a, b, ha, hb, rfl⟩ := exists_dvd_and_dvd_of_dvd_mul hd
  obtain ⟨c, e, hc, he, rfl⟩ := exists_dvd_and_dvd_of_dvd_mul hb
  obtain ⟨i, hi, rfl⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp ha
  obtain ⟨j, hj, rfl⟩ := (Nat.dvd_prime_pow (show Nat.Prime 19 by decide)).mp hc
  obtain ⟨k, hk, rfl⟩ := (Nat.dvd_prime_pow (show Nat.Prime 37 by decide)).mp he
  interval_cases i <;> interval_cases j <;> interval_cases k <;> norm_num at h

-- Entries are aligned with `remaining120120`: `(r,d)` is a short-offset
-- witness, or `(q,0)` gives a proper factor; `(0,0)` handles the entry 1.
private def block120120Certificates : List (ℕ × ℕ) :=
  [(0, 0), (19, 125), (19, 0), (23, 0), (47, 0), (3, 83), (29, 0), (11, 151), (11, 129),
   (7, 166), (29, 0), (139, 0), (103, 0), (23, 0), (11, 129), (7, 47), (11, 73), (3, 17),
   (41, 0), (67, 0), (11, 19), (239, 0), (3, 47), (37, 0), (277, 0), (31, 0), (7, 19),
   (83, 0), (149, 0), (23, 36), (151, 0), (3, 29), (3, 23), (61, 0), (127, 0), (109, 0),
   (71, 0), (43, 0), (181, 0), (31, 0), (113, 0), (281, 0), (193, 0), (3, 149), (19, 5),
   (11, 153), (211, 0), (251, 0), (17, 0), (257, 0), (31, 116), (3, 23), (31, 0), (101, 0),
   (23, 0), (19, 175), (41, 0), (103, 0), (89, 0), (19, 0), (109, 0), (7, 19), (199, 0),
   (241, 0), (7, 17), (239, 0), (3, 29), (59, 0), (3, 17), (41, 0), (11, 41), (11, 19),
   (17, 0), (23, 0), (31, 0), (71, 0), (151, 0), (179, 0), (19, 0), (7, 19), (31, 21878),
   (311, 0), (3, 83), (19, 5), (31, 0), (3, 71), (11, 173), (11, 19), (3, 53), (11, 2042829),
   (23, 2), (269, 0), (7, 17), (19, 25), (53, 0), (97, 0), (167, 0), (107, 0), (19, 1),
   (23, 17), (23, 0), (15, 71), (23, 16), (43, 0), (29, 0), (197, 0), (3, 41), (19, 2179447),
   (17, 0), (307, 0), (37, 0), (31, 1), (31, 0), (3, 17), (31, 674), (293, 0), (17, 0),
   (337, 0), (113, 0), (23, 2), (223, 0), (109, 0), (41, 0), (251, 0), (191, 0), (83, 0),
   (127, 0), (53, 0), (19, 71), (3, 29), (3, 89), (19, 671), (23, 2), (17, 0), (137, 0),
   (193, 0), (3, 59), (7, 31), (59, 0), (3, 17), (53, 0), (61, 0), (11, 19), (31, 0),
   (277, 0), (19, 0), (23, 0), (67, 0), (7, 17), (31, 0), (15, 59), (263, 0), (3, 17),
   (11, 261), (73, 0), (17, 0), (11, 19), (227, 0), (3, 23), (19, 0), (3, 53), (19, 0),
   (157, 0), (17, 0), (7, 17), (283, 0), (241, 0), (67, 0), (19, 0), (19, 65), (83, 0),
   (3, 17), (41, 0), (59, 0), (17, 0), (7, 41), (11, 59), (7, 61), (3, 17), (27, 209),
   (11, 81), (61, 0), (149, 0), (17, 0), (11, 19), (3, 47), (19, 0), (3, 53), (79, 0),
   (229, 0), (31, 116), (19, 0), (7, 19), (19, 5), (173, 0), (89, 0), (131, 0), (37, 0),
   (7, 89), (79, 0), (15, 236), (331, 0), (59, 21), (11, 51), (47, 0), (191, 0), (17, 0),
   (19, 0), (271, 0), (89, 0), (113, 0), (23, 0), (15, 29), (23, 6), (97, 0), (61, 0),
   (19, 0), (3, 23), (37, 0), (103, 0), (23, 3), (19, 14207), (257, 0), (137, 0), (239, 0),
   (47, 0), (107, 0), (173, 0), (7, 34), (23, 16), (7, 62), (29, 0), (7, 34), (7, 62),
   (3, 29), (19, 11), (23, 4), (7, 47), (313, 0), (3, 17), (163, 0), (19, 0), (233, 0),
   (3, 29), (317, 0), (197, 0)]

private def block120120Entries : List (ℕ × (ℕ × ℕ)) :=
  remaining120120.zip block120120Certificates

private def block120120EntryValid (e : ℕ × (ℕ × ℕ)) : Bool :=
  let (p, r, d) := e
  if d = 0 then
    decide (p < 2 ∨ 1 < r ∧ r < p ∧ r ∣ p)
  else
    let x := (p + r) / 4
    decide (0 < r ∧ r < p ∧ 4 * x = p + r ∧
      0 < d ∧ d ∣ x ^ 2 ∧ (r ∣ x + d ∨ r ∣ 4 * d + 1))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem block120120_checked :
    block120120Entries.map Prod.fst = remaining120120 ∧
      block120120Entries.all block120120EntryValid = true := ⟨by rfl, by rfl⟩

private theorem ES_of_prime_in_block120120 {p : ℕ} (hp : p.Prime) (hp4 : p % 4 = 1)
    (hm : p ∈ remaining120120) : ES p := by
  have hm' : p ∈ block120120Entries.map Prod.fst := by
    rwa [block120120_checked.1]
  obtain ⟨⟨n, r, d⟩, hn, he⟩ := List.mem_map.mp hm'
  change n = p at he
  subst n
  have hv := List.all_eq_true.mp block120120_checked.2 (p, r, d) hn
  by_cases hd : d = 0
  · have hh : p < 2 ∨ 1 < r ∧ r < p ∧ r ∣ p := by
      simp only [block120120EntryValid, if_pos hd] at hv
      exact of_decide_eq_true hv
    rcases hh with hh | ⟨hr, hrp, hrd⟩
    · exact (not_lt_of_ge hp.two_le hh).elim
    · rcases hp.eq_one_or_self_of_dvd r hrd with he | he <;> omega
  · let x := (p + r) / 4
    have hh : 0 < r ∧ r < p ∧ 4 * x = p + r ∧
        0 < d ∧ d ∣ x ^ 2 ∧ (r ∣ x + d ∨ r ∣ 4 * d + 1) := by
      simp only [block120120EntryValid, if_neg hd] at hv
      exact of_decide_eq_true hv
    exact (ES_iff_short_offset_branches hp hp4).mpr ⟨r, x, d, hh⟩

theorem ES_prime_lt_120120 {p : ℕ} (hp : p.Prime) (hbound : p < 120120) : ES p := by
  rcases ES_prime_or_rigid p hp with h | hr
  · exact h
  have hhard := hr.2.2.1
  have hp2 := hp.two_le
  have hp13 : 13 < p := by rcases hhard with h | h | h | h | h | h <;> omega
  have hp4 : p % 4 = 1 := by rcases hhard with h | h | h | h | h | h <;> omega
  have hm : p % 840 ∈ hard840 := by simpa [hard840] using hhard
  rcases es_or_remaining120120 hp hp13 hm with h | h
  · exact h
  · rw [Nat.mod_eq_of_lt hbound] at h
    exact ES_of_prime_in_block120120 hp hp4 h

/-- The original distinct-denominator statement holds below 120120. -/
theorem erdos_242_lt_120120 (n : ℕ) (hn : 2 < n) (hb : n < 120120) :
    ∃ x y z : ℕ, 1 ≤ x ∧ x < y ∧ y < z ∧
      (4 / n : ℚ) = 1 / x + 1 / y + 1 / z := by
  apply ES_ordered hn
  let p := n.minFac
  have hp : p.Prime := Nat.minFac_prime (by omega)
  have hpd : p ∣ n := Nat.minFac_dvd n
  have hpn : p ≤ n := Nat.le_of_dvd (by omega) hpd
  obtain ⟨k, hk⟩ := hpd
  have hk0 : 0 < k := Nat.pos_of_ne_zero (fun h => by rw [h, mul_zero] at hk; omega)
  rw [hk]
  exact ES_scale (ES_prime_lt_120120 hp (hpn.trans_lt hb)) hp.pos hk0

/-- Every prime factor of a counterexample lies beyond the certified block. -/
theorem exceptional_prime_factor_ge_block {n q : ℕ} (hn : 1 < n) (hno : ¬ ES n)
    (hq : q.Prime) (hqd : q ∣ n) : 120120 ≤ q := by
  obtain ⟨a, ha⟩ := hqd
  have ha0 : 0 < a := Nat.pos_of_ne_zero (fun h => by simp [h] at ha; omega)
  apply Nat.le_of_not_gt
  intro hlt
  exact hno (ha ▸ ES_scale (ES_prime_lt_120120 hq hlt) hq.pos ha0)

theorem exceptional_coprime_block_factorial {n : ℕ} (hn : 1 < n) (hno : ¬ ES n) :
    n.Coprime (120119 : ℕ).factorial := by
  have hp : n.minFac.Prime := Nat.minFac_prime (by omega)
  have hge := exceptional_prime_factor_ge_block hn hno hp (Nat.minFac_dvd n)
  exact (Nat.coprime_factorial_iff (by omega)).mpr (by omega)

/-- The prime block also certifies every composite input below its square. -/
theorem erdos_242_composite_lt_block_square {n : ℕ} (hn : 2 < n) (hc : ¬ n.Prime)
    (hbound : n < (120120 : ℕ) ^ 2) :
    ∃ x y z : ℕ, 1 ≤ x ∧ x < y ∧ y < z ∧
      (4 / n : ℚ) = 1 / x + 1 / y + 1 / z := by
  apply ES_ordered hn
  apply Classical.byContradiction
  intro hno
  have hp : n.minFac.Prime := Nat.minFac_prime (by omega)
  have hge := exceptional_prime_factor_ge_block (by omega) hno hp (Nat.minFac_dvd n)
  exact (not_le_of_gt hbound)
    ((Nat.pow_le_pow_left hge 2).trans (Nat.minFac_sq_le_self (by omega) hc))

private theorem hard840_product_closed {a b : ℕ} (ha : a ∈ hard840) (hb : b ∈ hard840) :
    (a * b) % 840 ∈ hard840 := by
  simp [hard840] at ha hb
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl <;> decide

private theorem hard840_prod_residues (xs : List ℕ) (h : ∀ q ∈ xs, q % 840 ∈ hard840) :
    xs.prod % 840 ∈ hard840 := by
  induction xs with
  | nil => decide
  | cons q xs ih =>
    rw [List.prod_cons, Nat.mul_mod q xs.prod 840]
    exact hard840_product_closed (h q List.mem_cons_self)
      (ih (fun x hx => h x (List.mem_cons_of_mem _ hx)))

theorem exceptional_integer_hard840 {n : ℕ} (hn : 1 < n) (hno : ¬ ES n) :
    n % 840 = 1 ∨ n % 840 = 121 ∨ n % 840 = 169 ∨
      n % 840 = 289 ∨ n % 840 = 361 ∨ n % 840 = 529 := by
  have hprod : n.primeFactorsList.prod = n := Nat.prod_primeFactorsList (by omega)
  have hm := hard840_prod_residues n.primeFactorsList (by
    intro q hq
    have hp := Nat.prime_of_mem_primeFactorsList hq
    have hqd := Nat.dvd_of_mem_primeFactorsList hq
    simpa [hard840] using (exceptional_factors_rigid n hn hno q hp hqd).2.2.1)
  simpa [hprod, hard840] using hm

/-- The natural inputs in the interval `[2,X)` for which no decomposition exists. -/
noncomputable def exceptionalInRange (X : ℕ) : Finset ℕ := by
  classical
  exact (Finset.range X).filter (fun n => 1 < n ∧ ¬ ES n)

/-- Periodic upper bound on the number of exceptions, with any finite
coprimality sieve supported on the certified prime block. -/
theorem exceptional_integer_count_bound {M : ℕ} (hM : 0 < M) (h840 : 840 ∣ M)
    (hMF : M ∣ (120119 : ℕ).factorial) (X : ℕ) :
    (exceptionalInRange X).card ≤ (X / M + 1) *
      ((Finset.range M).filter (fun r => r % 840 ∈ hard840 ∧ r.Coprime M)).card := by
  classical
  let R := (Finset.range M).filter (fun r => r % 840 ∈ hard840 ∧ r.Coprime M)
  have hin : ∀ n ∈ exceptionalInRange X, (n / M, n % M) ∈ (Finset.range (X / M + 1)).product R := by
    intro n hn
    obtain ⟨hnX, hn1, hno⟩ := Finset.mem_filter.mp hn
    have hlt := Finset.mem_range.mp hnX
    have hC := (exceptional_coprime_block_factorial hn1 hno).of_dvd_right hMF
    have hR : (n % M).Coprime M := by
      change (n % M).gcd M = 1
      rw [(Nat.mod_modEq n M).gcd_eq]
      exact hC.gcd_eq_one
    refine Finset.mem_product.mpr ⟨Finset.mem_range.mpr
      (Nat.lt_succ_of_le (Nat.div_le_div_right hlt.le)), Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (Nat.mod_lt _ hM), ?_, hR⟩⟩
    rw [Nat.mod_mod_of_dvd _ h840]
    simpa [hard840] using exceptional_integer_hard840 hn1 hno
  have hinj : (↑(exceptionalInRange X) : Set ℕ).InjOn (fun n => (n / M, n % M)) := by
    intro a _ b _ h
    have hq := congrArg Prod.fst h
    have hr := congrArg Prod.snd h
    change a / M = b / M at hq
    change a % M = b % M at hr
    calc
      a = a % M + M * (a / M) := (Nat.mod_add_div a M).symm
      _ = b % M + M * (b / M) := by rw [hr, hq]
      _ = b := Nat.mod_add_div _ _
  calc
    _ ≤ ((Finset.range (X / M + 1)).product R).card :=
      Finset.card_le_card_of_injOn (fun n => (n / M, n % M)) hin hinj
    _ = (Finset.range (X / M + 1)).card * R.card :=
      Finset.card_product _ _
    _ = _ := by rw [Finset.card_range]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem exceptional_integer_count_bound_840 (X : ℕ) :
    (exceptionalInRange X).card ≤ (X / 840 + 1) * 6 := by
  have h := exceptional_integer_count_bound (M := 840) (by decide) (dvd_refl _)
    (Nat.dvd_factorial (by decide) (by decide)) X
  have hcard : ((Finset.range 840).filter
    (fun r => r % 840 ∈ hard840 ∧ r.Coprime 840)).card = 6 := by decide
  rwa [hcard] at h

section ExceptionalDensity

open Filter Set Topology ArithmeticFunction
open scoped BigOperators

private theorem not_summable_prime_two_mod_three :
    ¬ Summable (fun n : ℕ => if n.Prime ∧ n % 3 = 2 then (1 : ℝ) / n else 0) := by
  classical
  intro hsum
  let a : ZMod 3 := 2
  let R := vonMangoldt.residueClass a
  let F (x : ℝ) (n : ℕ) := (x - 1) * (R n / (n : ℝ) ^ x)
  let G (n : ℕ) := (if n.Prime ∧ n % 3 = 2 then (1 : ℝ) / n else 0) +
    (if n.Prime then 0 else R n) / n
  have hG : Summable G := hsum.add (vonMangoldt.summable_residueClass_non_primes_div a)
  have hcont (n : ℕ) : Tendsto (fun x => F x n) (𝓝[>] (1 : ℝ)) (𝓝 0) := by
    by_cases hn : n = 0
    · subst n
      have hzero : ∀ x : ℝ, F x 0 = 0 := by intro x; simp [F, R]
      simpa only [hzero] using (tendsto_const_nhds :
        Tendsto (fun _ : ℝ => (0 : ℝ)) (𝓝[>] (1 : ℝ)) (𝓝 0))
    · have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast hn
      have hRpow : ContinuousAt (fun x : ℝ => (n : ℝ) ^ x) 1 :=
        Real.continuousAt_const_rpow hnR
      have hF : ContinuousAt (fun x : ℝ => F x n) 1 := by
        exact (continuousAt_id.sub continuousAt_const).mul
          (continuousAt_const.div hRpow (by simpa using hnR))
      have ht := hF.continuousWithinAt (s := Set.Ioi (1 : ℝ))
      simpa [F, ContinuousWithinAt] using ht
  have hI : ∀ᶠ x in 𝓝[>] (1 : ℝ), x ∈ Ioc (1 : ℝ) 2 := by
    have hleft : ∀ᶠ x in 𝓝[>] (1 : ℝ), 1 < x := self_mem_nhdsWithin
    have hright : ∀ᶠ x in 𝓝[>] (1 : ℝ), x < 2 :=
      (gt_mem_nhds (by norm_num : (1 : ℝ) < 2)).filter_mono nhdsWithin_le_nhds
    exact (hleft.and hright).mono (fun x hx => ⟨hx.1, hx.2.le⟩)
  have hbound : ∀ᶠ x in 𝓝[>] (1 : ℝ), ∀ n, ‖F x n‖ ≤ G n := hI.mono (by
    intro x hx n
    have hR : 0 ≤ R n := vonMangoldt.residueClass_nonneg a n
    have hx0 : 0 ≤ x - 1 := sub_nonneg.mpr hx.1.le
    rw [Real.norm_eq_abs, abs_of_nonneg (by dsimp [F]; positivity)]
    by_cases hn : n.Prime
    · have hnR : (0 : ℝ) < n := by exact_mod_cast hn.pos
      by_cases hmod : n % 3 = 2
      · have hcast : (n : ZMod 3) = a := (ZMod.natCast_eq_natCast_iff n 2 3).mpr hmod
        have hRn : R n = Real.log n := by
          simp [R, vonMangoldt.residueClass, hcast, vonMangoldt_apply_prime hn]
        have hkey : (x - 1) * Real.log n ≤ (n : ℝ) ^ (x - 1) := by
          have he := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hnR (x - 1))
          rw [Real.log_rpow hnR] at he
          linarith
        have he : (n : ℝ) ^ x = (n : ℝ) * (n : ℝ) ^ (x - 1) := by
          nth_rw 2 [← Real.rpow_one (n : ℝ)]
          rw [← Real.rpow_add hnR]
          congr 1; linarith
        dsimp [F, G]
        rw [hRn, if_pos ⟨hn, hmod⟩, if_pos hn, zero_div, add_zero, ← mul_div_assoc, he]
        apply (div_le_div_iff₀ (mul_pos hnR (Real.rpow_pos_of_pos hnR _)) hnR).mpr
        nlinarith only [mul_le_mul_of_nonneg_right hkey hnR.le]
      · have hcast : (n : ZMod 3) ≠ a := fun h => hmod ((ZMod.natCast_eq_natCast_iff n 2 3).mp h)
        have hz : R n = 0 := by simp [R, vonMangoldt.residueClass, hcast]
        simp [F, G, hz, hn, hmod]
    · by_cases h0 : n = 0
      · subst n
        simp [F, G, R]
      · have hnR : (0 : ℝ) < n := by exact_mod_cast (Nat.pos_of_ne_zero h0)
        have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (Nat.pos_of_ne_zero h0)
        have hpow : (n : ℝ) ≤ (n : ℝ) ^ x := by
          conv_lhs => rw [← Real.rpow_one (n : ℝ)]
          exact Real.rpow_le_rpow_of_exponent_le hn1 hx.1.le
        dsimp [F, G]
        rw [if_neg (fun h => hn h.1), if_neg hn, zero_add]
        calc
          _ ≤ 1 * (R n / (n : ℝ) ^ x) := mul_le_mul_of_nonneg_right (by linarith [hx.2]) (by positivity)
          _ ≤ _ := by rw [one_mul]; exact div_le_div_of_nonneg_left hR hnR hpow)
  have ht : Tendsto (fun x => ∑' n, F x n) (𝓝[>] (1 : ℝ)) (𝓝 0) := by
    simpa using tendsto_tsum_of_dominated_convergence hG hcont hbound
  have ha : IsUnit a := by decide
  obtain ⟨C, hC⟩ := vonMangoldt.LSeries_residueClass_lower_bound ha
  have hlower : ∀ᶠ x in 𝓝[>] (1 : ℝ), ((3 : ℕ).totient : ℝ)⁻¹ ≤ (∑' n, F x n) + C * (x - 1) := hI.mono (by
    intro x hx
    have hpos : 0 < x - 1 := sub_pos.mpr hx.1
    have h := hC hx
    change ((3 : ℕ).totient : ℝ)⁻¹ / (x - 1) - C ≤ ∑' n, R n / (n : ℝ) ^ x at h
    have he := mul_le_mul_of_nonneg_right h hpos.le
    rw [sub_mul, div_mul_cancel₀ _ hpos.ne'] at he
    dsimp [F]
    rw [tsum_mul_left]
    linarith)
  have hlim : Tendsto (fun x => (∑' n, F x n) + C * (x - 1)) (𝓝[>] (1 : ℝ)) (𝓝 0) := by
    have hc : Tendsto (fun x : ℝ => C * (x - 1)) (𝓝[>] (1 : ℝ)) (𝓝 0) := by
      have h : ContinuousAt (fun x : ℝ => C * (x - 1)) 1 :=
        continuousAt_const.mul (continuousAt_id.sub continuousAt_const)
      simpa [ContinuousWithinAt] using h.continuousWithinAt (s := Ioi (1 : ℝ))
    simpa using ht.add hc
  have hh : ((3 : ℕ).totient : ℝ)⁻¹ ≤ 0 := le_of_tendsto_of_tendsto tendsto_const_nhds hlim hlower
  exact (not_le_of_gt (inv_pos.mpr (by exact_mod_cast Nat.totient_pos.mpr (by decide)))) hh


private theorem small_totient_ratio_three (e : ℝ) (he : 0 < e) :
    ∃ M : ℕ, 0 < M ∧ (M.totient : ℝ) / M < e ∧
      ∀ p ∈ M.primeFactors, p % 3 = 2 := by
  let a (n : ℕ) : ℝ := if n.Prime ∧ n % 3 = 2 then (1 : ℝ) / n else 0
  have ha : ¬ Summable a := not_summable_prime_two_mod_three
  have ha0 : ∀ n, 0 ≤ a n := by intro n; dsimp [a]; split_ifs <;> positivity
  have hh := (not_summable_iff_tendsto_nat_atTop_of_nonneg ha0).mp ha
  obtain ⟨K, hK⟩ := ((tendsto_atTop.1 hh) (-Real.log e + 1)).exists
  let Q := (Finset.range K).filter (fun n => n.Prime ∧ n % 3 = 2)
  let M := ∏ p ∈ Q, p
  have hQ {p : ℕ} (hp : p ∈ Q) : p.Prime ∧ p % 3 = 2 := (Finset.mem_filter.mp hp).2
  have hM : 0 < M := Finset.prod_pos (fun p hp => (hQ hp).1.pos)
  have hMF : M.primeFactors = Q := Nat.primeFactors_prod (fun p hp => (hQ hp).1)
  have htot := Nat.totient_mul_prod_primeFactors M
  rw [hMF] at htot
  change M.totient * M = M * ∏ p ∈ Q, (p - 1) at htot
  rw [mul_comm M.totient M] at htot
  have ht : M.totient = ∏ p ∈ Q, (p - 1) := Nat.eq_of_mul_eq_mul_left hM htot
  have hRatio : (M.totient : ℝ) / M = ∏ p ∈ Q, (1 - (1 : ℝ) / p) := by
    rw [ht]
    push_cast
    change (∏ p ∈ Q, ((p - 1 : ℕ) : ℝ)) / (M : ℝ) = _
    have hmc : (M : ℝ) = ∏ p ∈ Q, (p : ℝ) := by simp [M]
    rw [hmc, ← Finset.prod_div_distrib]
    apply Finset.prod_congr rfl
    intro p hp
    have hp1 : (1 : ℕ) ≤ p := (hQ hp).1.pos
    have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast (hQ hp).1.ne_zero
    rw [Nat.cast_sub hp1, Nat.cast_one, sub_div, div_self hp0]
  have hsum : -Real.log e + 1 ≤ ∑ p ∈ Q, (1 : ℝ) / p := by
    simpa only [Q, Finset.sum_filter, a] using hK
  have hupper : (∏ p ∈ Q, (1 - (1 : ℝ) / p)) ≤ Real.exp (-∑ p ∈ Q, (1 : ℝ) / p) := by
    rw [← Finset.sum_neg_distrib, Real.exp_sum]
    apply Finset.prod_le_prod
    · intro p hp
      have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast (hQ hp).1.pos
      exact sub_nonneg.mpr (div_le_one_of_le₀ hp1 (by positivity))
    · intro p hp
      have := Real.add_one_le_exp (-((1 : ℝ) / p))
      linarith
  refine ⟨M, hM, ?_, fun p hp => (hQ (hMF ▸ hp)).2⟩
  rw [hRatio]
  apply hupper.trans_lt
  rw [← Real.exp_log he]
  apply Real.exp_lt_exp.mpr
  linarith

/-- A zero upper density bound for the full set of exceptional inputs.
Only the certified prime reduction and the sieve on primes `2 mod 3` are used. -/
theorem exceptional_integer_density_zero (e : ℝ) (he : 0 < e) :
    ∃ N : ℕ, ∀ X : ℕ, N ≤ X → ((exceptionalInRange X).card : ℝ) / X < e := by
  classical
  obtain ⟨M, hM, hr, hprime⟩ := small_totient_ratio_three (e / 2) (by positivity)
  refine ⟨M, ?_⟩
  intro X hX
  have hsub : exceptionalInRange X ⊆ (Finset.range X).filter (fun x => M.Coprime x) := by
    intro n hn
    obtain ⟨hnX, hn1, hno⟩ := Finset.mem_filter.mp hn
    refine Finset.mem_filter.mpr ⟨hnX, ?_⟩
    by_contra hc
    obtain ⟨q, hq, hqd, hqn⟩ := Nat.Prime.not_coprime_iff_dvd.mp hc
    have hq2 := hprime q (Nat.mem_primeFactors.mpr ⟨hq, hqd, hM.ne'⟩)
    have hq1 : q % 3 = 1 := by
      rcases (exceptional_factors_rigid n hn1 hno q hq hqn).2.2.1 with
        h | h | h | h | h | h <;> omega
    omega
  have hc : (exceptionalInRange X).card ≤ M.totient * (X / M + 1) := by
    apply (Finset.card_le_card hsub).trans
    have hIco : Finset.range X = Finset.Ico 0 X := by
      ext n
      simp only [Finset.mem_range, Finset.mem_Ico, Nat.zero_le, true_and]
    rw [hIco]
    simpa only [zero_add] using Nat.Ico_filter_coprime_le (a := M) 0 X hM
  have hmul : (X / M + 1) * M ≤ 2 * X := by
    rw [Nat.add_mul, one_mul]
    have hle := Nat.div_mul_le_self X M
    omega
  have hmR : (0 : ℝ) < M := by exact_mod_cast hM
  have hXR : (0 : ℝ) < X := by exact_mod_cast hM.trans_le hX
  have hcR : ((exceptionalInRange X).card : ℝ) ≤ (M.totient : ℝ) * ((X / M + 1 : ℕ) : ℝ) := by
    exact_mod_cast hc
  have hmulR : ((X / M + 1 : ℕ) : ℝ) * M ≤ 2 * (X : ℝ) := by exact_mod_cast hmul
  have hq := (le_div_iff₀ hmR).mpr hmulR
  apply (div_lt_iff₀ hXR).mpr
  calc
    _ ≤ (M.totient : ℝ) * ((X / M + 1 : ℕ) : ℝ) := hcR
    _ ≤ (M.totient : ℝ) * (2 * (X : ℝ) / M) := mul_le_mul_of_nonneg_left hq (by positivity)
    _ = ((M.totient : ℝ) / M) * (2 * (X : ℝ)) := by ring
    _ < (e / 2) * (2 * (X : ℝ)) := mul_lt_mul_of_pos_right hr (by positivity)
    _ = e * (X : ℝ) := by ring

private def PairedUnits (M : ℕ) := {a : ZMod M // IsUnit a ∧ IsUnit (a + 3)}

private theorem pairedUnits_card_mul {M N : ℕ} (h : M.Coprime N) :
    Nat.card (PairedUnits (M * N)) = Nat.card (PairedUnits M) * Nat.card (PairedUnits N) := by
  let C := ZMod.chineseRemainder h
  have H (x : ZMod (M * N)) : (IsUnit x ∧ IsUnit (x + 3)) ↔
      (IsUnit ((C x).1) ∧ IsUnit ((C x).1 + 3)) ∧
      (IsUnit ((C x).2) ∧ IsUnit ((C x).2 + 3)) := by
    constructor
    · intro hx
      have h₁ := (Prod.isUnit_iff.mp (hx.1.map C.toRingHom))
      have h₂ : IsUnit (C x + 3) := by
        have hh := hx.2.map C.toRingHom
        change IsUnit (C (x + 3)) at hh
        rwa [map_add, map_ofNat] at hh
      exact ⟨⟨h₁.1, (Prod.isUnit_iff.mp h₂).1⟩, ⟨h₁.2, (Prod.isUnit_iff.mp h₂).2⟩⟩
    · intro hx
      have h₁ : IsUnit (C x) := Prod.isUnit_iff.mpr ⟨hx.1.1, hx.2.1⟩
      have h₂ : IsUnit (C x + 3) := Prod.isUnit_iff.mpr ⟨hx.1.2, hx.2.2⟩
      refine ⟨by simpa using h₁.map C.symm.toRingHom, ?_⟩
      have hh := h₂.map C.symm.toRingHom
      change IsUnit (C.symm (C x + 3)) at hh
      rwa [map_add, map_ofNat, C.symm_apply_apply] at hh
  let e : PairedUnits (M * N) ≃ PairedUnits M × PairedUnits N :=
    { toFun := fun a => (⟨(C a.val).1, ((H a.val).mp a.property).1⟩,
        ⟨(C a.val).2, ((H a.val).mp a.property).2⟩)
      invFun := fun a => ⟨C.symm (a.1.val, a.2.val), (H _).mpr (by
        rw [C.apply_symm_apply]; exact ⟨a.1.property, a.2.property⟩)⟩
      left_inv := fun a => Subtype.ext (by simp)
      right_inv := fun a => Prod.ext (Subtype.ext (by simp)) (Subtype.ext (by simp)) }
  exact (Nat.card_congr e).trans (Nat.card_prod _ _)

private theorem pairedUnits_card_prime {p : ℕ} (hp : p.Prime) (hp3 : 3 < p) :
    Nat.card (PairedUnits p) = p - 2 := by
  classical
  letI : Fact p.Prime := ⟨hp⟩
  letI : NeZero p := ⟨hp.ne_zero⟩
  let e : PairedUnits p ≃ {a : ZMod p // a ∈ (((Finset.univ : Finset (ZMod p)).erase 0).erase (-3))} :=
    { toFun := fun a => ⟨a.val, by
        simp [isUnit_iff_ne_zero] at a ⊢
        exact ⟨fun h => a.property.2.ne_zero (by rw [h]; ring), a.property.1.ne_zero⟩⟩
      invFun := fun a => ⟨a.val, by
        have h : a.val ≠ -3 ∧ a.val ≠ 0 := ⟨(Finset.mem_erase.mp a.property).1, (Finset.mem_erase.mp (Finset.mem_erase.mp a.property).2).1⟩
        exact ⟨isUnit_iff_ne_zero.mpr h.2, isUnit_iff_ne_zero.mpr
          (fun hh => h.1 (eq_neg_of_add_eq_zero_left hh))⟩⟩
      left_inv := fun a => Subtype.ext rfl
      right_inv := fun a => Subtype.ext rfl }
  have h3 : (-3 : ZMod p) ≠ 0 := by
    intro h
    have h0 : (3 : ZMod p) = 0 := neg_eq_zero.mp h
    exact (not_le_of_gt hp3) (Nat.le_of_dvd (by decide)
      ((ZMod.natCast_zmod_eq_zero_iff_dvd 3 p).mp h0))
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_coe,
    Finset.card_erase_of_mem (by simp [h3]), Finset.card_erase_of_mem (by simp),
    Finset.card_univ, ZMod.card]
  omega
private theorem pairedUnits_card_one : Nat.card (PairedUnits 1) = 1 := by
  haveI : Nonempty (PairedUnits 1) := ⟨⟨1, isUnit_one, by
    rw [show (1 + 3 : ZMod 1) = 1 from Subsingleton.elim _ _]
    exact isUnit_one⟩⟩
  haveI : Subsingleton (PairedUnits 1) := ⟨fun a b => Subtype.ext (Subsingleton.elim _ _)⟩
  exact Nat.card_unique

private theorem pairedUnits_ratio_bound (Q : Finset ℕ) (hQ : ∀ p ∈ Q, p.Prime ∧ 3 < p) :
    Nat.card (PairedUnits (∏ p ∈ Q, p)) * (∏ p ∈ Q, p) ≤ (∏ p ∈ Q, p).totient ^ 2 := by
  classical
  induction Q using Finset.induction_on with
  | empty => simp [pairedUnits_card_one]
  | @insert p Q hp ih =>
    have hp' := hQ p (Finset.mem_insert_self _ _)
    have hQ' : ∀ q ∈ Q, q.Prime ∧ 3 < q := fun q hq => hQ q (Finset.mem_insert_of_mem hq)
    let M := ∏ q ∈ Q, q
    have hpM : p.Coprime M := by
      apply (hp'.1.coprime_iff_not_dvd).mpr
      intro hd
      obtain ⟨q, hq, hpd⟩ := ((Nat.prime_iff.mp hp'.1).dvd_finset_prod_iff (fun x => x)).mp hd
      have he : p = q := ((hQ' q hq).1.eq_one_or_self_of_dvd p hpd).resolve_left hp'.1.ne_one
      exact hp (he ▸ hq)
    rw [Finset.prod_insert hp, pairedUnits_card_mul hpM, Nat.totient_mul hpM,
      pairedUnits_card_prime hp'.1 hp'.2, Nat.totient_prime hp'.1]
    have hpbound : (p - 2) * p ≤ (p - 1) ^ 2 := by
      zify [show 2 ≤ p by omega, show 1 ≤ p by omega]
      nlinarith
    calc
      _ = ((p - 2) * p) * (Nat.card (PairedUnits M) * M) := by dsimp [M]; ring
      _ ≤ (p - 1) ^ 2 * M.totient ^ 2 := Nat.mul_le_mul hpbound (ih hQ')
      _ = _ := by dsimp [M]; ring
private theorem small_paired_ratio_three (e : ℝ) (he : 0 < e) :
    ∃ M : ℕ, 0 < M ∧ (M.totient : ℝ) / M < e ∧
      Nat.card (PairedUnits M) * M ≤ M.totient ^ 2 ∧
      ∀ p ∈ M.primeFactors, 3 < p ∧ p % 3 = 2 := by
  let a (n : ℕ) : ℝ := if n.Prime ∧ 3 < n ∧ n % 3 = 2 then (1 : ℝ) / n else 0
  have hco : a =ᶠ[Filter.cofinite] (fun n : ℕ => if n.Prime ∧ n % 3 = 2 then (1 : ℝ) / n else 0) := by
    rw [Nat.cofinite_eq_atTop]
    filter_upwards [eventually_gt_atTop 3] with n hn
    simp [a, hn]
  have ha : ¬ Summable a := (summable_congr_cofinite hco).not.mpr not_summable_prime_two_mod_three
  have ha0 : ∀ n, 0 ≤ a n := by intro n; dsimp [a]; split_ifs <;> positivity
  have hh := (not_summable_iff_tendsto_nat_atTop_of_nonneg ha0).mp ha
  obtain ⟨K, hK⟩ := ((tendsto_atTop.1 hh) (-Real.log e + 1)).exists
  let Q := (Finset.range K).filter (fun n => n.Prime ∧ 3 < n ∧ n % 3 = 2)
  let M := ∏ p ∈ Q, p
  have hQ {p : ℕ} (hp : p ∈ Q) : p.Prime ∧ 3 < p ∧ p % 3 = 2 := (Finset.mem_filter.mp hp).2
  have hM : 0 < M := Finset.prod_pos (fun p hp => (hQ hp).1.pos)
  have hMF : M.primeFactors = Q := Nat.primeFactors_prod (fun p hp => (hQ hp).1)
  have htot := Nat.totient_mul_prod_primeFactors M
  rw [hMF] at htot
  change M.totient * M = M * ∏ p ∈ Q, (p - 1) at htot
  rw [mul_comm M.totient M] at htot
  have ht : M.totient = ∏ p ∈ Q, (p - 1) := Nat.eq_of_mul_eq_mul_left hM htot
  have hRatio : (M.totient : ℝ) / M = ∏ p ∈ Q, (1 - (1 : ℝ) / p) := by
    rw [ht]
    push_cast
    change (∏ p ∈ Q, ((p - 1 : ℕ) : ℝ)) / (M : ℝ) = _
    have hmc : (M : ℝ) = ∏ p ∈ Q, (p : ℝ) := by simp [M]
    rw [hmc, ← Finset.prod_div_distrib]
    apply Finset.prod_congr rfl
    intro p hp
    have hp1 : (1 : ℕ) ≤ p := (hQ hp).1.pos
    have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast (hQ hp).1.ne_zero
    rw [Nat.cast_sub hp1, Nat.cast_one, sub_div, div_self hp0]
  have hsum : -Real.log e + 1 ≤ ∑ p ∈ Q, (1 : ℝ) / p := by
    simpa only [Q, Finset.sum_filter, a] using hK
  have hupper : (∏ p ∈ Q, (1 - (1 : ℝ) / p)) ≤ Real.exp (-∑ p ∈ Q, (1 : ℝ) / p) := by
    rw [← Finset.sum_neg_distrib, Real.exp_sum]
    apply Finset.prod_le_prod
    · intro p hp
      have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast (hQ hp).1.pos
      exact sub_nonneg.mpr (div_le_one_of_le₀ hp1 (by positivity))
    · intro p hp
      have := Real.add_one_le_exp (-((1 : ℝ) / p))
      linarith
  refine ⟨M, hM, ?_, pairedUnits_ratio_bound Q (fun p hp => ⟨(hQ hp).1, (hQ hp).2.1⟩),
    fun p hp => (hQ (hMF ▸ hp)).2⟩
  rw [hRatio]
  apply hupper.trans_lt
  rw [← Real.exp_log he]
  apply Real.exp_lt_exp.mpr
  linarith

open Complex
open scoped LSeries.notation

private theorem residue_weight_tendsto {q : ℕ} [NeZero q] {a : ZMod q} (ha : IsUnit a) :
    Tendsto (fun x : ℝ => (x - 1) * ∑' n : ℕ, vonMangoldt.residueClass a n / (n : ℝ) ^ x)
      (𝓝[>] (1 : ℝ)) (𝓝 ((q.totient : ℝ)⁻¹)) := by
  let F (x : ℝ) := (vonMangoldt.LFunctionResidueClassAux a (x : ℂ)).re
  have H {x : ℝ} (hx : 1 < x) : ∑' n : ℕ, vonMangoldt.residueClass a n / (n : ℝ) ^ x =
      F x + (q.totient : ℝ)⁻¹ / (x - 1) := by
    change _ = (vonMangoldt.LFunctionResidueClassAux a (x : ℂ)).re + _
    refine ofReal_injective ?_
    simp only [ofReal_tsum, ofReal_div, ofReal_cpow (Nat.cast_nonneg _), ofReal_natCast,
      ofReal_add, ofReal_inv, ofReal_sub, ofReal_one]
    simp_rw [← vonMangoldt.LFunctionResidueClassAux_real ha hx,
      vonMangoldt.eqOn_LFunctionResidueClassAux ha <| Set.mem_setOf.mpr (ofReal_re x ▸ hx),
      sub_add_cancel, LSeries, LSeries.term]
    refine tsum_congr fun n => ?_
    split_ifs with hn
    · simp only [hn, vonMangoldt.residueClass_apply_zero, ofReal_zero, zero_div]
    · rfl
  have hc : ContinuousOn F (Ioi (1 : ℝ)) :=
    continuous_re.continuousOn.comp (t := Set.univ)
      ((vonMangoldt.continuousOn_LFunctionResidueClassAux a).comp Complex.continuous_ofReal.continuousOn
        (by intro x hx; simpa using hx.le)) (fun _ _ => Set.mem_univ _)
  have hc' : ContinuousWithinAt F (Ioi (1 : ℝ)) 1 := by
    have hh : ContinuousOn F (Ici (1 : ℝ)) :=
      continuous_re.continuousOn.comp (t := Set.univ)
        ((vonMangoldt.continuousOn_LFunctionResidueClassAux a).comp Complex.continuous_ofReal.continuousOn
          (by intro x hx; simpa only [Set.mem_setOf_eq, Complex.ofReal_re] using hx))
        (fun _ _ => Set.mem_univ _)
    exact (hh 1 (by simp)).mono Ioi_subset_Ici_self
  have hF : Tendsto (fun x => (x - 1) * F x + (q.totient : ℝ)⁻¹)
      (𝓝[>] (1 : ℝ)) (𝓝 ((q.totient : ℝ)⁻¹)) := by
    have hx : Tendsto (fun x : ℝ => x - 1) (𝓝[>] (1 : ℝ)) (𝓝 0) := by
      have he : ContinuousAt (fun x : ℝ => x - 1) 1 := continuousAt_id.sub continuousAt_const
      simpa [ContinuousWithinAt] using he.continuousWithinAt (s := Ioi (1 : ℝ))
    simpa using (hx.mul hc').add tendsto_const_nhds
  apply hF.congr'
  filter_upwards [self_mem_nhdsWithin (a := (1 : ℝ)) (s := Ioi 1)] with x hx
  have hx' : 1 < x := hx
  rw [H hx', mul_add, mul_div_cancel₀ _ (ne_of_gt (sub_pos.mpr hx'))]

private theorem rigid_avoids_prime_shift_three {p q : ℕ} (hp : RigidPrime p)
    (hq : q.Prime) (hgt : 3 < q) (hmod : q % 3 = 2) : ¬ q ∣ p + 3 := by
  intro hd
  have hp4 : p % 4 = 1 := by rcases hp.2.2.1 with h | h | h | h | h | h <;> omega
  have hfour : 4 * ((p + 3) / 4) = p + 3 := by omega
  have hq4 : ¬ q ∣ 4 := by
    intro he
    have hl := Nat.le_of_dvd (by decide : 0 < 4) he
    have heq : q = 4 := by omega
    rw [heq] at hq
    norm_num at hq
  have hx : q ∣ (p + 3) / 4 := (hq.dvd_mul.mp (hfour.symm ▸ hd)).resolve_left hq4
  exact hp.2.2.2.2.1 3 q (by decide) (Dvd.dvd.mul_left hx p) (by omega)

/-- Abel weight of the rigid primes, normalized by the pole of the
von Mangoldt series at one. -/
noncomputable def rigidPrimeAbelWeight (x : ℝ) : ℝ := by
  classical
  exact (x - 1) * ∑' n : ℕ, (if RigidPrime n then Real.log n else 0) / (n : ℝ) ^ x

theorem rigidPrimeAbelWeight_eventually_lt (e : ℝ) (he : 0 < e) :
    ∀ᶠ x in 𝓝[>] (1 : ℝ), rigidPrimeAbelWeight x < e := by
  classical
  obtain ⟨M, hM, hr, hcard, hprime⟩ := small_paired_ratio_three e he
  letI : NeZero M := ⟨hM.ne'⟩
  let A := (Finset.univ : Finset (ZMod M)).filter (fun a => IsUnit a ∧ IsUnit (a + 3))
  let V (x : ℝ) (a : ZMod M) := ∑' n : ℕ, vonMangoldt.residueClass a n / (n : ℝ) ^ x
  have hA : A.card = Nat.card (PairedUnits M) := by
    unfold PairedUnits
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  have hphi : (0 : ℝ) < M.totient := by exact_mod_cast Nat.totient_pos.mpr hM
  have hMR : (0 : ℝ) < M := by exact_mod_cast hM
  have hratio : (A.card : ℝ) / M.totient < e := by
    apply lt_of_le_of_lt _ hr
    apply (div_le_div_iff₀ hphi hMR).mpr
    rw [hA, ← pow_two]
    exact_mod_cast hcard
  have hlim : Tendsto (fun x : ℝ => ∑ a ∈ A, (x - 1) * V x a)
      (𝓝[>] (1 : ℝ)) (𝓝 ((A.card : ℝ) / M.totient)) := by
    have ht := tendsto_finset_sum (x := 𝓝[>] (1 : ℝ)) A
      (f := fun a x => (x - 1) * V x a) (a := fun _ => (M.totient : ℝ)⁻¹)
      (fun a ha => residue_weight_tendsto (Finset.mem_filter.mp ha).2.1)
    simpa [div_eq_mul_inv] using ht
  have hrA {n : ℕ} (hn : RigidPrime n) : (n : ZMod M) ∈ A := by
    have hNc : M.Coprime n := by
      apply Classical.byContradiction
      intro h
      obtain ⟨q, hq, hqM, hqn⟩ := Nat.Prime.not_coprime_iff_dvd.mp h
      have hm := (hprime q (Nat.mem_primeFactors.mpr ⟨hq, hqM, hM.ne'⟩)).2
      have he : q = n := (hn.1.eq_one_or_self_of_dvd q hqn).resolve_left hq.ne_one
      subst q
      rcases hn.2.2.1 with hn' | hn' | hn' | hn' | hn' | hn' <;> omega
    have hplus : M.Coprime (n + 3) := by
      apply Classical.byContradiction
      intro h
      obtain ⟨q, hq, hqM, hqn⟩ := Nat.Prime.not_coprime_iff_dvd.mp h
      have ⟨hgt, hm⟩ := hprime q (Nat.mem_primeFactors.mpr ⟨hq, hqM, hM.ne'⟩)
      exact rigid_avoids_prime_shift_three hn hq hgt hm hqn
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _, (ZMod.isUnit_iff_coprime n M).mpr hNc.symm, ?_⟩
    have h := (ZMod.isUnit_iff_coprime (n + 3) M).mpr hplus.symm
    exact_mod_cast h
  filter_upwards [self_mem_nhdsWithin (a := (1 : ℝ)) (s := Ioi 1),
    hlim.eventually_lt_const hratio] with x hx hlt
  have hx' : 1 < x := hx
  let f (n : ℕ) : ℝ := (if RigidPrime n then Real.log n else 0) / (n : ℝ) ^ x
  let g (a : ZMod M) (n : ℕ) : ℝ := vonMangoldt.residueClass a n / (n : ℝ) ^ x
  have hpos (a : ZMod M) (n : ℕ) : 0 ≤ g a n :=
    div_nonneg (vonMangoldt.residueClass_nonneg a n) (by positivity)
  have hle (n : ℕ) : f n ≤ ∑ a ∈ A, g a n := by
    by_cases hn : RigidPrime n
    · have hm : g (n : ZMod M) n = f n := by
        simp [g, f, hn, vonMangoldt.residueClass, vonMangoldt_apply_prime hn.1]
      rw [← hm]
      exact Finset.single_le_sum (fun a _ => hpos a n) (hrA hn)
    · simpa [f, hn] using Finset.sum_nonneg (fun a _ => hpos a n)
  have hf0 (n : ℕ) : 0 ≤ f n := by
    dsimp [f]
    split_ifs with hn
    · have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn.1.one_lt.le
      exact div_nonneg (Real.log_nonneg hn1) (by positivity)
    · simp
  have hg (a : ZMod M) : Summable (g a) :=
    LSeries.summable_real_of_abscissaOfAbsConv_lt
      ((vonMangoldt.abscissaOfAbsConv_residueClass_le_one a).trans_lt (by exact_mod_cast hx'))
  have hg' : Summable (fun n => ∑ a ∈ A, g a n) := summable_sum (fun a _ => hg a)
  have hsum := (Summable.of_nonneg_of_le hf0 hle hg').tsum_le_tsum hle hg'
  rw [Summable.tsum_finsetSum (fun a _ => hg a)] at hsum
  have hub : rigidPrimeAbelWeight x ≤ ∑ a ∈ A, (x - 1) * V x a := by
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left hsum (sub_nonneg.mpr hx'.le)
  exact hub.trans_lt hlt

/-- The logarithmically weighted count of rigid primes below `X`. -/
noncomputable def rigidPrimeTruncatedLogWeight (X : ℕ) : ℝ := by
  classical
  exact ∑ n ∈ Finset.range X, (if RigidPrime n then Real.log n else 0) / n

private theorem prime_log_series_summable (x : ℝ) (hx : 1 < x) :
    Summable fun n : ℕ => (if n.Prime then Real.log n else 0) / (n : ℝ) ^ x := by
  let a : ZMod 1 := 1
  have hg : Summable (fun n : ℕ => vonMangoldt.residueClass a n / (n : ℝ) ^ x) :=
    LSeries.summable_real_of_abscissaOfAbsConv_lt
      ((vonMangoldt.abscissaOfAbsConv_residueClass_le_one a).trans_lt (by exact_mod_cast hx))
  apply Summable.of_nonneg_of_le _ _ hg
  · intro n
    by_cases h : n.Prime
    · rw [if_pos h]
      exact div_nonneg (Real.log_nonneg (by exact_mod_cast h.one_lt.le)) (by positivity)
    · simp [h]
  · intro n
    by_cases h : n.Prime
    · have ha : (n : ZMod 1) = a := Subsingleton.elim _ _
      simp [h, ha, vonMangoldt.residueClass, vonMangoldt_apply_prime h]
    · rw [if_neg h, zero_div]
      exact div_nonneg (vonMangoldt.residueClass_nonneg a n) (by positivity)

/-- The truncated weight is `o(log X)`, by using the Abel parameter
`1 + 1/log X` and comparing each of the nonnegative terms below `X`. -/
theorem rigidPrimeTruncatedLogWeight_eventually_lt (e : ℝ) (he : 0 < e) :
    ∀ᶠ X : ℕ in atTop, rigidPrimeTruncatedLogWeight X / Real.log X < e := by
  classical
  let x (X : ℕ) : ℝ := 1 + (Real.log X)⁻¹
  have hlog : Tendsto (fun X : ℕ => Real.log X) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hx : Tendsto x atTop (𝓝[>] (1 : ℝ)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have hi := tendsto_inv_atTop_zero.comp hlog
      simpa [x] using (tendsto_const_nhds.add hi :
        Tendsto (fun X : ℕ => 1 + (Real.log X)⁻¹) atTop (𝓝 ((1 : ℝ) + 0)))
    · filter_upwards [eventually_gt_atTop (1 : ℕ)] with X hX
      have hX' : (1 : ℝ) < X := by exact_mod_cast hX
      have hi := inv_pos.mpr (Real.log_pos hX')
      change (1 : ℝ) < 1 + (Real.log X)⁻¹
      linarith
  have he' : 0 < e / Real.exp 1 := div_pos he (Real.exp_pos _)
  filter_upwards [hx.eventually (rigidPrimeAbelWeight_eventually_lt _ he'),
    eventually_gt_atTop (1 : ℕ)] with X habel hX
  have hX' : (1 : ℝ) < X := by exact_mod_cast hX
  have hln : 0 < Real.log X := Real.log_pos hX'
  have hi : 0 < (Real.log X)⁻¹ := inv_pos.mpr hln
  have hx' : 1 < x X := by dsimp [x]; linarith
  let f (n : ℕ) : ℝ := (if RigidPrime n then Real.log n else 0) / (n : ℝ) ^ x X
  have hf0 (n : ℕ) : 0 ≤ f n := by
    dsimp [f]
    split_ifs with hn
    · exact div_nonneg (Real.log_nonneg (by exact_mod_cast hn.1.one_lt.le)) (by positivity)
    · simp
  have hf : Summable f := by
    apply Summable.of_nonneg_of_le hf0 _ (prime_log_series_summable _ hx')
    intro n
    by_cases hn : RigidPrime n
    · simp [f, hn, hn.1]
    · by_cases hp : n.Prime
      · simp only [f, hn, if_false, zero_div, hp, if_true]
        exact div_nonneg (Real.log_nonneg (by exact_mod_cast hp.one_lt.le)) (by positivity)
      · simp [f, hn, hp]
  have hle (n : ℕ) (hn : n ∈ Finset.range X) :
      (if RigidPrime n then Real.log n else 0) / n ≤ Real.exp 1 * f n := by
    by_cases hr : RigidPrime n
    · have hn0 : (0 : ℝ) < n := by exact_mod_cast hr.1.pos
      have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hr.1.one_lt.le
      have hnX : (n : ℝ) ≤ X := by exact_mod_cast (Finset.mem_range.mp hn).le
      have hpow : (n : ℝ) ^ x X ≤ (n : ℝ) * Real.exp 1 := by
        dsimp [x]
        rw [Real.rpow_add hn0, Real.rpow_one]
        apply mul_le_mul_of_nonneg_left _ hn0.le
        calc
          _ ≤ (X : ℝ) ^ (Real.log X)⁻¹ := Real.rpow_le_rpow hn0.le hnX hi.le
          _ = Real.exp 1 := by
            rw [Real.rpow_def_of_pos (by linarith), mul_inv_cancel₀ hln.ne']
      simp only [hr, if_true, f]
      calc
        Real.log n / n = Real.exp 1 * (Real.log n / ((n : ℝ) * Real.exp 1)) := by
          field_simp
          ring
        _ ≤ _ := mul_le_mul_of_nonneg_left
          (div_le_div_of_nonneg_left (Real.log_nonneg hn1) (Real.rpow_pos_of_pos hn0 _) hpow)
          (Real.exp_nonneg _)
    · simp [f, hr]
  have hcount : rigidPrimeTruncatedLogWeight X ≤ Real.exp 1 * ∑' n, f n := by
    calc
      _ ≤ ∑ n ∈ Finset.range X, Real.exp 1 * f n := Finset.sum_le_sum hle
      _ = Real.exp 1 * ∑ n ∈ Finset.range X, f n := (Finset.mul_sum ..).symm
      _ ≤ _ := mul_le_mul_of_nonneg_left (hf.sum_le_tsum _ (fun n _ => hf0 n)) (Real.exp_nonneg _)
  have heq : rigidPrimeAbelWeight (x X) = (∑' n, f n) / Real.log X := by
    change (x X - 1) * (∑' n, f n) = (∑' n, f n) / Real.log X
    dsimp [x]
    ring
  calc
    _ ≤ (Real.exp 1 * ∑' n, f n) / Real.log X := div_le_div_of_nonneg_right hcount hln.le
    _ = Real.exp 1 * rigidPrimeAbelWeight (x X) := by rw [heq]; ring
    _ < Real.exp 1 * (e / Real.exp 1) := mul_lt_mul_of_pos_left habel (Real.exp_pos _)
    _ = e := by field_simp

/-- Abel weight of all primes, with the same normalization as the rigid-prime weight. -/
noncomputable def allPrimeAbelWeight (x : ℝ) : ℝ :=
  (x - 1) * ∑' n : ℕ, (if n.Prime then Real.log n else 0) / (n : ℝ) ^ x

theorem allPrimeAbelWeight_tendsto_one :
    Tendsto allPrimeAbelWeight (𝓝[>] (1 : ℝ)) (𝓝 1) := by
  let a : ZMod 1 := 1
  let R := vonMangoldt.residueClass a
  let g (x : ℝ) (n : ℕ) := (if n.Prime then 0 else R n) / (n : ℝ) ^ x
  have hR : Tendsto (fun x : ℝ => (x - 1) * ∑' n : ℕ, R n / (n : ℝ) ^ x)
      (𝓝[>] (1 : ℝ)) (𝓝 1) := by
    simpa only [Nat.totient_one, Nat.cast_one, inv_one] using
      (residue_weight_tendsto (a := a) (by simp [a]))
  have hg0 (x : ℝ) (n : ℕ) : 0 ≤ g x n := by
    dsimp [g]
    exact div_nonneg (by split_ifs <;> simp [R, vonMangoldt.residueClass_nonneg]) (by positivity)
  have hg1 : Summable (g 1) := by
    simpa [g, R] using vonMangoldt.summable_residueClass_non_primes_div a
  have hdom {x : ℝ} (hx : 1 < x) (n : ℕ) : g x n ≤ g 1 n := by
    by_cases hn : n = 0
    · simp [g, R, hn]
    have hn0 : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast Nat.pos_of_ne_zero hn
    have hden := Real.rpow_le_rpow_of_exponent_le hn1 hx.le
    exact div_le_div_of_nonneg_left
      (by split_ifs <;> simp [R, vonMangoldt.residueClass_nonneg])
      (Real.rpow_pos_of_pos hn0 _) hden
  have hg {x : ℝ} (hx : 1 < x) : Summable (g x) :=
    Summable.of_nonneg_of_le (hg0 x) (hdom hx) hg1
  have hnonprime : Tendsto (fun x : ℝ => (x - 1) * ∑' n, g x n)
      (𝓝[>] (1 : ℝ)) (𝓝 0) := by
    let C := ∑' n, g 1 n
    have hC : Tendsto (fun x : ℝ => (x - 1) * C) (𝓝[>] (1 : ℝ)) (𝓝 0) := by
      have h : ContinuousAt (fun x : ℝ => (x - 1) * C) 1 :=
        (continuousAt_id.sub continuousAt_const).mul continuousAt_const
      simpa [ContinuousWithinAt] using h.continuousWithinAt (s := Ioi (1 : ℝ))
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hC
    · filter_upwards [self_mem_nhdsWithin (a := (1 : ℝ)) (s := Ioi 1)] with x hx
      exact mul_nonneg (sub_nonneg.mpr (le_of_lt hx)) (tsum_nonneg (hg0 x))
    · filter_upwards [self_mem_nhdsWithin (a := (1 : ℝ)) (s := Ioi 1)] with x hx
      exact mul_le_mul_of_nonneg_left ((hg hx).tsum_le_tsum (hdom hx) hg1)
        (sub_nonneg.mpr (le_of_lt hx))
  have ht := hR.sub hnonprime
  rw [sub_zero] at ht
  apply ht.congr'
  filter_upwards [self_mem_nhdsWithin (a := (1 : ℝ)) (s := Ioi 1)] with x hx
  have hsplit : (∑' n : ℕ, R n / (n : ℝ) ^ x) =
      (∑' n : ℕ, (if n.Prime then Real.log n else 0) / (n : ℝ) ^ x) + ∑' n, g x n := by
    rw [← (prime_log_series_summable _ hx).tsum_add (hg hx)]
    apply tsum_congr
    intro n
    by_cases hn : n.Prime
    · have he : (n : ZMod 1) = a := Subsingleton.elim _ _
      simp [g, R, hn, vonMangoldt.residueClass, he, vonMangoldt_apply_prime hn]
    · simp [g, hn]
  rw [hsplit, allPrimeAbelWeight]
  ring

theorem rigidPrimeAbelRelative_eventually_lt (e : ℝ) (he : 0 < e) :
    ∀ᶠ x in 𝓝[>] (1 : ℝ), rigidPrimeAbelWeight x / allPrimeAbelWeight x < e := by
  filter_upwards [rigidPrimeAbelWeight_eventually_lt (e / 2) (by positivity),
    allPrimeAbelWeight_tendsto_one.eventually_const_lt (by norm_num : (1 : ℝ) / 2 < 1)]
    with x hq hp
  have hp0 : 0 < allPrimeAbelWeight x := by linarith
  apply (div_lt_iff₀ hp0).mpr
  exact hq.trans_le (by nlinarith only [mul_le_mul_of_nonneg_left hp.le he.le])

noncomputable def rigidPrimeReciprocalWeight (X : ℕ) : ℝ := by
  classical
  exact ∑ n ∈ Finset.range X, if RigidPrime n then (1 : ℝ) / n else 0

private theorem rigidPrimeReciprocalWeight_nonneg (X : ℕ) : 0 ≤ rigidPrimeReciprocalWeight X := by
  classical
  apply Finset.sum_nonneg
  intro n _
  split_ifs <;> positivity

private theorem rigidPrimeReciprocalWeight_mono : Monotone rigidPrimeReciprocalWeight := by
  classical
  intro X Y hXY
  apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hXY)
  intro n _ _
  split_ifs <;> positivity

private def logShell (m : ℕ) : ℕ := 2 ^ ((2 : ℕ) ^ m)

private theorem logShell_two_le (m : ℕ) : 2 ≤ logShell m := by
  have h : (1 : ℕ) ≤ (2 : ℕ) ^ m := Nat.succ_le_of_lt (by positivity)
  simpa [logShell] using Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) h

private theorem logShell_succ (m : ℕ) : logShell (m + 1) = logShell m ^ 2 := by
  unfold logShell
  rw [pow_succ (2 : ℕ) m, pow_mul]

private theorem logShell_mono : StrictMono logShell := by
  apply strictMono_nat_of_lt_succ
  intro m
  rw [logShell_succ, pow_two]
  have hm := logShell_two_le m
  simpa only [one_mul] using
    Nat.mul_lt_mul_of_pos_right (show 1 < logShell m by omega) (show 0 < logShell m by omega)

private theorem logShell_log (m : ℕ) :
    Real.log (logShell m) = (2 : ℝ) ^ m * Real.log 2 := by
  simp only [logShell, Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]

private theorem logShell_log_pos (m : ℕ) : 0 < Real.log (logShell m) := by
  have h := logShell_two_le m
  exact Real.log_pos (by exact_mod_cast (show 1 < logShell m by omega))

private theorem rigidReciprocal_shell_le (m : ℕ) :
    rigidPrimeReciprocalWeight (logShell (m + 1)) - rigidPrimeReciprocalWeight (logShell m) ≤
      rigidPrimeTruncatedLogWeight (logShell (m + 1)) / Real.log (logShell m) := by
  classical
  let lo := logShell m
  let hi := logShell (m + 1)
  let f (n : ℕ) : ℝ := if RigidPrime n then (1 : ℝ) / n else 0
  let g (n : ℕ) : ℝ := (if RigidPrime n then Real.log n else 0) / n
  have hLU : lo ≤ hi := logShell_mono.monotone (Nat.le_succ m)
  have hln : 0 < Real.log lo := logShell_log_pos m
  have hL0 : (0 : ℝ) < lo := by
    have h := logShell_two_le m
    exact_mod_cast (show 0 < logShell m by omega)
  have hterm (n : ℕ) (hn : n ∈ Finset.Ico lo hi) : f n ≤ g n / Real.log lo := by
    by_cases hp : RigidPrime n
    · have hn0 : (0 : ℝ) < n := by exact_mod_cast hp.1.pos
      have hlog : Real.log lo ≤ Real.log n := Real.log_le_log hL0
        (by exact_mod_cast (Finset.mem_Ico.mp hn).1)
      simp only [f, g, hp, if_true]
      rw [div_right_comm]
      exact div_le_div_of_nonneg_right ((le_div_iff₀ hln).mpr (by simpa using hlog)) hn0.le
    · simp [f, g, hp]
  have hg0 (n : ℕ) : 0 ≤ g n := by
    dsimp [g]
    split_ifs with h
    · exact div_nonneg (Real.log_nonneg (by exact_mod_cast h.1.one_lt.le)) (by positivity)
    · simp
  calc
    _ = ∑ n ∈ Finset.Ico lo hi, f n := (Finset.sum_Ico_eq_sub f hLU).symm
    _ ≤ ∑ n ∈ Finset.Ico lo hi, g n / Real.log lo := Finset.sum_le_sum hterm
    _ = (∑ n ∈ Finset.Ico lo hi, g n) / Real.log lo := by rw [Finset.sum_div]
    _ ≤ _ := div_le_div_of_nonneg_right
      (Finset.sum_le_sum_of_subset_of_nonneg
        (fun n hn => Finset.mem_range.mpr (Finset.mem_Ico.mp hn).2) (fun n _ _ => hg0 n)) hln.le

private theorem logShell_id_le : ∀ m : ℕ, m ≤ logShell m
  | 0 => Nat.zero_le _
  | m + 1 => Nat.succ_le_of_lt ((logShell_id_le m).trans_lt (logShell_mono (Nat.lt_succ_self m)))

private theorem logShell_find_interval (X N : ℕ) (hX : logShell N ≤ X) :
    ∃ m : ℕ, N ≤ m ∧ logShell m ≤ X ∧ X < logShell (m + 1) := by
  have hex : ∃ m : ℕ, X < logShell m := ⟨X + 1, (Nat.lt_succ_self X).trans_le (logShell_id_le _)⟩
  let j := Nat.find hex
  have hj := Nat.find_spec hex
  change X < logShell j at hj
  have hj0 : j ≠ 0 := by
    intro h
    rw [h] at hj
    exact (not_lt_of_ge ((logShell_mono.monotone (Nat.zero_le N)).trans hX)) hj
  let m := j - 1
  have hms : m + 1 = j := Nat.sub_add_cancel (Nat.pos_of_ne_zero hj0)
  have hmX : logShell m ≤ X := by
    apply Nat.le_of_not_gt
    intro h
    have he : j ≤ m := Nat.find_min' hex h
    omega
  refine ⟨m, ?_, hmX, hms.symm ▸ hj⟩
  apply Nat.le_of_not_gt
  intro h
  have hle := logShell_mono.monotone (show m + 1 ≤ N by omega)
  rw [hms] at hle
  exact (not_lt_of_ge (hle.trans hX)) hj

private theorem logShell_log_log (m : ℕ) :
    Real.log (Real.log (logShell m)) = (m : ℝ) * Real.log 2 + Real.log (Real.log 2) := by
  rw [logShell_log, Real.log_mul (by positivity) (Real.log_pos (by norm_num)).ne',
    Real.log_pow]

/-- Ordinary finite reciprocal sums of the rigid primes are `o(log log X)`.
The doubled logarithmic cutoffs make each tail shell cost arbitrarily little. -/
theorem rigidPrimeReciprocalWeight_eventually_lt (e : ℝ) (he : 0 < e) :
    ∀ᶠ X : ℕ in atTop, rigidPrimeReciprocalWeight X / Real.log (Real.log X) < e := by
  let c := Real.log 2
  have hc : 0 < c := Real.log_pos (by norm_num)
  let d := e * c / 8
  have hd : 0 < d := by dsimp [d]; positivity
  obtain ⟨N, hN⟩ := eventually_atTop.mp (rigidPrimeTruncatedLogWeight_eventually_lt (d / 2) (by positivity))
  let C := rigidPrimeReciprocalWeight (logShell N)
  have hstep (m : ℕ) (hm : N ≤ m) :
      rigidPrimeReciprocalWeight (logShell (m + 1)) ≤ rigidPrimeReciprocalWeight (logShell m) + d := by
    have hmN : N ≤ logShell (m + 1) := (hm.trans (Nat.le_succ _)).trans (logShell_id_le _)
    have he := (div_lt_iff₀ (logShell_log_pos (m + 1))).mp (hN _ hmN)
    have hlogs : Real.log (logShell (m + 1)) = 2 * Real.log (logShell m) := by
      rw [logShell_succ, Nat.cast_pow, Real.log_pow]
      norm_num
    rw [hlogs] at he
    have hu : rigidPrimeTruncatedLogWeight (logShell (m + 1)) / Real.log (logShell m) ≤ d :=
      (div_le_iff₀ (logShell_log_pos m)).mpr (by linarith only [he])
    linarith only [(rigidReciprocal_shell_le m).trans hu]
  have hGrow (m : ℕ) (hm : N ≤ m) : rigidPrimeReciprocalWeight (logShell m) ≤ C + d * m := by
    induction m, hm using Nat.le_induction with
    | base => exact le_add_of_nonneg_right (by positivity)
    | succ m hm ih =>
      have hp := (hstep m hm).trans (add_le_add_right ih d)
      push_cast
      linarith only [hp]
  obtain ⟨T, hT⟩ := exists_nat_gt (max (C / d) (-2 * Real.log c / c))
  let B := max (max T N) 1
  apply eventually_atTop.mpr
  refine ⟨logShell B, ?_⟩
  intro X hX
  obtain ⟨m, hmB, hmX, hXnext⟩ := logShell_find_interval X B hX
  have hN' : N ≤ m := (le_max_right T N).trans ((le_max_left _ 1).trans hmB)
  have hT' : T ≤ m := (le_max_left T N).trans ((le_max_left _ 1).trans hmB)
  have hm1 : 1 ≤ m := (le_max_right _ 1).trans hmB
  have hmR : (1 : ℝ) ≤ m := by exact_mod_cast hm1
  have hmT : (T : ℝ) ≤ m := by exact_mod_cast hT'
  have hC : C ≤ d * m := by
    have he := (div_le_iff₀ hd).mp ((le_max_left _ _).trans (hT.le.trans hmT))
    linarith
  have hlogShell : (m : ℝ) * c / 2 ≤ Real.log (Real.log (logShell m)) := by
    rw [logShell_log_log]
    change (m : ℝ) * c / 2 ≤ (m : ℝ) * c + Real.log c
    have he := (div_le_iff₀ hc).mp ((le_max_right _ _).trans (hT.le.trans hmT))
    linarith
  have hlog : Real.log (Real.log (logShell m)) ≤ Real.log (Real.log X) :=
    Real.log_le_log (logShell_log_pos m) (Real.log_le_log
      (by exact_mod_cast (show 0 < logShell m from (logShell_two_le m).trans_lt' (by decide))) (by exact_mod_cast hmX))
  have hden : 0 < Real.log (Real.log X) := by
    have hpos : 0 < (m : ℝ) * c / 2 := by positivity
    exact hpos.trans_le (hlogShell.trans hlog)
  apply (div_lt_iff₀ hden).mpr
  have hbound := (rigidPrimeReciprocalWeight_mono hXnext.le).trans
    (hGrow (m + 1) (hN'.trans (Nat.le_succ _)))
  have hE := mul_le_mul_of_nonneg_left (hlogShell.trans hlog) he.le
  dsimp [d] at hC hbound
  push_cast at hbound
  nlinarith only [hC, hbound, hE, mul_pos he hc, mul_nonneg (mul_nonneg he.le hc.le) (sub_nonneg.mpr hmR)]

noncomputable def allPrimeReciprocalWeight (X : ℕ) : ℝ :=
  ∑ p ∈ X.primesBelow, (1 : ℝ) / p

theorem log_log_le_two_allPrimeReciprocalWeight {X : ℕ} (hX : 1 < X) :
    Real.log (Real.log X) ≤ 2 * allPrimeReciprocalWeight X := by
  classical
  let f : ℕ →* ℝ :=
    { toFun := fun n => (n : ℝ)⁻¹
      map_one' := by simp
      map_mul' := by intro a b; simp [Nat.cast_mul, mul_comm] }
  have hf (p : ℕ) (hp : p.Prime) : ‖f p‖ < 1 := by
    change ‖(p : ℝ)⁻¹‖ < 1
    have hpp : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
    rw [Real.norm_of_nonneg (by positivity), inv_lt_one₀ (by positivity)]
    exact hpp
  obtain ⟨_, hE⟩ := EulerProduct.summable_and_hasSum_smoothNumbers_prod_primesBelow_geometric
    (f := f) (fun hp => hf _ hp) X
  let emb (k : Fin (X - 1)) : X.smoothNumbers :=
    ⟨k.val + 1, Nat.mem_smoothNumbers_of_lt (by omega) (by have := k.isLt; omega)⟩
  have hemb : Function.Injective emb := by
    intro a b h
    apply Fin.ext
    have he := congrArg Subtype.val h
    change a.val + 1 = b.val + 1 at he
    omega
  have hsum := hE.summable.sum_le_tsum (Finset.univ.image emb) (fun n _ =>
    show 0 ≤ ((n : ℕ) : ℝ)⁻¹ by positivity)
  rw [Finset.sum_image (fun a _ b _ h => hemb h)] at hsum
  change (∑ k : Fin (X - 1), f (emb k).val) ≤ ∑' n : X.smoothNumbers, f n.val at hsum
  rw [hE.tsum_eq] at hsum
  have hh : (harmonic (X - 1) : ℝ) ≤ ∏ p ∈ X.primesBelow, (1 - (p : ℝ)⁻¹)⁻¹ := by
    rw [harmonic]
    push_cast
    rw [← Fin.sum_univ_eq_sum_range]
    simpa [f, emb] using hsum
  have hlog : Real.log X ≤ ∏ p ∈ X.primesBelow, (1 - (p : ℝ)⁻¹)⁻¹ := by
    have h := log_add_one_le_harmonic (X - 1)
    rw [Nat.sub_add_cancel (by omega : 1 ≤ X)] at h
    exact h.trans hh
  have hupper : (∏ p ∈ X.primesBelow, (1 - (p : ℝ)⁻¹)⁻¹) ≤
      Real.exp (2 * allPrimeReciprocalWeight X) := by
    unfold allPrimeReciprocalWeight
    rw [Finset.mul_sum, Real.exp_sum]
    apply Finset.prod_le_prod
    · intro p hp
      have hp1 : (1 : ℝ) < p := by exact_mod_cast (Nat.prime_of_mem_primesBelow hp).one_lt
      have hinv : (p : ℝ)⁻¹ < 1 := (inv_lt_one₀ (by positivity)).mpr hp1
      exact inv_nonneg.mpr (sub_nonneg.mpr hinv.le)
    · intro p hp
      have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primesBelow hp).two_le
      have hp0 : 0 < (p : ℝ) := by linarith
      have hinv : (p : ℝ)⁻¹ ≤ 1 / 2 := by
        rw [← one_div]
        exact div_le_div_of_nonneg_left (by norm_num) (by norm_num) hp2
      have hpos : 0 < 1 - (p : ℝ)⁻¹ := by linarith
      have hle := Real.log_le_sub_one_of_pos (inv_pos.mpr hpos)
      have hle' : (1 - (p : ℝ)⁻¹)⁻¹ - 1 ≤ 2 * ((1 : ℝ) / p) := by
        rw [sub_le_iff_le_add, ← one_div, div_le_iff₀ hpos, one_div]
        nlinarith only [hinv, mul_nonneg (inv_nonneg.mpr hp0.le) (sub_nonneg.mpr hinv)]
      rw [← Real.exp_log (inv_pos.mpr hpos)]
      exact Real.exp_le_exp.mpr (hle.trans hle')
  have hX' : (1 : ℝ) < X := by exact_mod_cast hX
  have h := Real.log_le_log (Real.log_pos hX') (hlog.trans hupper)
  rwa [Real.log_exp] at h

/-- Rigid primes have zero proportion in the harmonic weighting of primes.
This does not assert zero ordinary prime-counting density. -/
theorem rigidPrimeHarmonicRelative_eventually_lt (e : ℝ) (he : 0 < e) :
    ∀ᶠ X : ℕ in atTop, rigidPrimeReciprocalWeight X / allPrimeReciprocalWeight X < e := by
  have hlog : Tendsto (fun X : ℕ => Real.log X) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hll : Tendsto (fun X : ℕ => Real.log (Real.log X)) atTop atTop :=
    Real.tendsto_log_atTop.comp hlog
  filter_upwards [rigidPrimeReciprocalWeight_eventually_lt (e / 2) (by positivity),
    (tendsto_atTop.1 hll) 1, eventually_gt_atTop (1 : ℕ)] with X hr hl hX
  have hpos : 0 < Real.log (Real.log X) := by linarith
  have htotal := log_log_le_two_allPrimeReciprocalWeight hX
  have hp : 0 < allPrimeReciprocalWeight X := by linarith
  apply (div_lt_iff₀ hp).mpr
  calc
    _ < (e / 2) * Real.log (Real.log X) := (div_lt_iff₀ hpos).mp hr
    _ ≤ _ := by
      have hle := mul_le_mul_of_nonneg_left htotal (show 0 ≤ e / 2 by positivity)
      nlinarith only [hle]

end ExceptionalDensity

/-- Only primes at or beyond the certified interval can remain in the target. -/
theorem erdos_242_iff_rigid_remaining_after_block :
    (∀ n : ℕ, 2 < n → ∃ x y z : ℕ, 1 ≤ x ∧ x < y ∧ y < z ∧
      (4 / n : ℚ) = 1 / x + 1 / y + 1 / z) ↔
      (∀ p : ℕ, RigidPrime p → p % 120120 ∈ remaining120120 → 120120 ≤ p → ES p) := by
  rw [erdos_242_iff_rigid_remaining120120]
  refine ⟨fun h p hp hm _ => h p hp hm, ?_⟩
  intro h p hp hm
  by_cases hl : p < 120120
  · exact ES_prime_lt_120120 hp.1 hl
  · exact h p hp hm (by omega)

/-- **Exact end-to-end bridge for the remaining block.** The original
`erdos_242` statement is equivalent to the same-offset `e,f` divisor criterion
on every certified remaining rigid prime. This is only a reformulation of the
conditional remaining target: it supplies **no** unconditional proof and still
requires the unresolved coverage of `remaining120120`. -/
theorem erdos_242_iff_rigid_remaining_after_block_divisors :
    (∀ n : ℕ, 2 < n → ∃ x y z : ℕ, 1 ≤ x ∧ x < y ∧ y < z ∧
      (4 / n : ℚ) = 1 / x + 1 / y + 1 / z) ↔
      (∀ p : ℕ, RigidPrime p → p % 120120 ∈ remaining120120 → 120120 ≤ p →
        ∃ r x e f : ℕ, 0 < r ∧ r < p ∧ 4 * x = p + r ∧
          0 < e ∧ 0 < f ∧ e ∣ x ∧ f ∣ x ∧
            (r ∣ e + f ∨ r ∣ p * e + f)) := by
  rw [erdos_242_iff_rigid_remaining_after_block]
  constructor
  · intro h p hp hm hge
    have hp4 : p % 4 = 1 := by
      rcases hp.2.2.1 with hm4 | hm4 | hm4 | hm4 | hm4 | hm4 <;> omega
    obtain ⟨r, x, d, hr, hrp, hx, hd, hsq, hbr⟩ :=
      (ES_iff_short_offset_branches hp.1 hp4).mp (h p hp hm hge)
    obtain ⟨e, f, he, hf, hex, hfx, hbr'⟩ :=
      (offset_branches_iff_x_divisors hp.1 hp4 hr hrp hx).mp ⟨d, hd, hsq, hbr⟩
    exact ⟨r, x, e, f, hr, hrp, hx, he, hf, hex, hfx, hbr'⟩
  · intro h p hp hm hge
    have hp4 : p % 4 = 1 := by
      rcases hp.2.2.1 with hm4 | hm4 | hm4 | hm4 | hm4 | hm4 <;> omega
    obtain ⟨r, x, e, f, hr, hrp, hx, he, hf, hex, hfx, hbr⟩ := h p hp hm hge
    obtain ⟨d, hd, hsq, hbr'⟩ :=
      (offset_branches_iff_x_divisors hp.1 hp4 hr hrp hx).mpr
        ⟨e, f, he, hf, hex, hfx, hbr⟩
    exact (ES_iff_short_offset_branches hp.1 hp4).mpr
      ⟨r, x, d, hr, hrp, hx, hd, hsq, hbr'⟩

private def extraRules120120 : List ResidueRule :=
  [.unweighted 1 5 39 34, .unweighted 5 1 39 31,
   .unweighted 2 9 143 67, .unweighted 9 2 143 111,
   .unweighted 1 6 143 137, .unweighted 3 4 143 94,
   .unweighted 4 3 143 35, .unweighted 6 1 143 119]

private theorem extraRules120120_checked :
    extraRules120120.all (fun w => w.valid && decide (w.period ∣ 120120)) = true := by decide

/-- Additional checked residue rules, keeping the original block certificate intact. -/
def remaining120120Refined : List ℕ :=
  remaining120120.filter fun c => !(extraRules120120.any (ResidueRule.matches c))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem remaining120120Refined_count : remaining120120Refined.length = 204 := by rfl

theorem es_or_remaining120120Refined {p : ℕ} (hp : p.Prime) (hp4 : p % 4 = 1)
    (hm : p % 120120 ∈ remaining120120) :
    ES p ∨ p % 120120 ∈ remaining120120Refined := by
  by_cases h : extraRules120120.any (ResidueRule.matches (p % 120120)) = true
  · exact Or.inl (es_of_checked_rule hp hp4 extraRules120120_checked h)
  · exact Or.inr (List.mem_filter.mpr ⟨hm, by simp [h]⟩)

/-- The original conjecture reduces to the 204 refined candidate classes. -/
theorem erdos_242_iff_rigid_remaining_refined_after_block :
    (∀ n : ℕ, 2 < n → ∃ x y z : ℕ, 1 ≤ x ∧ x < y ∧ y < z ∧
      (4 / n : ℚ) = 1 / x + 1 / y + 1 / z) ↔
      (∀ p : ℕ, RigidPrime p → p % 120120 ∈ remaining120120Refined →
        120120 ≤ p → ES p) := by
  rw [erdos_242_iff_rigid_remaining_after_block]
  constructor
  · intro h p hp hm hge
    exact h p hp (List.mem_filter.mp hm).1 hge
  · intro h p hp hm hge
    have hp4 : p % 4 = 1 := by
      rcases hp.2.2.1 with h1 | h1 | h1 | h1 | h1 | h1 <;> omega
    exact (es_or_remaining120120Refined hp.1 hp4 hm).elim id (fun hm' => h p hp hm' hge)

private theorem es_of_moving_divisor {p a u r : ℕ}
    (hp : 0 < p) (ha : 0 < a) (hu : 0 < u) (hr : 0 < r)
    (h : (4 * a * u) * r ∣ p + r + (4 * a * u) * u) : ES p := by
  have hb : 0 < 4 * a * u := by positivity
  have hd : 4 * a * u ∣ p + r :=
    (Nat.dvd_add_iff_left (dvd_mul_right (4 * a * u) u)).mpr
      ((dvd_mul_right (4 * a * u) r).trans h)
  obtain ⟨v, hv⟩ := hd
  have hv0 : 0 < v := by
    by_contra! hz
    have hz' : v = 0 := by omega
    simp [hz'] at hv
    omega
  have hsum : r ∣ v + u := by
    apply Nat.dvd_of_mul_dvd_mul_left hb
    rwa [Nat.mul_add, ← hv]
  have hux : u ∣ a * u * v := ⟨a * v, by ring⟩
  have hvx : v ∣ a * u * v := dvd_mul_left v (a * u)
  have hx : 4 * (a * u * v) = p + r := by
    rw [hv]
    ring
  exact es_divisor_pair p r (a * u * v) u v hp hr hx hu hv0
    (Dvd.dvd.mul_left hux p) (Dvd.dvd.mul_left hvx p) (by simpa [add_comm] using hsum)

private theorem es_of_constant_pair {p r u v : ℕ}
    (hp : 0 < p) (hr : 0 < r) (hu : 0 < u) (hv : 0 < v)
    (hsum : r ∣ u + v) (h : 4 * u * v ∣ p + r) : ES p := by
  obtain ⟨k, hk⟩ := h
  have hux : u ∣ k * u * v := ⟨k * v, by ring⟩
  have hvx : v ∣ k * u * v := dvd_mul_left v (k * u)
  apply es_divisor_pair p r (k * u * v) u v hp hr _ hu hv
    (Dvd.dvd.mul_left hux p) (Dvd.dvd.mul_left hvx p) hsum
  rw [hk]
  ring

private theorem offset_rule_dvd {p m c s : ℕ} (hm : m ∣ 120120)
    (hp : (p % 120120) % m = c) (hc : m ∣ c + s) : m ∣ p + s := by
  rw [Nat.mod_mod_of_dvd _ hm] at hp
  apply Nat.dvd_of_mod_eq_zero
  rw [← Nat.mod_add_mod, hp]
  exact Nat.mod_eq_zero_of_dvd hc

private theorem es_of_weighted_offset_pair {p r u v : ℕ} (hp : 0 < p)
    (hr : 0 < r) (hu : 0 < u) (hv : 0 < v)
    (h : 4 * u * v ∣ p + r) (hsum : r ∣ p * u + v) : ES p := by
  obtain ⟨a, ha⟩ := h
  have hx : 4 * (a * u * v) = p + r := by
    rw [ha]
    ring
  have hux : u ∣ a * u * v := ⟨a * v, by ring⟩
  have hvx : v ∣ a * u * v := dvd_mul_left v (a * u)
  exact es_divisor_pair p r (a * u * v) (p * u) v hp hr hx (Nat.mul_pos hp hu) hv
    (Nat.mul_dvd_mul (dvd_refl p) hux) (Dvd.dvd.mul_left hvx p) hsum

private def extraOffsetMatches (c : ℕ) : Bool :=
  (c % 572 == 509) || ((c % 1716 == 1237) || ((c % 5720 == 2961) ||
    ((c % 572 == 457) || ((c % 4004 == 3929) || ((c % 12012 == 11785) ||
      ((c % 4004 == 2349) || ((c % 12012 == 9601) || (c % 24024 == 5737))))))))

private theorem es_of_extraOffsetMatches {p : ℕ} (hp : 0 < p)
    (h : extraOffsetMatches (p % 120120) = true) : ES p := by
  simp only [extraOffsetMatches, Bool.or_eq_true, beq_iff_eq] at h
  rcases h with h | h | h | h | h | h | h | h | h
  · apply es_of_moving_divisor (a := 13) (u := 1) (r := 11) hp (by decide) (by decide) (by decide)
    simpa [Nat.add_assoc] using (offset_rule_dvd (m := 572) (s := 63) (by decide) h (by decide))
  · apply es_of_moving_divisor (a := 13) (u := 3) (r := 11) hp (by decide) (by decide) (by decide)
    simpa [Nat.add_assoc] using (offset_rule_dvd (m := 1716) (s := 479) (by decide) h (by decide))
  · apply es_of_moving_divisor (a := 1) (u := 26) (r := 55) hp (by decide) (by decide) (by decide)
    simpa [Nat.add_assoc] using (offset_rule_dvd (m := 5720) (s := 2759) (by decide) h (by decide))
  · apply es_of_moving_divisor (a := 1) (u := 13) (r := 11) hp (by decide) (by decide) (by decide)
    simpa [Nat.add_assoc] using (offset_rule_dvd (m := 572) (s := 687) (by decide) h (by decide))
  · exact es_of_constant_pair (r := 75) (u := 7) (v := 143) hp (by decide) (by decide)
      (by decide) (by decide) (offset_rule_dvd (m := 4004) (s := 75) (by decide) h (by decide))
  · apply es_of_moving_divisor (a := 21) (u := 1) (r := 143) hp (by decide) (by decide) (by decide)
    simpa [Nat.add_assoc] using (offset_rule_dvd (m := 12012) (s := 227) (by decide) h (by decide))
  · rw [Nat.mod_mod_of_dvd _ (by decide : 4004 ∣ 120120)] at h
    let k := p / 4004
    have hk : p = 4004 * k + 2349 := by dsimp [k]; omega
    -- The offset varies with the quotient, while the two divisors stay fixed.
    apply es_of_weighted_offset_pair (r := 196 * k + 115) (u := 7) (v := 2) hp
      (by omega) (by decide) (by decide)
    · exact ⟨75 * k + 44, by omega⟩
    · exact ⟨143, by omega⟩
  · rw [Nat.mod_mod_of_dvd _ (by decide : 12012 ∣ 120120)] at h
    let k := p / 12012
    have hk : p = 12012 * k + 9601 := by dsimp [k]; omega
    apply es_of_weighted_offset_pair (r := 143) (u := 7) (v := 3) hp
      (by decide) (by decide) (by decide)
    · exact ⟨143 * k + 116, by omega⟩
    · exact ⟨588 * k + 470, by omega⟩
  · rw [Nat.mod_mod_of_dvd _ (by decide : 24024 ∣ 120120)] at h
    let k := p / 24024
    have hk : p = 24024 * k + 5737 := by dsimp [k]; omega
    apply es_of_weighted_offset_pair (r := 143) (u := 42) (v := 1) hp
      (by decide) (by decide) (by decide)
    · exact ⟨143 * k + 35, by omega⟩
    · exact ⟨7056 * k + 1685, by omega⟩

/-- The refined sieve with fixed- and moving-offset rules. -/
def remaining120120Offset : List ℕ :=
  remaining120120Refined.filter fun c => !(extraOffsetMatches c)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem remaining120120Offset_count : remaining120120Offset.length = 192 := by rfl

theorem es_or_remaining120120Offset {p : ℕ} (hp : 0 < p)
    (hm : p % 120120 ∈ remaining120120Refined) :
    ES p ∨ p % 120120 ∈ remaining120120Offset := by
  by_cases h : extraOffsetMatches (p % 120120) = true
  · exact Or.inl (es_of_extraOffsetMatches hp h)
  · exact Or.inr (List.mem_filter.mpr ⟨hm, by simp [h]⟩)

/-- The ordered conjecture is equivalent to coverage of the remaining 192 classes. -/
theorem erdos_242_iff_rigid_remaining_offset_after_block :
    (∀ n : ℕ, 2 < n → ∃ x y z : ℕ, 1 ≤ x ∧ x < y ∧ y < z ∧
      (4 / n : ℚ) = 1 / x + 1 / y + 1 / z) ↔
      (∀ p : ℕ, RigidPrime p → p % 120120 ∈ remaining120120Offset →
        120120 ≤ p → ES p) := by
  rw [erdos_242_iff_rigid_remaining_refined_after_block]
  constructor
  · intro h p hp hm hge
    exact h p hp (List.mem_filter.mp hm).1 hge
  · intro h p hp hm hge
    exact (es_or_remaining120120Offset hp.1.pos hm).elim id (fun hm' => h p hp hm' hge)

/-- At offset 11, the powers of 3 dividing 9 have ratios covering all five
square unit residues, so a nonsquare residue of p supplies a weighted pair. -/
theorem ES_of_offset11_power_pair {p : ℕ} (hp : 0 < p) (h36 : p % 36 = 25)
    (h11 : p % 11 = 2 ∨ p % 11 = 6 ∨ p % 11 = 7 ∨ p % 11 = 8 ∨ p % 11 = 10) :
    ES p := by
  have h36d : 36 ∣ p + 11 := by omega
  rcases h11 with h | h | h | h | h
  · exact es_of_weighted_offset_pair (r := 11) (u := 1) (v := 9) hp
      (by decide) (by decide) (by decide) (by simpa using h36d) (by omega)
  · exact es_of_weighted_offset_pair (r := 11) (u := 9) (v := 1) hp
      (by decide) (by decide) (by decide) (by simpa using h36d) (by omega)
  · exact es_of_weighted_offset_pair (r := 11) (u := 3) (v := 1) hp
      (by decide) (by decide) (by decide) (by omega) (by omega)
  · exact es_of_weighted_offset_pair (r := 11) (u := 1) (v := 3) hp
      (by decide) (by decide) (by decide) (by omega) (by omega)
  · exact es_of_weighted_offset_pair (r := 11) (u := 1) (v := 1) hp
      (by decide) (by decide) (by decide) (by omega) (by omega)

private def offset11LiftMatches (c : ℕ) : Bool :=
  (c % 36 == 25) && ((c % 11 == 2) || ((c % 11 == 6) ||
    ((c % 11 == 7) || ((c % 11 == 8) || (c % 11 == 10)))))

/-- Lift each candidate at modulus 120120 three ways and remove the new
offset-11 classes. -/
def remaining360360 : List ℕ :=
  (liftResidues 120120 3 remaining120120Offset).filter fun c => !(offset11LiftMatches c)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem remaining360360_count : remaining360360.length = 566 := by rfl

theorem es_or_remaining360360 {p : ℕ} (hp : 0 < p)
    (hm : p % 120120 ∈ remaining120120Offset) :
    ES p ∨ p % 360360 ∈ remaining360360 := by
  by_cases h : offset11LiftMatches (p % 360360) = true
  · simp only [offset11LiftMatches, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq,
      Nat.mod_mod_of_dvd _ (by decide : 36 ∣ 360360),
      Nat.mod_mod_of_dvd _ (by decide : 11 ∣ 360360)] at h
    exact Or.inl (ES_of_offset11_power_pair hp h.1 h.2)
  · right
    have hl : p % 360360 ∈ liftResidues 120120 3 remaining120120Offset := by
      apply mem_liftResidues (by decide)
        (show p % 360360 < 120120 * 3 from Nat.mod_lt p (by decide))
      rwa [Nat.mod_mod_of_dvd _ (by decide : 120120 ∣ 360360)]
    exact List.mem_filter.mpr ⟨hl, by simp [h]⟩

/-- The ordered conjecture with the additional factor-of-9 sieve applied. -/
theorem erdos_242_iff_rigid_remaining360360_after_block :
    (∀ n : ℕ, 2 < n → ∃ x y z : ℕ, 1 ≤ x ∧ x < y ∧ y < z ∧
      (4 / n : ℚ) = 1 / x + 1 / y + 1 / z) ↔
      (∀ p : ℕ, RigidPrime p → p % 360360 ∈ remaining360360 →
        120120 ≤ p → ES p) := by
  rw [erdos_242_iff_rigid_remaining_offset_after_block]
  constructor
  · intro h p hp hm hge
    have hl := (List.mem_filter.mp hm).1
    obtain ⟨c, hc, hj⟩ := List.mem_flatMap.mp hl
    obtain ⟨j, _, he⟩ := List.mem_map.mp hj
    have hcM : c < 120120 := by
      have h₁ := (List.mem_filter.mp hc).1
      have h₂ := (List.mem_filter.mp h₁).1
      exact (of_decide_eq_true (List.all_eq_true.mp remaining120120_reduced c h₂)).1
    have hcm : c = p % 120120 := calc
      c = (c + 120120 * j) % 120120 := by
        rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hcM]
      _ = (p % 360360) % 120120 := congrArg (· % 120120) he
      _ = p % 120120 := Nat.mod_mod_of_dvd _ (by decide)
    exact h p hp (hcm ▸ hc) hge
  · intro h p hp hm hge
    exact (es_or_remaining360360 hp.1.pos hm).elim id (fun hm' => h p hp hm' hge)

private def extraRules360360 : List ResidueRule :=
  [.unweighted 1 5 99 94, .weighted 13 9 383 85,
   .unweighted 2 7 1287 640, .unweighted 7 2 1287 919]

private theorem extraRules360360_checked :
    extraRules360360.all (fun w => w.valid && decide (w.period ∣ 360360)) = true := by decide

private def offset63LiftMatches (c : ℕ) : Bool :=
  (c % 6552 == 2641) || ((c % 6552 == 6385) || (c % 6552 == 4825))

private theorem es_of_offset63LiftMatches {p : ℕ} (hp : 0 < p)
    (h : offset63LiftMatches (p % 360360) = true) : ES p := by
  simp only [offset63LiftMatches, Bool.or_eq_true, beq_iff_eq,
    Nat.mod_mod_of_dvd _ (by decide : 6552 ∣ 360360)] at h
  let k := p / 6552
  rcases h with h | h | h
  · have hk : p = 6552 * k + 2641 := by dsimp [k]; omega
    apply es_of_weighted_offset_pair (r := 63) (u := 13) (v := 2) hp
      (by decide) (by decide) (by decide)
    · exact ⟨63 * k + 26, by omega⟩
    · exact ⟨1352 * k + 545, by omega⟩
  · have hk : p = 6552 * k + 6385 := by dsimp [k]; omega
    apply es_of_moving_divisor (a := 26) (u := 1) (r := 63) hp
      (by decide) (by decide) (by decide)
    exact ⟨k + 1, by omega⟩
  · have hk : p = 6552 * k + 4825 := by dsimp [k]; omega
    apply es_of_weighted_offset_pair (r := 63) (u := 1) (v := 26) hp
      (by decide) (by decide) (by decide)
    · exact ⟨63 * k + 47, by omega⟩
    · exact ⟨104 * k + 77, by omega⟩

/-- Additional rules at the same modulus, leaving the original lift intact. -/
def remaining360360Refined : List ℕ :=
  remaining360360.filter fun c =>
    !((extraRules360360.any (ResidueRule.matches c)) || offset63LiftMatches c)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem remaining360360Refined_count : remaining360360Refined.length = 553 := by rfl

theorem es_or_remaining360360Refined {p : ℕ} (hp : p.Prime) (hp4 : p % 4 = 1)
    (hm : p % 360360 ∈ remaining360360) :
    ES p ∨ p % 360360 ∈ remaining360360Refined := by
  by_cases h : extraRules360360.any (ResidueRule.matches (p % 360360)) = true
  · exact Or.inl (es_of_checked_rule hp hp4 extraRules360360_checked h)
  · by_cases h' : offset63LiftMatches (p % 360360) = true
    · exact Or.inl (es_of_offset63LiftMatches hp.pos h')
    · exact Or.inr (List.mem_filter.mpr ⟨hm, by simp [h, h']⟩)

/-- The ordered conjecture reduces to coverage of the 553 refined classes. -/
theorem erdos_242_iff_rigid_remaining360360_refined_after_block :
    (∀ n : ℕ, 2 < n → ∃ x y z : ℕ, 1 ≤ x ∧ x < y ∧ y < z ∧
      (4 / n : ℚ) = 1 / x + 1 / y + 1 / z) ↔
      (∀ p : ℕ, RigidPrime p → p % 360360 ∈ remaining360360Refined →
        120120 ≤ p → ES p) := by
  rw [erdos_242_iff_rigid_remaining360360_after_block]
  constructor
  · intro h p hp hm hge
    exact h p hp (List.mem_filter.mp hm).1 hge
  · intro h p hp hm hge
    have hp4 : p % 4 = 1 := by
      rcases hp.2.2.1 with h1 | h1 | h1 | h1 | h1 | h1 <;> omega
    exact (es_or_remaining360360Refined hp.1 hp4 hm).elim id (fun hm' => h p hp hm' hge)

private theorem es_of_mod2288_1489 {p : ℕ} (hp : 0 < p) (h : p % 2288 = 1489) : ES p := by
  let k := p / 2288
  have hk : p = 2288 * k + 1489 := by dsimp [k]; omega
  apply es_of_weighted_offset_pair (r := 484 * k + 315) (u := 11) (v := 1) hp
    (by omega) (by decide) (by decide)
  · exact ⟨63 * k + 41, by omega⟩
  · exact ⟨52, by omega⟩

private theorem es_of_mod624_553 {p : ℕ} (hp : 0 < p) (h : p % 624 = 553) : ES p := by
  apply es_of_moving_divisor (a := 2) (u := 2) (r := 39) hp
    (by decide) (by decide) (by decide)
  exact ⟨p / 624 + 1, by omega⟩

/-- The two rules cover complementary lifts of both base classes. -/
theorem es_of_merged_lift_classes {p : ℕ} (hp : 0 < p)
    (h : p % 360360 = 90721 ∨ p % 360360 = 210841) : ES p := by
  have hl : p % 720720 % 360360 = p % 360360 :=
    Nat.mod_mod_of_dvd p (by decide)
  have hlt : p % 720720 < 720720 := Nat.mod_lt _ (by decide)
  have he : p % 720720 = 90721 ∨ p % 720720 = 451081 ∨
      p % 720720 = 210841 ∨ p % 720720 = 571201 := by omega
  rcases he with he | he | he | he
  · apply es_of_mod2288_1489 hp
    rw [← Nat.mod_mod_of_dvd p (by decide : 2288 ∣ 720720), he]
  · apply es_of_mod624_553 hp
    rw [← Nat.mod_mod_of_dvd p (by decide : 624 ∣ 720720), he]
  · apply es_of_mod624_553 hp
    rw [← Nat.mod_mod_of_dvd p (by decide : 624 ∣ 720720), he]
  · apply es_of_mod2288_1489 hp
    rw [← Nat.mod_mod_of_dvd p (by decide : 2288 ∣ 720720), he]

private theorem es_of_four_lifts_88321 {p : ℕ} (hp : 0 < p)
    (h : p % 360360 = 88321) : ES p := by
  have hl : p % 1441440 % 360360 = p % 360360 :=
    Nat.mod_mod_of_dvd p (by decide)
  have hlt : p % 1441440 < 1441440 := Nat.mod_lt _ (by decide)
  have he : p % 1441440 = 88321 ∨ p % 1441440 = 448681 ∨
      p % 1441440 = 809041 ∨ p % 1441440 = 1169401 := by omega
  rcases he with he | he | he | he
  · have hr : p % 22176 = 21793 := by
      rw [← Nat.mod_mod_of_dvd p (by decide : 22176 ∣ 1441440), he]
    let k := p / 22176
    have hk : p = 22176 * k + 21793 := by dsimp [k]; omega
    apply es_of_weighted_offset_pair (r := 383) (u := 252) (v := k + 1) hp
      (by decide) (by decide) (by omega)
    · exact ⟨22, by omega⟩
    · exact ⟨14591 * k + 14339, by omega⟩
  · have hr : p % 1056 = 937 := by
      rw [← Nat.mod_mod_of_dvd p (by decide : 1056 ∣ 1441440), he]
    let k := p / 1056
    have hk : p = 1056 * k + 937 := by dsimp [k]; omega
    apply es_of_weighted_offset_pair (r := 119) (u := 8) (v := k + 1) hp
      (by decide) (by decide) (by omega)
    · exact ⟨33, by omega⟩
    · exact ⟨71 * k + 63, by omega⟩
  · have hr : p % 13728 = 12817 := by
      rw [← Nat.mod_mod_of_dvd p (by decide : 13728 ∣ 1441440), he]
    apply es_of_moving_divisor (a := 3) (u := 8) (r := 143) hp
      (by decide) (by decide) (by decide)
    exact ⟨p / 13728 + 1, by omega⟩
  · have hr : p % 880 = 761 := by
      rw [← Nat.mod_mod_of_dvd p (by decide : 880 ∣ 1441440), he]
    apply es_of_moving_divisor (a := 1) (u := 4) (r := 55) hp
      (by decide) (by decide) (by decide)
    exact ⟨p / 880 + 1, by omega⟩

/-- Additional classes removed without retaining the larger modulus. -/
def remaining360360Merged : List ℕ :=
  remaining360360Refined.filter fun c => (c != 90721) && (c != 210841) && (c != 88321)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem remaining360360Merged_count : remaining360360Merged.length = 550 := by rfl

/-- The ordered conjecture reduces to coverage of the 550 retained classes. -/
theorem erdos_242_iff_rigid_remaining360360_merged_after_block :
    (∀ n : ℕ, 2 < n → ∃ x y z : ℕ, 1 ≤ x ∧ x < y ∧ y < z ∧
      (4 / n : ℚ) = 1 / x + 1 / y + 1 / z) ↔
      (∀ p : ℕ, RigidPrime p → p % 360360 ∈ remaining360360Merged →
        120120 ≤ p → ES p) := by
  rw [erdos_242_iff_rigid_remaining360360_refined_after_block]
  constructor
  · intro h p hp hm hge
    exact h p hp (List.mem_filter.mp hm).1 hge
  · intro h p hp hm hge
    by_cases ha : p % 360360 = 90721
    · exact es_of_merged_lift_classes hp.1.pos (Or.inl ha)
    · by_cases hb : p % 360360 = 210841
      · exact es_of_merged_lift_classes hp.1.pos (Or.inr hb)
      · by_cases hc : p % 360360 = 88321
        · exact es_of_four_lifts_88321 hp.1.pos hc
        · exact h p hp (List.mem_filter.mpr ⟨hm, by simp [ha, hb, hc]⟩) hge

/-- After the certified block and the full ED2 family, the ordered
conjecture asks for a weighted short offset with composite odd part. -/
theorem erdos_242_iff_rigid_remaining_weighted_composite :
    (∀ n : ℕ, 2 < n → ∃ x y z : ℕ, 1 ≤ x ∧ x < y ∧ y < z ∧
      (4 / n : ℚ) = 1 / x + 1 / y + 1 / z) ↔
      (∀ p : ℕ, RigidPrime p → p % 360360 ∈ remaining360360Merged →
        120120 ≤ p → ¬ ED2Witness p →
        ∃ r x d : ℕ, 0 < r ∧ r < p ∧ 4 * x = p + r ∧
          0 < d ∧ d ∣ x ^ 2 ∧ r ∣ 4 * d + 1 ∧
          ∃ k m : ℕ, Odd m ∧ 1 < m ∧ ¬ m.Prime ∧ x = 2 ^ k * m) := by
  rw [erdos_242_iff_rigid_remaining360360_merged_after_block]
  have hp4 {p : ℕ} (hp : RigidPrime p) : p % 4 = 1 := by
    rcases hp.2.2.1 with h | h | h | h | h | h <;> omega
  constructor
  · intro h p hp hm hge hED2
    obtain ⟨r, x, d, hr, hrp, hx, hd, hdx, hdiv⟩ :=
      (ES_iff_weighted_short_offset_of_not_ED2 hp.1 (hp4 hp) hED2).mp (h p hp hm hge)
    exact ⟨r, x, d, hr, hrp, hx, hd, hdx, hdiv,
      rigid_weighted_composite_odd_part hp hr hrp hx hd hdx hdiv⟩
  · intro h p hp hm hge
    by_cases hED2 : ED2Witness p
    · exact ES_of_ED2Witness hp.1.pos hED2
    · obtain ⟨r, x, d, hr, hrp, hx, hd, hdx, hdiv, _⟩ := h p hp hm hge hED2
      exact (ES_iff_weighted_short_offset_of_not_ED2 hp.1 (hp4 hp) hED2).mpr
        ⟨r, x, d, hr, hrp, hx, hd, hdx, hdiv⟩

/-- The remaining witness can be sought by factoring a quadratic rather
than by enumerating the divisors of the offset-dependent `x^2`. -/
theorem erdos_242_iff_rigid_remaining_weighted_quadratic :
    (∀ n : ℕ, 2 < n → ∃ x y z : ℕ, 1 ≤ x ∧ x < y ∧ y < z ∧
      (4 / n : ℚ) = 1 / x + 1 / y + 1 / z) ↔
      (∀ p : ℕ, RigidPrime p → p % 360360 ∈ remaining360360Merged →
        120120 ≤ p → ¬ ED2Witness p → WeightedQuadraticWitness p) := by
  rw [erdos_242_iff_rigid_remaining_weighted_composite]
  constructor
  · intro h p hp hm hge hED2
    obtain ⟨r, x, d, hr, hrp, hx, hd, hdx, hdiv, _⟩ := h p hp hm hge hED2
    exact (rigid_weighted_short_iff_quadratic hp).mp ⟨r, x, d, hr, hrp, hx, hd, hdx, hdiv⟩
  · intro h p hp hm hge hED2
    obtain ⟨r, x, d, hr, hrp, hx, hd, hdx, hdiv⟩ :=
      (rigid_weighted_short_iff_quadratic hp).mpr (h p hp hm hge hED2)
    exact ⟨r, x, d, hr, hrp, hx, hd, hdx, hdiv,
      rigid_weighted_composite_odd_part hp hr hrp hx hd hdx hdiv⟩

/-- The ordered conjecture reduces to finding the single perturbation
parameter and a short factor passing its two divisibility tests. -/
theorem erdos_242_iff_rigid_remaining_weighted_perturbation :
    (∀ n : ℕ, 2 < n → ∃ x y z : ℕ, 1 ≤ x ∧ x < y ∧ y < z ∧
      (4 / n : ℚ) = 1 / x + 1 / y + 1 / z) ↔
      (∀ p : ℕ, RigidPrime p → p % 360360 ∈ remaining360360Merged →
        120120 ≤ p → ¬ ED2Witness p → WeightedPerturbationWitness p) := by
  rw [erdos_242_iff_rigid_remaining_weighted_quadratic]
  constructor
  · intro h p hp hm hge hED2
    exact (rigid_weighted_short_iff_perturbation hp).mp
      ((rigid_weighted_short_iff_quadratic hp).mpr (h p hp hm hge hED2))
  · intro h p hp hm hge hED2
    exact (rigid_weighted_short_iff_quadratic hp).mp
      ((rigid_weighted_short_iff_perturbation hp).mpr (h p hp hm hge hED2))

private def extra17Rules : List ResidueRule :=
  [.weighted 17 1 23 45, .weighted 17 2 39 97, .weighted 85 1 31 309,
   .unweighted 3 2 119 39, .unweighted 2 5 119 57, .unweighted 2 3 119 58,
   .unweighted 5 2 119 71, .unweighted 5 1 119 95, .unweighted 10 1 119 107,
   .unweighted 1 10 119 109, .unweighted 1 5 119 114]

private theorem extra17Rules_checked :
    extra17Rules.all (fun w => w.valid && decide (w.period ∣ 6126120)) = true := by decide

/-- The extra cases at modulus `17 * 360360`. Most use the original
dual-divisor rules; the other three have constant divisor pairs. -/
def mod17LiftMatches (c : ℕ) : Bool :=
  extra17Rules.any (ResidueRule.matches c) ||
    (c % 68 == 65 || (c % 136 == 129 || c % 340 == 329))

private theorem es_of_mod17LiftMatches {p : ℕ} (hp : p.Prime) (hp4 : p % 4 = 1)
    (h : mod17LiftMatches (p % 6126120) = true) : ES p := by
  simp only [mod17LiftMatches, Bool.or_eq_true] at h
  rcases h with he | he | he | he
  · exact es_of_checked_rule hp hp4 extra17Rules_checked he
  · have hm : p % 68 = 65 := by
      simpa only [Nat.mod_mod_of_dvd _ (by decide : 68 ∣ 6126120)] using beq_iff_eq.mp he
    apply es_of_constant_pair (r := 3) (u := 1) (v := 17) hp.pos
      (by decide) (by decide) (by decide) (by decide)
    apply Nat.dvd_of_mod_eq_zero
    change (p + 3) % 68 = 0
    rw [← Nat.mod_add_mod, hm]
  · have hm : p % 136 = 129 := by
      simpa only [Nat.mod_mod_of_dvd _ (by decide : 136 ∣ 6126120)] using beq_iff_eq.mp he
    apply es_of_constant_pair (r := 7) (u := 1) (v := 34) hp.pos
      (by decide) (by decide) (by decide) (by decide)
    apply Nat.dvd_of_mod_eq_zero
    change (p + 7) % 136 = 0
    rw [← Nat.mod_add_mod, hm]
  · have hm : p % 340 = 329 := by
      simpa only [Nat.mod_mod_of_dvd _ (by decide : 340 ∣ 6126120)] using beq_iff_eq.mp he
    apply es_of_constant_pair (r := 11) (u := 5) (v := 17) hp.pos
      (by decide) (by decide) (by decide) (by decide)
    apply Nat.dvd_of_mod_eq_zero
    change (p + 11) % 340 = 0
    rw [← Nat.mod_add_mod, hm]

/-- A factored residual sieve: retain the old base class and exclude the
new classes at modulus `17 * 360360`, without materializing a large list. -/
def RemainingAfterMod17Lift (p : ℕ) : Prop :=
  p % 360360 ∈ remaining360360Merged ∧ p % 17 ≠ 0 ∧
    mod17LiftMatches (p % 6126120) = false

theorem erdos_242_iff_rigid_remaining_mod17_lift :
    (∀ n : ℕ, 2 < n → ∃ x y z : ℕ, 1 ≤ x ∧ x < y ∧ y < z ∧
      (4 / n : ℚ) = 1 / x + 1 / y + 1 / z) ↔
      (∀ p : ℕ, RigidPrime p → RemainingAfterMod17Lift p →
        120120 ≤ p → ES p) := by
  rw [erdos_242_iff_rigid_remaining360360_merged_after_block]
  constructor
  · intro h p hp hm hge
    exact h p hp hm.1 hge
  · intro h p hp hm hge
    have hp4 : p % 4 = 1 := by
      rcases hp.2.2.1 with h | h | h | h | h | h <;> omega
    by_cases he : mod17LiftMatches (p % 6126120) = true
    · exact es_of_mod17LiftMatches hp.1 hp4 he
    · have h17 := prime_mod_ne_zero_of_lt hp.1 (q := 17) (by decide) (by omega)
      exact h p hp ⟨hm, h17, by simp [he]⟩ hge

private def extra19Rules : List ResidueRule :=
  [.unweighted 1 5 19 14, .unweighted 5 1 19 15, .unweighted 1 1 19 18,
   .weighted 19 1 11 65, .weighted 19 1 7 69,
   .unweighted 3 8 95 29, .unweighted 8 3 95 59,
   .unweighted 6 1 95 79, .unweighted 1 6 95 89,
   .unweighted 4 5 399 298, .unweighted 5 4 399 79,
   .weighted 19 9 131 553, .weighted 19 9 47 637,
   .weighted 209 3 215 2293, .weighted 19 63 1403 3385,
   .unweighted 2 31 247 108, .weighted 19 13 367 621, .weighted 19 13 35 953,
   .unweighted 31 2 247 231, .weighted 19 63 215 4573,
   .weighted 114 77 503 34609, .weighted 114 77 5375 29737]

private theorem extra19Rules_checked :
    extra19Rules.all (fun w => w.valid && decide (w.period ∣ 6846840)) = true := by decide

def mod19LiftMatches (c : ℕ) : Bool :=
  extra19Rules.any (ResidueRule.matches c) ||
    (c % 3192 == 3145 || (c % 836 == 801 || c % 1976 == 1921))

private theorem es_of_constant_lift_residue {p M c r u v : ℕ}
    (hp : 0 < p) (hr : 0 < r) (hu : 0 < u) (hv : 0 < v)
    (hm : 4 * u * v ∣ M) (hc : 4 * u * v ∣ c + r) (hs : r ∣ u + v)
    (h : (p % M) % (4 * u * v) = c) : ES p := by
  apply es_of_constant_pair hp hr hu hv hs
  have he := (Nat.mod_mod_of_dvd p hm).symm.trans h
  apply Nat.dvd_of_mod_eq_zero
  rw [← Nat.mod_add_mod, he]
  exact Nat.mod_eq_zero_of_dvd hc

private theorem es_of_mod19LiftMatches {p : ℕ} (hp : p.Prime) (hp4 : p % 4 = 1)
    (h : mod19LiftMatches (p % 6846840) = true) : ES p := by
  simp only [mod19LiftMatches, Bool.or_eq_true] at h
  rcases h with h | h | h | h
  · exact es_of_checked_rule hp hp4 extra19Rules_checked h
  · exact es_of_constant_lift_residue (r := 47) (u := 1) (v := 798)
      hp.pos (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (beq_iff_eq.mp h)
  · exact es_of_constant_lift_residue (r := 35) (u := 1) (v := 209)
      hp.pos (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (beq_iff_eq.mp h)
  · exact es_of_constant_lift_residue (r := 55) (u := 1) (v := 494)
      hp.pos (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (beq_iff_eq.mp h)

/-- Combine the two independent lifts over the common base modulus. -/
def RemainingAfterMod17And19 (p : ℕ) : Prop :=
  RemainingAfterMod17Lift p ∧ p % 19 ≠ 0 ∧ mod19LiftMatches (p % 6846840) = false

theorem erdos_242_iff_rigid_remaining_mod17_and19 :
    (∀ n : ℕ, 2 < n → ∃ x y z : ℕ, 1 ≤ x ∧ x < y ∧ y < z ∧
      (4 / n : ℚ) = 1 / x + 1 / y + 1 / z) ↔
      (∀ p : ℕ, RigidPrime p → RemainingAfterMod17And19 p →
        120120 ≤ p → ES p) := by
  rw [erdos_242_iff_rigid_remaining_mod17_lift]
  constructor
  · intro h p hp hm hge
    exact h p hp hm.1 hge
  · intro h p hp hm hge
    have hp4 : p % 4 = 1 := by
      rcases hp.2.2.1 with h | h | h | h | h | h <;> omega
    by_cases he : mod19LiftMatches (p % 6846840) = true
    · exact es_of_mod19LiftMatches hp.1 hp4 he
    · have h19 := prime_mod_ne_zero_of_lt hp.1 (q := 19) (by decide) (by omega)
      exact h p hp ⟨hm, h19, by simp [he]⟩ hge

private def extra23Rules : List ResidueRule :=
  [.unweighted 3 2 23 7, .unweighted 2 3 23 10, .unweighted 2 1 23 11,
   .unweighted 3 1 23 15, .unweighted 1 6 23 17, .unweighted 6 1 23 19,
   .unweighted 1 3 23 20, .unweighted 1 2 23 21, .unweighted 1 1 23 22,
   .unweighted 2 13 207 97, .unweighted 13 2 207 175,
   .weighted 299 2 87 2305, .weighted 299 2 55 2337,
   .weighted 138 55 2111 28249, .weighted 138 55 791 29569,
   .weighted 2415 22 2999 209521, .weighted 23 819 9071 66277,
   .weighted 23 819 6803 68545, .weighted 23 154 25079 3257, .weighted 23 154 87 14081,
   .unweighted 41 1 8855 8639, .unweighted 1 41 8855 8814,
   .weighted 2415 22 1559 210961]

private theorem extra23Rules_checked :
    extra23Rules.all (fun w => w.valid && decide (w.period ∣ 8288280)) = true := by decide

def mod23LiftMatches (c : ℕ) : Bool :=
  extra23Rules.any (ResidueRule.matches c) || (c % 17940 == 17761 || c % 107640 == 104641)

private theorem es_of_mod23LiftMatches {p : ℕ} (hp : p.Prime) (hp4 : p % 4 = 1)
    (h : mod23LiftMatches (p % 8288280) = true) : ES p := by
  simp only [mod23LiftMatches, Bool.or_eq_true] at h
  rcases h with h | h | h
  · exact es_of_checked_rule hp hp4 extra23Rules_checked h
  · exact es_of_constant_lift_residue (r := 179) (u := 13) (v := 345)
      hp.pos (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (beq_iff_eq.mp h)
  · exact es_of_constant_lift_residue (r := 2999) (u := 9) (v := 2990)
      hp.pos (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (beq_iff_eq.mp h)

/-- Keep the three lifts factored over their shared base modulus. -/
def RemainingAfterMod17And19And23 (p : ℕ) : Prop :=
  RemainingAfterMod17And19 p ∧ p % 23 ≠ 0 ∧ mod23LiftMatches (p % 8288280) = false

theorem erdos_242_iff_rigid_remaining_mod17_and19_and23 :
    (∀ n : ℕ, 2 < n → ∃ x y z : ℕ, 1 ≤ x ∧ x < y ∧ y < z ∧
      (4 / n : ℚ) = 1 / x + 1 / y + 1 / z) ↔
      (∀ p : ℕ, RigidPrime p → RemainingAfterMod17And19And23 p →
        120120 ≤ p → ES p) := by
  rw [erdos_242_iff_rigid_remaining_mod17_and19]
  constructor
  · intro h p hp hm hge
    exact h p hp hm.1 hge
  · intro h p hp hm hge
    have hp4 : p % 4 = 1 := by
      rcases hp.2.2.1 with h | h | h | h | h | h <;> omega
    by_cases he : mod23LiftMatches (p % 8288280) = true
    · exact es_of_mod23LiftMatches hp.1 hp4 he
    · have h23 := prime_mod_ne_zero_of_lt hp.1 (q := 23) (by decide) (by omega)
      exact h p hp ⟨hm, h23, by simp [he]⟩ hge

/-- If a prime `a` satisfies `a ^ n ≡ 1 (mod r)`, the residues of divisors of `(a ^ k * b)^2`
can be tested using only divisors of `b^2` and exponents below `n`, provided
the power in the square reaches every exponent in that range. -/
theorem square_divisor_orbit_iff {a r n k b w : ℕ} (ha : a.Prime) (hn : 0 < n)
    (hperiod : a ^ n ≡ 1 [MOD r]) (hk : n ≤ 2 * k + 1) :
    (∃ d : ℕ, 0 < d ∧ d ∣ (a ^ k * b) ^ 2 ∧ d ≡ w [MOD r]) ↔
    (∃ j c : ℕ, j < n ∧ 0 < c ∧ c ∣ b ^ 2 ∧ a ^ j * c ≡ w [MOD r]) := by
  have hshape : (a ^ k * b) ^ 2 = a ^ (2 * k) * b ^ 2 := by
    rw [mul_pow, ← pow_mul, Nat.mul_comm k 2]
  constructor
  · rintro ⟨d, hd, hdiv, hw⟩
    rw [hshape] at hdiv
    obtain ⟨s, c, hs, hc, rfl⟩ := exists_dvd_and_dvd_of_dvd_mul hdiv
    obtain ⟨i, _, rfl⟩ := (Nat.dvd_prime_pow ha).mp hs
    have hpow : a ^ i ≡ a ^ (i % n) [MOD r] := by
      calc
        a ^ i = a ^ (i % n) * (a ^ n) ^ (i / n) := by
          rw [← pow_mul, ← pow_add, Nat.mod_add_div]
        _ ≡ a ^ (i % n) [MOD r] := by
          simpa using (hperiod.pow (i / n)).mul_left (a ^ (i % n))
    have hcpos : 0 < c := Nat.pos_of_ne_zero fun h => by simp [h] at hd
    exact ⟨i % n, c, Nat.mod_lt _ hn, hcpos, hc, (hpow.mul_right c).symm.trans hw⟩
  · rintro ⟨j, c, hj, hc, hdiv, hw⟩
    refine ⟨a ^ j * c, Nat.mul_pos (pow_pos ha.pos _) hc, ?_, hw⟩
    rw [hshape]
    exact Nat.mul_dvd_mul (pow_dvd_pow a (by omega)) hdiv

private theorem mersenne_period {n : ℕ} : 2 ^ n ≡ 1 [MOD 2 ^ n - 1] := by
  apply Nat.modEq_sub
  have h : 0 < (2 : ℕ) ^ n := by positivity
  omega

/-- At a Mersenne offset the two square-divisor tests reduce exactly to an
orbit of the divisors of `b^2`. The offset need not be prime. -/
theorem mersenne_offset_branches_iff {n k b : ℕ} (hn : 0 < n) (hk : n ≤ 2 * k + 1) :
    let r := 2 ^ n - 1
    let x := 2 ^ k * b
    (∃ d : ℕ, 0 < d ∧ d ∣ x ^ 2 ∧ (r ∣ x + d ∨ r ∣ 4 * d + 1)) ↔
    (∃ j c : ℕ, j < n ∧ 0 < c ∧ c ∣ b ^ 2 ∧
      (r ∣ x + 2 ^ j * c ∨ r ∣ 4 * (2 ^ j * c) + 1)) := by
  dsimp only
  constructor
  · rintro ⟨d, hd, hdiv, hbr⟩
    obtain ⟨j, c, hj, hc, hcb, he⟩ :=
      (square_divisor_orbit_iff Nat.prime_two hn mersenne_period hk).mp
        ⟨d, hd, hdiv, Nat.ModEq.refl d⟩
    refine ⟨j, c, hj, hc, hcb, ?_⟩
    rcases hbr with hu | hw
    · exact Or.inl (Nat.modEq_zero_iff_dvd.mp ((he.add_left _).trans hu.modEq_zero_nat))
    · exact Or.inr (Nat.modEq_zero_iff_dvd.mp
        (((he.mul_left 4).add_right 1).trans hw.modEq_zero_nat))
  · rintro ⟨j, c, hj, hc, hcb, hbr⟩
    refine ⟨2 ^ j * c, by positivity, ?_, hbr⟩
    rw [mul_pow, ← pow_mul, Nat.mul_comm k 2]
    exact Nat.mul_dvd_mul (pow_dvd_pow 2 (by omega)) hcb

/-- An adaptive construction: take `n` from a power of two dividing `p - 1`.
Each such `n ≥ 3` builds the offset and a cofactor to which the orbit test applies. -/
theorem ES_of_mersenne_offset {p n m : ℕ} (hp : p.Prime) (hn : 3 ≤ n)
    (hpform : p = 2 ^ n * m + 1) (hm : 0 < m)
    (h : ∃ j c : ℕ, j < n ∧ 0 < c ∧ c ∣ (m + 1) ^ 2 ∧
      ((2 ^ n - 1) ∣ 2 ^ (n - 2) * (m + 1) + 2 ^ j * c ∨
       (2 ^ n - 1) ∣ 4 * (2 ^ j * c) + 1)) : ES p := by
  have hpow : 2 ^ n = 4 * 2 ^ (n - 2) := by
    calc
      2 ^ n = 2 ^ (n - 2 + 2) := by congr 1 <;> omega
      _ = 4 * 2 ^ (n - 2) := by rw [pow_add]; ring
  have hmod : p % 4 = 1 := by
    rw [hpform, hpow, mul_assoc]
    omega
  have hr : 0 < 2 ^ n - 1 := by
    have := Nat.pow_le_pow_right (by decide : 0 < 2) (show 2 ≤ n by omega)
    omega
  have hrp : 2 ^ n - 1 < p := by
    have hle : 2 ^ n ≤ 2 ^ n * m := by
      simpa using Nat.mul_le_mul_left (2 ^ n) (show 1 ≤ m by omega)
    omega
  have hx : 4 * (2 ^ (n - 2) * (m + 1)) = p + (2 ^ n - 1) := by
    calc
      4 * (2 ^ (n - 2) * (m + 1)) = (4 * 2 ^ (n - 2)) * (m + 1) := by rw [mul_assoc]
      _ = p + (2 ^ n - 1) := by rw [← hpow, mul_add, mul_one, hpform]; omega
  obtain ⟨d, hd, hdiv, hbr⟩ :=
    (mersenne_offset_branches_iff (n := n) (k := n - 2) (b := m + 1)
      (by omega) (by omega)).mpr h
  exact (ES_iff_short_offset_branches hp hmod).mpr ⟨_, _, d, hr, hrp, hx, hd, hdiv, hbr⟩

theorem ES_5174401_via_mersenne_offset : ES 5174401 := by
  apply ES_of_mersenne_offset (n := 7) (m := 40425)
    (by norm_num) (by decide) (by decide) (by decide)
  exact ⟨5, 8381, by decide, by decide, by decide, Or.inr (by decide)⟩

/-- The offset picked by the exact two-adic valuation of `131041 - 1` misses
both branches: its associated `x` is a pure power of two. -/
theorem mersenne_offset31_misses_131041 :
    ¬ (∃ d : ℕ, 0 < d ∧ d ∣ 32768 ^ 2 ∧ (31 ∣ 32768 + d ∨ 31 ∣ 4 * d + 1)) := by
  intro h
  obtain ⟨j, c, hj, _, hc, hbr⟩ :=
    (mersenne_offset_branches_iff (n := 5) (k := 15) (b := 1) (by decide) (by decide)).mp h
  have hcone : c = 1 := Nat.dvd_one.mp (by simpa using hc)
  subst c
  interval_cases j <;> norm_num at hbr

/-- If `g^n = 1` for odd `n`, disjointness of `S` and `gS` leaves a gap on
each orbit. The `n` translates of the gaps cover the group. -/
theorem card_bound_of_disjoint_odd_translate {G : Type*} [Group G] [Fintype G]
    [DecidableEq G] (S : Finset G) (g : G) {n : ℕ} (hn : n % 2 = 1)
    (hg : g ^ n = 1) (hd : Disjoint S (S.map (Equiv.mulLeft g).toEmbedding)) :
    n * (2 * S.card) + Fintype.card G ≤ n * Fintype.card G := by
  let B := S.map (Equiv.mulLeft g).toEmbedding
  let T : Finset G := Finset.univ \ (S ∪ B)
  let F (k : ℕ) : Finset G := T.map (Equiv.mulLeft (g ^ k)).symm.toEmbedding
  have hcover : (Finset.univ : Finset G) ⊆ (Finset.range n).biUnion F := by
    intro a _
    by_contra ha
    have hfill (k : ℕ) (hk : k < n) : g ^ k * a ∈ S ∪ B := by
      by_contra h
      have ht : g ^ k * a ∈ T := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, h⟩
      apply ha
      refine Finset.mem_biUnion.mpr ⟨k, Finset.mem_range.mpr hk, ?_⟩
      exact Finset.mem_map_equiv.mpr ht
    have hstep (k : ℕ) (hk : k < n) :
        g ^ (k + 1) * a ∈ S ↔ g ^ k * a ∉ S := by
      have hb : g ^ (k + 1) * a ∈ B ↔ g ^ k * a ∈ S := by
        rw [pow_succ', mul_assoc]
        dsimp only [B]
        rw [Finset.mem_map_equiv]
        simp
      have hsu : g ^ (k + 1) * a ∈ S ∪ B := by
        by_cases hlt : k + 1 < n
        · exact hfill _ hlt
        · rw [show k + 1 = n by omega, hg, one_mul]
          simpa using hfill 0 (by omega)
      constructor
      · intro hs hkS
        exact (Finset.disjoint_left.mp hd) hs (hb.mpr hkS)
      · intro hkS
        exact (Finset.mem_union.mp hsu).resolve_right (fun h => hkS (hb.mp h))
    have halt (k : ℕ) (hk : k ≤ n) :
        g ^ k * a ∈ S ↔ (if k % 2 = 0 then a ∈ S else a ∉ S) := by
      induction k with
      | zero => simp
      | succ k ih =>
        rw [hstep k (by omega), ih (by omega)]
        by_cases h : k % 2 = 0
        · have h' : (k + 1) % 2 ≠ 0 := by omega
          simp [h, h']
        · have h' : (k + 1) % 2 = 0 := by omega
          simp [h, h']
    have h := halt n (le_refl n)
    rw [hg, one_mul, hn] at h
    simp only [one_ne_zero, if_false] at h
    exact (fun hS : a ∈ S => h.mp hS hS) (h.mpr (fun hS => h.mp hS hS))
  have hhole : Fintype.card G ≤ n * T.card := by
    calc
      Fintype.card G = (Finset.univ : Finset G).card := Finset.card_univ.symm
      _ ≤ ((Finset.range n).biUnion F).card := Finset.card_le_card hcover
      _ ≤ n * T.card := by
        simpa using Finset.card_biUnion_le_card_mul (Finset.range n) F T.card
          (fun k _ => by dsimp only [F]; rw [Finset.card_map])
  have hsum : T.card + 2 * S.card = Fintype.card G := by
    have h := Finset.card_sdiff_add_card_eq_card (s := S ∪ B) (Finset.subset_univ _)
    simpa only [T, B, Finset.card_union_of_disjoint hd, Finset.card_map,
      two_mul, Finset.card_univ] using h
  calc
    n * (2 * S.card) + Fintype.card G ≤ n * (2 * S.card) + n * T.card :=
      Nat.add_le_add_left hhole _
    _ = n * Fintype.card G := by rw [← hsum, Nat.mul_add, Nat.add_comm]

/-- At half occupancy, a disjoint translate would force alternating
membership along every orbit. Two occupied points at odd distance rule it out. -/
theorem not_disjoint_translate_of_half_and_odd_gap {G : Type*} [Group G] [Fintype G]
    [DecidableEq G] (S : Finset G) (g : G) {n : ℕ} (hn : n % 2 = 1)
    (hS : Fintype.card G ≤ 2 * S.card) {a : G} (ha : a ∈ S)
    (hb : g ^ n * a ∈ S) :
    ¬ Disjoint S (S.map (Equiv.mulLeft g).toEmbedding) := by
  intro hd
  let B := S.map (Equiv.mulLeft g).toEmbedding
  have hcover : S ∪ B = Finset.univ := by
    apply Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
    rw [Finset.card_univ, Finset.card_union_of_disjoint hd, Finset.card_map, ← two_mul]
    exact hS
  have hstep (k : ℕ) : g ^ (k + 1) * a ∈ S ↔ g ^ k * a ∉ S := by
    have hm : g ^ (k + 1) * a ∈ B ↔ g ^ k * a ∈ S := by
      rw [pow_succ', mul_assoc]
      dsimp only [B]
      rw [Finset.mem_map_equiv]
      simp
    constructor
    · intro h₁ h₂
      exact (Finset.disjoint_left.mp hd) h₁ (hm.mpr h₂)
    · intro h₁
      have hh : g ^ (k + 1) * a ∈ S ∪ B := by rw [hcover]; exact Finset.mem_univ _
      exact (Finset.mem_union.mp hh).resolve_right (fun h₂ => h₁ (hm.mp h₂))
  have hparity (k : ℕ) : g ^ k * a ∈ S ↔ k % 2 = 0 := by
    induction k with
    | zero => simp [ha]
    | succ k ih =>
      rw [hstep, ih]
      omega
  exact (by omega : ¬ n % 2 = 0) ((hparity n).mp hb)

private theorem ES_of_lifted_weighted_translate {p r x : ℕ} (hp : 0 < p) (hr : 0 < r)
    (hx : 4 * x = p + r) (g : (ZMod r)ˣ) (hg : (g : ZMod r) = -(p : ZMod r))
    (S : Finset (ZMod r)ˣ)
    (hlift : ∀ a ∈ S, ∃ d : ℕ, 0 < d ∧ d ∣ x ∧ (d : ZMod r) = (a : ZMod r))
    (hnd : ¬ Disjoint S (S.map (Equiv.mulLeft g).toEmbedding)) : ES p := by
  classical
  obtain ⟨b, hb, hb'⟩ := Finset.not_disjoint_iff.mp hnd
  obtain ⟨a, ha, hab⟩ := Finset.mem_map.mp hb'
  obtain ⟨e, he, hex, hez⟩ := hlift a ha
  obtain ⟨f, hf, hfx, hfz⟩ := hlift b hb
  have hab' : g * a = b := hab
  have heq : ((g * a : (ZMod r)ˣ) : ZMod r) = (b : ZMod r) :=
    congrArg (fun u : (ZMod r)ˣ => (u : ZMod r)) hab'
  have hdiv : r ∣ p * e + f := by
    apply (ZMod.natCast_zmod_eq_zero_iff_dvd _ _).mp
    rw [Nat.cast_add, Nat.cast_mul, hez, hfz, ← heq, Units.val_mul, hg, neg_mul,
      add_neg_cancel]
  exact es_divisor_pair p r x (p * e) f hp hr hx (Nat.mul_pos hp he) hf
    (Nat.mul_dvd_mul (dvd_refl p) hex) (Dvd.dvd.mul_left hfx p) hdiv

/-- Half the unit residues suffice when two attained residues have an
odd separation along multiplication by `-p`. -/
theorem ES_of_half_divisor_count_of_odd_gap {p r x n : ℕ} [NeZero r] (hp : 0 < p)
    (hr : 0 < r) (hx : 4 * x = p + r) (hn : n % 2 = 1)
    (g : (ZMod r)ˣ) (hg : (g : ZMod r) = -(p : ZMod r))
    (S : Finset (ZMod r)ˣ) (hcount : Fintype.card (ZMod r)ˣ ≤ 2 * S.card)
    {a : (ZMod r)ˣ} (ha : a ∈ S) (hb : g ^ n * a ∈ S)
    (hlift : ∀ a ∈ S, ∃ d : ℕ, 0 < d ∧ d ∣ x ∧ (d : ZMod r) = (a : ZMod r)) :
    ES p :=
  ES_of_lifted_weighted_translate hp hr hx g hg S hlift
    (not_disjoint_translate_of_half_and_odd_gap S g hn hcount ha hb)

/-- A weighted witness is forced once divisor residues exceed the odd-period
packing bound. The modulus need not be prime. -/
theorem ES_of_odd_order_divisor_count {p r x n : ℕ} [NeZero r] (hp : 0 < p) (hr : 0 < r)
    (hx : 4 * x = p + r) (hn : n % 2 = 1)
    (g : (ZMod r)ˣ) (hg : (g : ZMod r) = -(p : ZMod r)) (hpow : g ^ n = 1)
    (S : Finset (ZMod r)ˣ)
    (hcount : n * Fintype.card (ZMod r)ˣ <
      n * (2 * S.card) + Fintype.card (ZMod r)ˣ)
    (hlift : ∀ a ∈ S, ∃ d : ℕ, 0 < d ∧ d ∣ x ∧ (d : ZMod r) = (a : ZMod r)) :
    ES p := by
  exact ES_of_lifted_weighted_translate hp hr hx g hg S hlift
    (fun h => (not_le_of_gt hcount) (card_bound_of_disjoint_odd_translate S g hn hpow h))

/-- Five divisor residues at offset eleven already suffice. The residues
of 1 and 13 are separated by three powers of `-p`. -/
theorem ES_146161_via_half_and_odd_gap : ES 146161 := by
  letI : Fact (Nat.Prime 11) := ⟨by decide⟩
  let g := ZMod.unitOfCoprime (n := 11) 7 (by decide)
  let u₁ := ZMod.unitOfCoprime (n := 11) 1 (by decide)
  let u₂ := ZMod.unitOfCoprime (n := 11) 13 (by decide)
  let u₃ := ZMod.unitOfCoprime (n := 11) 3 (by decide)
  let u₄ := ZMod.unitOfCoprime (n := 11) 12181 (by decide)
  let u₅ := ZMod.unitOfCoprime (n := 11) 39 (by decide)
  let S : Finset (ZMod 11)ˣ := {u₁, u₂, u₃, u₄, u₅}
  apply ES_of_half_divisor_count_of_odd_gap (r := 11) (x := 36543) (n := 3) (a := u₁)
    (by decide) (by decide) (by decide) (by decide) g (by decide) S
  · rw [ZMod.card_units]
    decide
  · decide
  · decide
  · intro a ha
    simp only [S, Finset.mem_insert, Finset.mem_singleton] at ha
    rcases ha with rfl | rfl | rfl | rfl | rfl
    · exact ⟨1, by decide, by decide, rfl⟩
    · exact ⟨13, by decide, by decide, rfl⟩
    · exact ⟨3, by decide, by decide, rfl⟩
    · exact ⟨12181, by decide, by decide, rfl⟩
    · exact ⟨39, by decide, by decide, rfl⟩

/-- Eight divisor residues suffice at offset `19`, below the strict-majority
threshold of ten, since `-429241` has period three. -/
theorem ES_429241_via_odd_order : ES 429241 := by
  letI : Fact (Nat.Prime 19) := ⟨by decide⟩
  let g := ZMod.unitOfCoprime (n := 19) 7 (by decide)
  let u₁ := ZMod.unitOfCoprime (n := 19) 1 (by decide)
  let u₂ := ZMod.unitOfCoprime (n := 19) 107315 (by decide)
  let u₃ := ZMod.unitOfCoprime (n := 19) 5 (by decide)
  let u₄ := ZMod.unitOfCoprime (n := 19) 65 (by decide)
  let u₅ := ZMod.unitOfCoprime (n := 19) 845 (by decide)
  let u₆ := ZMod.unitOfCoprime (n := 19) 21463 (by decide)
  let u₇ := ZMod.unitOfCoprime (n := 19) 13 (by decide)
  let u₈ := ZMod.unitOfCoprime (n := 19) 169 (by decide)
  let S : Finset (ZMod 19)ˣ := {u₁, u₂, u₃, u₄, u₅, u₆, u₇, u₈}
  apply ES_of_odd_order_divisor_count (r := 19) (x := 107315) (n := 3)
    (by decide) (by decide) (by decide) (by decide) g (by decide) (by decide) S
  · rw [ZMod.card_units]
    decide
  · intro a ha
    simp only [S, Finset.mem_insert, Finset.mem_singleton] at ha
    rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨1, by decide, by decide, rfl⟩
    · exact ⟨107315, by decide, by decide, rfl⟩
    · exact ⟨5, by decide, by decide, rfl⟩
    · exact ⟨65, by decide, by decide, rfl⟩
    · exact ⟨845, by decide, by decide, rfl⟩
    · exact ⟨21463, by decide, by decide, rfl⟩
    · exact ⟨13, by decide, by decide, rfl⟩
    · exact ⟨169, by decide, by decide, rfl⟩

/-- A strict majority of a finite group is a multiplicative basis of order two. -/
private theorem majority_products {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    (S : Finset G) (hS : Fintype.card G < 2 * S.card) (z : G) :
    ∃ a ∈ S, ∃ b ∈ S, a * b = z := by
  let f : Equiv.Perm G := (Equiv.inv G).trans (Equiv.mulLeft z)
  by_contra h
  have hd : Disjoint S (S.map f.toEmbedding) := by
    apply Finset.disjoint_left.mpr
    intro b hb hb'
    obtain ⟨a, ha, he⟩ := Finset.mem_map.mp hb'
    exact h ⟨b, hb, a, ha, by
      change f a = b at he
      rw [← he]
      change (z * a⁻¹) * a = z
      simp [mul_assoc]⟩
  have hle := Finset.card_le_univ (S ∪ S.map f.toEmbedding)
  rw [Finset.card_union_of_disjoint hd, Finset.card_map] at hle
  omega

/-- Lift a majority of divisor residues of `x` to every unit residue using
products of two divisors. These products divide `x^2`. -/
theorem square_divisor_of_majority_residues {r x : ℕ} [Fact r.Prime]
    (S : Finset (ZMod r)ˣ) (hS : r - 1 < 2 * S.card)
    (hlift : ∀ a ∈ S, ∃ d : ℕ, 0 < d ∧ d ∣ x ∧ (d : ZMod r) = (a : ZMod r))
    (z : (ZMod r)ˣ) :
    ∃ d : ℕ, 0 < d ∧ d ∣ x ^ 2 ∧ (d : ZMod r) = (z : ZMod r) := by
  have hcard : Fintype.card (ZMod r)ˣ < 2 * S.card := by
    simpa only [ZMod.card_units] using hS
  obtain ⟨a, ha, b, hb, hz⟩ := majority_products S hcard z
  obtain ⟨u, hu, hud, heu⟩ := hlift a ha
  obtain ⟨v, hv, hvd, hev⟩ := hlift b hb
  refine ⟨u * v, Nat.mul_pos hu hv, by simpa [pow_two] using Nat.mul_dvd_mul hud hvd, ?_⟩
  rw [Nat.cast_mul, heu, hev]
  exact congrArg (fun g : (ZMod r)ˣ => (g : ZMod r)) hz

/-- A strict majority of unit residues among the divisors of `x` supplies
one witness for each branch at the same prime offset. The divisors may differ. -/
theorem both_offset_branches_of_majority {r x : ℕ} [Fact r.Prime]
    (hx : (x : ZMod r) ≠ 0) (h4 : (4 : ZMod r) ≠ 0)
    (S : Finset (ZMod r)ˣ) (hS : r - 1 < 2 * S.card)
    (hlift : ∀ a ∈ S, ∃ d : ℕ, 0 < d ∧ d ∣ x ∧ (d : ZMod r) = (a : ZMod r)) :
    ∃ d e : ℕ, 0 < d ∧ d ∣ x ^ 2 ∧ r ∣ x + d ∧
      0 < e ∧ e ∣ x ^ 2 ∧ r ∣ 4 * e + 1 := by
  let z₁ := Units.mk0 (-(x : ZMod r)) (neg_ne_zero.mpr hx)
  let z₂ := Units.mk0 (-(4 : ZMod r)⁻¹) (neg_ne_zero.mpr (inv_ne_zero h4))
  obtain ⟨d, hd, hdx, hdz⟩ := square_divisor_of_majority_residues S hS hlift z₁
  obtain ⟨e, he, hex, hez⟩ := square_divisor_of_majority_residues S hS hlift z₂
  have hdz' : (d : ZMod r) = -(x : ZMod r) := hdz
  have hez' : (e : ZMod r) = -(4 : ZMod r)⁻¹ := hez
  refine ⟨d, e, hd, hdx, ?_, he, hex, ?_⟩
  · apply (ZMod.natCast_zmod_eq_zero_iff_dvd _ _).mp
    rw [Nat.cast_add, hdz', add_neg_cancel]
  · apply (ZMod.natCast_zmod_eq_zero_iff_dvd _ _).mp
    push_cast
    rw [hez', mul_neg, mul_inv_cancel₀ h4]
    simp

/-- The candidate `5569` has both branches at offset `7`, with potentially
different divisors. This does not contradict `no_simultaneous_witness_5569`. -/
theorem offset7_both_branches_5569 :
    ∃ d e : ℕ, 0 < d ∧ d ∣ 1394 ^ 2 ∧ 7 ∣ 1394 + d ∧
      0 < e ∧ e ∣ 1394 ^ 2 ∧ 7 ∣ 4 * e + 1 := by
  letI : Fact (Nat.Prime 7) := ⟨by decide⟩
  let u₁ := ZMod.unitOfCoprime (n := 7) 1 (by decide)
  let u₂ := ZMod.unitOfCoprime (n := 7) 2 (by decide)
  let u₃ := ZMod.unitOfCoprime (n := 7) 17 (by decide)
  let u₄ := ZMod.unitOfCoprime (n := 7) 34 (by decide)
  let S : Finset (ZMod 7)ˣ := {u₁, u₂, u₃, u₄}
  apply both_offset_branches_of_majority (r := 7) (x := 1394) (by decide) (by decide) S
  · decide
  · intro a ha
    simp only [S, Finset.mem_insert, Finset.mem_singleton] at ha
    rcases ha with rfl | rfl | rfl | rfl
    · exact ⟨1, by decide, by decide, rfl⟩
    · exact ⟨2, by decide, by decide, rfl⟩
    · exact ⟨17, by decide, by decide, rfl⟩
    · exact ⟨34, by decide, by decide, rfl⟩

/-- A divisor `3 mod 4` of `p+1` yields a shift witness. -/
theorem ES_of_p1_divisor {p q : ℕ} (hp : 0 < p)
    (hq : q ∣ p + 1) (hmod : q % 4 = 3) : ES p := by
  let a := (q + 1) / 4
  have ha : 0 < a := by dsimp [a]; omega
  have he : 4 * a = q + 1 := by dsimp [a]; omega
  apply ES_of_shift_divisor p a q hp ha
  · rw [he]
    simpa only [Nat.add_comm q 1, ← Nat.add_assoc] using hq.add (dvd_refl q)
  · rw [he, Nat.mod_eq_of_lt (show q < q + 1 by omega)]
    omega

/-- The `u=2` unweighted slice covers a divisor `7 mod 8` of `p+2`. -/
theorem ES_of_p2_divisor {p q : ℕ} (hp : p.Prime) (hp4 : p % 4 = 1)
    (hq : q ∣ p + 2) (hmod : q % 8 = 7) : ES p := by
  apply (ES_iff_dual_divisor hp hp4).mpr
  exact Or.inl ⟨1, 2, q, by decide, by decide, by simpa using hq, hmod⟩

/-- A divisor `5 mod 8` of `p+2` is also sufficient: its complementary
factor is `7 mod 8` when `p = 1 mod 8`. -/
theorem ES_of_p2_divisor_five {p q : ℕ} (hp : p.Prime) (hp8 : p % 8 = 1)
    (hq : q ∣ p + 2) (hmod : q % 8 = 5) : ES p := by
  obtain ⟨s, hs⟩ := hq
  have hm := congrArg (fun n : ℕ => n % 8) hs
  have hh : (p + 2) % 8 = 3 := by omega
  change (p + 2) % 8 = (q * s) % 8 at hm
  rw [hh, Nat.mul_mod q s 8, hmod] at hm
  exact ES_of_p2_divisor hp (by omega) ⟨q, by rw [hs, Nat.mul_comm]⟩ (by omega)

/-- Any hypothetical counterexample in the hard classes must satisfy all
three residue restrictions on the divisors of its nearby integers. -/
theorem nearby_divisor_constraints_of_no_ES {p : ℕ} (hp : p.Prime)
    (hp8 : p % 8 = 1) (hno : ¬ ES p) :
    (∀ q : ℕ, q ∣ p + 1 → q % 4 ≠ 3) ∧
    (∀ q : ℕ, q ∣ p + 2 → q % 8 = 1 ∨ q % 8 = 3) ∧
    (∀ q : ℕ, q ∣ p + 4 → q % 4 ≠ 3) := by
  refine ⟨fun q hq hm => hno (ES_of_p1_divisor hp.pos hq hm), ?_,
    fun q hq hm => hno (ES_of_p4_divisor p q hp.pos hq hm)⟩
  intro q hq
  have h5 : q % 8 ≠ 5 := fun h => hno (ES_of_p2_divisor_five hp hp8 hq h)
  have h7 : q % 8 ≠ 7 := fun h => hno (ES_of_p2_divisor hp (by omega) hq h)
  have hodd : q % 2 = 1 := by
    by_contra h
    have hq2 : 2 ∣ q := Nat.dvd_of_mod_eq_zero (by omega)
    have hh := Nat.dvd_iff_mod_eq_zero.mp (hq2.trans hq)
    omega
  omega

private theorem nearby131041_p1 :
    ∀ q : ℕ, q ∣ 131041 + 1 → q % 4 ≠ 3 := by
  intro d hd
  change d ∣ 2 ^ 1 * 65521 ^ 1 at hd
  obtain ⟨a, b, ha, hb, rfl⟩ := exists_dvd_and_dvd_of_dvd_mul hd
  obtain ⟨i, hi, rfl⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp ha
  obtain ⟨j, hj, rfl⟩ := (Nat.dvd_prime_pow (show Nat.Prime 65521 by norm_num)).mp hb
  interval_cases i <;> interval_cases j <;> decide

private theorem nearby131041_p2 :
    ∀ q : ℕ, q ∣ 131041 + 2 → q % 8 = 1 ∨ q % 8 = 3 := by
  intro d hd
  change d ∣ 3 ^ 1 * (11 ^ 2 * 19 ^ 2) at hd
  obtain ⟨a, b, ha, hb, rfl⟩ := exists_dvd_and_dvd_of_dvd_mul hd
  obtain ⟨c, e, hc, he, rfl⟩ := exists_dvd_and_dvd_of_dvd_mul hb
  obtain ⟨i, hi, rfl⟩ := (Nat.dvd_prime_pow (show Nat.Prime 3 by decide)).mp ha
  obtain ⟨j, hj, rfl⟩ := (Nat.dvd_prime_pow (show Nat.Prime 11 by decide)).mp hc
  obtain ⟨k, hk, rfl⟩ := (Nat.dvd_prime_pow (show Nat.Prime 19 by decide)).mp he
  interval_cases i <;> interval_cases j <;> interval_cases k <;> decide

private theorem nearby131041_p4 :
    ∀ q : ℕ, q ∣ 131041 + 4 → q % 4 ≠ 3 := by
  intro d hd
  change d ∣ 5 ^ 1 * 26209 ^ 1 at hd
  obtain ⟨a, b, ha, hb, rfl⟩ := exists_dvd_and_dvd_of_dvd_mul hd
  obtain ⟨i, hi, rfl⟩ := (Nat.dvd_prime_pow (show Nat.Prime 5 by decide)).mp ha
  obtain ⟨j, hj, rfl⟩ := (Nat.dvd_prime_pow (show Nat.Prime 26209 by norm_num)).mp hb
  interval_cases i <;> interval_cases j <;> decide

private def offsetWitness (p r : ℕ) : Prop :=
  ∃ x d : ℕ, 4 * x = p + r ∧ d ∣ x ^ 2 ∧ (r ∣ x + d ∨ r ∣ 4 * d + 1)

private theorem no_offset131041_3 : ¬ offsetWitness 131041 3 := by
  rintro ⟨x, d, hx, hd, hs⟩
  have he : x = 32761 := by omega
  subst x
  change d ∣ 181 ^ 4 at hd
  obtain ⟨i, hi, rfl⟩ := (Nat.dvd_prime_pow (show Nat.Prime 181 by norm_num)).mp hd
  interval_cases i <;> norm_num at hs

private theorem no_offset131041_7 : ¬ offsetWitness 131041 7 := by
  rintro ⟨x, d, hx, hd, hs⟩
  have he : x = 32762 := by omega
  subst x
  change d ∣ 2 ^ 2 * 16381 ^ 2 at hd
  obtain ⟨a, b, ha, hb, rfl⟩ := exists_dvd_and_dvd_of_dvd_mul hd
  obtain ⟨i, hi, rfl⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp ha
  obtain ⟨j, hj, rfl⟩ := (Nat.dvd_prime_pow (show Nat.Prime 16381 by norm_num)).mp hb
  interval_cases i <;> interval_cases j <;> norm_num at hs

private theorem no_offset131041_11 : ¬ offsetWitness 131041 11 := by
  rintro ⟨x, d, hx, hd, hs⟩
  have he : x = 32763 := by omega
  subst x
  change d ∣ 3 ^ 2 * (67 ^ 2 * 163 ^ 2) at hd
  obtain ⟨a, b, ha, hb, rfl⟩ := exists_dvd_and_dvd_of_dvd_mul hd
  obtain ⟨c, e, hc, he, rfl⟩ := exists_dvd_and_dvd_of_dvd_mul hb
  obtain ⟨i, hi, rfl⟩ := (Nat.dvd_prime_pow (show Nat.Prime 3 by decide)).mp ha
  obtain ⟨j, hj, rfl⟩ := (Nat.dvd_prime_pow (show Nat.Prime 67 by norm_num)).mp hc
  obtain ⟨k, hk, rfl⟩ := (Nat.dvd_prime_pow (show Nat.Prime 163 by norm_num)).mp he
  interval_cases i <;> interval_cases j <;> interval_cases k <;> norm_num at hs

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
/-- The nearby tests and the first three short offsets can all fail beyond
the certified block, even though a later offset proves ES. -/
theorem nearby_tests_and_small_offsets_miss_131041 :
    (131041 : ℕ).Prime ∧ 131041 % 120120 ∈ remaining120120 ∧
      (∀ q : ℕ, q ∣ 131041 + 1 → q % 4 ≠ 3) ∧
      (∀ q : ℕ, q ∣ 131041 + 2 → q % 8 = 1 ∨ q % 8 = 3) ∧
      (∀ q : ℕ, q ∣ 131041 + 4 → q % 4 ≠ 3) ∧
      (¬ offsetWitness 131041 3) ∧ (¬ offsetWitness 131041 7) ∧
      (¬ offsetWitness 131041 11) ∧ offsetWitness 131041 23 ∧ ES 131041 := by
  have hp : Nat.Prime 131041 := by norm_num
  refine ⟨hp, by decide, nearby131041_p1, nearby131041_p2, nearby131041_p4,
    no_offset131041_3, no_offset131041_7, no_offset131041_11,
    ⟨32766, 1849, by decide, by decide, Or.inl (by decide)⟩, ?_⟩
  exact (ES_iff_short_offset_branches hp (by decide)).mpr
    ⟨23, 32766, 1849, by decide, by decide, by decide, by decide, by decide, Or.inl (by decide)⟩

/-- The weighted `u = 1` slice is equivalent to a proper divisor test.
Writing `4*a+1 = r*t` gives `4*a*(t*v-1) = p*t+1`. -/
theorem weighted_u_one_iff_proper_divisor {p : ℕ} (hp4 : p % 4 = 1) :
    (∃ a r v : ℕ, 0 < a ∧ 0 < r ∧ 0 < v ∧ 4 * a * v = p + r ∧ r ∣ 4 * a + 1) ↔
    (∃ t b : ℕ, t % 4 = 3 ∧ 1 < b ∧ b < (p * t + 1) / 4 ∧
      b ∣ (p * t + 1) / 4 ∧ b % t = t - 1) := by
  constructor
  · rintro ⟨a, r, v, ha, hr, hv, he, hdiv⟩
    have h4dvd : 4 ∣ p + r := ⟨a * v, by rw [← he]; ring⟩
    have hr4 : r % 4 = 3 := by
      have h0 : (p + r) % 4 = 0 := Nat.mod_eq_zero_of_dvd h4dvd
      omega
    have ha1 : 1 < a := by
      rcases Nat.lt_or_ge 1 a with h | h
      · exact h
      · have hae : a = 1 := by omega
        subst a
        have h5 : r ∣ 5 := by simpa using hdiv
        have hrle : r ≤ 5 := Nat.le_of_dvd (by decide) h5
        have hr3 : r = 3 := by omega
        subst r
        exfalso
        exact absurd h5 (by decide)
    obtain ⟨t, hrt⟩ := hdiv
    have htm := congrArg (fun n : ℕ => n % 4) hrt
    change (4 * a + 1) % 4 = (r * t) % 4 at htm
    rw [Nat.mul_mod r t 4, hr4] at htm
    have ht4 : t % 4 = 3 := by omega
    have htv0 := Nat.mul_le_mul_left t (show 1 ≤ v by omega)
    rw [mul_one] at htv0
    let b := t * v - 1
    have hb : 1 < b := by dsimp [b]; omega
    have htv : b + 1 = t * v := by dsimp [b]; omega
    have hs : 4 * a * (b + 1) = p * t + (4 * a + 1) := by
      calc
        4 * a * (b + 1) = (4 * a * v) * t := by rw [htv]; ring
        _ = (p + r) * t := by rw [he]
        _ = p * t + r * t := by rw [Nat.add_mul]
        _ = p * t + (4 * a + 1) := by rw [← hrt]
    have hprod : 4 * a * b = p * t + 1 := by
      have h := hs
      rw [Nat.mul_add, Nat.mul_one] at h
      omega
    have hN : (p * t + 1) / 4 = a * b := by
      have hh : 4 * (a * b) = p * t + 1 := by rw [← hprod]; ring
      rw [← hh]
      exact Nat.mul_div_right (a * b) (by decide : 0 < 4)
    have hbN : b < (p * t + 1) / 4 := by
      rw [hN]
      calc b = 1 * b := (Nat.one_mul b).symm
        _ < a * b := Nat.mul_lt_mul_of_pos_right ha1 (lt_trans Nat.zero_lt_one hb)
    obtain ⟨w, hw⟩ : ∃ w : ℕ, v = w + 1 := ⟨v - 1, by omega⟩
    have hb' : b = (t - 1) + t * w := by
      rw [hw, Nat.mul_add, Nat.mul_one] at htv
      omega
    have hmod : b % t = t - 1 := by
      rw [hb', Nat.add_mul_mod_self_left]
      exact Nat.mod_eq_of_lt (by omega)
    exact ⟨t, b, ht4, hb, hbN, ⟨a, by rw [hN, Nat.mul_comm]⟩, hmod⟩
  · rintro ⟨t, b, ht4, hb, hbN, ⟨a, ha⟩, hm⟩
    have htpos : 0 < t := by omega
    have hNpos : 0 < (p * t + 1) / 4 := lt_trans Nat.zero_lt_one (lt_trans hb hbN)
    have hapos : 0 < a := Nat.pos_of_ne_zero (fun e => by
      rw [e, mul_zero] at ha
      omega)
    have hpt4 : (p * t + 1) % 4 = 0 := by
      have hh : (p * t) % 4 = 3 := by
        rw [Nat.mul_mod p t 4, hp4, ht4]
      omega
    have hprod : 4 * a * b = p * t + 1 := by
      have h4 : 4 * ((p * t + 1) / 4) = p * t + 1 := by
        rw [Nat.mul_comm]
        exact Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero hpt4)
      rw [ha] at h4
      calc
        4 * a * b = 4 * (b * a) := by ring
        _ = p * t + 1 := h4
    let v := b / t + 1
    have hv : 0 < v := Nat.zero_lt_succ _
    have htv : b + 1 = t * v := by
      have ht := Nat.mod_add_div b t
      rw [hm] at ht
      have hh : t * v = t * (b / t) + t := by dsimp [v]; ring
      omega
    have hs : 4 * a * (b + 1) = p * t + (4 * a + 1) := by
      rw [Nat.mul_add, Nat.mul_one, hprod]
      omega
    have htdiv : t ∣ 4 * a + 1 := by
      have hd : t ∣ 4 * a * (b + 1) := by
        rw [htv]
        exact (Nat.dvd_mul_right t v).mul_left (4 * a)
      rw [hs] at hd
      exact (Nat.dvd_add_iff_right (Nat.dvd_mul_left t p)).mpr hd
    obtain ⟨r, hr⟩ := htdiv
    have hrpos : 0 < r := Nat.pos_of_ne_zero (fun e => by
      rw [e, mul_zero] at hr
      omega)
    have hmul : t * (4 * a * v) = t * (p + r) := by
      calc
        t * (4 * a * v) = 4 * a * (b + 1) := by rw [htv]; ring
        _ = p * t + (4 * a + 1) := hs
        _ = t * (p + r) := by rw [hr]; ring
    exact ⟨a, r, v, hapos, hrpos, hv, Nat.eq_of_mul_eq_mul_left htpos hmul,
      ⟨t, by rw [hr, Nat.mul_comm]⟩⟩

/-- The `t = 3` slice needs no separate properness check: `(3*p+1)/4`
is `1 mod 3`, so a divisor `2 mod 3` is automatically proper. -/
theorem ES_of_third_modulator_divisor {p b : ℕ} (hp : p.Prime) (hp4 : p % 4 = 1)
    (hd : b ∣ (p * 3 + 1) / 4) (hb : b % 3 = 2) : ES p := by
  have hN : 4 * ((p * 3 + 1) / 4) = p * 3 + 1 := by omega
  have hm : ((p * 3 + 1) / 4) % 3 = 1 := by omega
  have hbN : b < (p * 3 + 1) / 4 := by
    have hp0 := hp.pos
    have hh := Nat.le_of_dvd (show 0 < (p * 3 + 1) / 4 by omega) hd
    omega
  obtain ⟨a, r, v, ha, hr, _, he, hdiv⟩ :=
    (weighted_u_one_iff_proper_divisor hp4).mpr
      ⟨3, b, by decide, by omega, hbN, hd, hb⟩
  exact (ES_iff_dual_divisor hp hp4).mpr (Or.inr
    ⟨a, 1, r, ha, by decide, hr, by simpa using hdiv, ⟨v, by simpa using he.symm⟩⟩)

/-- The `t=3` construction works at 131041; it fails at 2521, where the same
criterion accepts `t=15`. Neither result asserts that the slice is universal. -/
theorem weighted_u_one_sample_check :
    ES 131041 ∧
      (¬ ∃ b : ℕ, b ∣ (2521 * 3 + 1) / 4 ∧ b % 3 = 2) ∧
      (∃ a r v : ℕ, 0 < a ∧ 0 < r ∧ 0 < v ∧
        4 * a * v = 2521 + r ∧ r ∣ 4 * a + 1) := by
  refine ⟨ES_of_third_modulator_divisor (p := 131041) (b := 3389) (by norm_num)
    (by decide) (by decide) (by decide), ?_,
    (weighted_u_one_iff_proper_divisor (p := 2521) (by decide)).mpr
      ⟨15, 29, by decide, by decide, by decide, by decide, by decide⟩⟩
  rintro ⟨b, hb, hm⟩
  change b ∣ 31 ^ 1 * 61 ^ 1 at hb
  obtain ⟨u, v, hu, hv, rfl⟩ := exists_dvd_and_dvd_of_dvd_mul hb
  obtain ⟨i, hi, rfl⟩ := (Nat.dvd_prime_pow (show Nat.Prime 31 by decide)).mp hu
  obtain ⟨j, hj, rfl⟩ := (Nat.dvd_prime_pow (show Nat.Prime 61 by norm_num)).mp hv
  interval_cases i <;> interval_cases j <;> norm_num at hm

-- ════════════════════════════════════════════════════════════
-- §14 Weighted u = 1 small-side reduction
-- ════════════════════════════════════════════════════════════

/-- The weighted `u = 1` branch: `4*a*v = p+r` and `r ∣ 4*a+1`. -/
def WeightedUOne (p : ℕ) : Prop :=
  ∃ a r v : ℕ, 0 < a ∧ 0 < r ∧ 0 < v ∧ 4 * a * v = p + r ∧ r ∣ 4 * a + 1

/-- The offset-side (`r`-side) test: `r` is a short offset, `a` is a positive
divisor of `(p+r)/4`, and `r ∣ 4*a+1`. -/
def SmallRSide (p r : ℕ) : Prop :=
  r % 4 = 3 ∧ 4 ∣ p + r ∧ ∃ a : ℕ, 0 < a ∧ a ∣ (p + r) / 4 ∧ r ∣ 4 * a + 1

/-- The cofactor-side (`v`-side) test: `v < p`, `r ≡ 3 mod 4`, and the two
divisibility conditions that reconstruct the template. -/
def SmallVSide (p r v : ℕ) : Prop :=
  0 < v ∧ v < p ∧ r % 4 = 3 ∧ r ∣ p + v ∧ 4 * v ∣ p + r

private theorem r_mod_four {p r : ℕ} (hp4 : p % 4 = 1)
    (h4 : 4 ∣ p + r) : r % 4 = 3 := by
  have h0 : (p + r) % 4 = 0 := Nat.mod_eq_zero_of_dvd h4
  omega

/-- Template data extracted from a weighted `u = 1` witness: a modulator `t ≥ 3`
with `p + r + v = t*r*v`. -/
private theorem weighted_data {p a r v : ℕ} (hp4 : p % 4 = 1)
    (he : 4 * a * v = p + r) (hdiv : r ∣ 4 * a + 1) :
    ∃ t : ℕ, 3 ≤ t ∧ p + r + v = t * r * v := by
  obtain ⟨t, ht⟩ := hdiv
  have hr4 : r % 4 = 3 := r_mod_four hp4 ⟨a * v, by rw [← he]; ring⟩
  have ht4 : t % 4 = 3 := by
    have htm := congrArg (fun n : ℕ => n % 4) ht
    change (4 * a + 1) % 4 = (r * t) % 4 at htm
    rw [Nat.mul_mod r t 4, hr4] at htm
    omega
  have ht3 : 3 ≤ t := by omega
  refine ⟨t, ht3, ?_⟩
  calc
    p + r + v = 4 * a * v + v := by rw [he]
    _ = (4 * a + 1) * v := by ring
    _ = (r * t) * v := by rw [ht]
    _ = t * r * v := by ring

/-- The `r`-side bound `(3*r-1)^2 ≤ 3*p+1`, valid when `r ≤ v`. -/
theorem smallR_bound {p r v t : ℕ} (hr : 1 ≤ r) (ht : 3 ≤ t)
    (hpv : p + r + v = t * r * v) (hrv : r ≤ v) :
    (3 * r - 1) ^ 2 ≤ 3 * p + 1 := by
  have hpvz : (p : ℤ) + r + v = t * r * v := by exact_mod_cast hpv
  have hrz : (1 : ℤ) ≤ r := by exact_mod_cast hr
  have htz : (3 : ℤ) ≤ t := by exact_mod_cast ht
  have hrvz : (r : ℤ) ≤ v := by exact_mod_cast hrv
  have hcast : ((3 * r - 1 : ℕ) : ℤ) = 3 * (r : ℤ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ 3 * r)]
    push_cast
    ring
  have hmain : ((3 * r - 1 : ℕ) : ℤ) ^ 2 ≤ ((3 * p + 1 : ℕ) : ℤ) := by
    rw [hcast]
    push_cast
    nlinarith [mul_nonneg (show (0 : ℤ) ≤ (t : ℤ) - 3 by linarith)
                 (mul_nonneg (show (0 : ℤ) ≤ (r : ℤ) by linarith)
                   (show (0 : ℤ) ≤ (v : ℤ) by linarith)),
               mul_nonneg (show (0 : ℤ) ≤ 3 * (r : ℤ) - 1 by linarith)
                 (show (0 : ℤ) ≤ (v : ℤ) - (r : ℤ) by linarith)]
  exact_mod_cast hmain

/-- The `v`-side bound `(3*v-1)^2 ≤ 3*p+1`, valid when `v ≤ r`. -/
theorem smallV_bound {p r v t : ℕ} (hv : 1 ≤ v) (ht : 3 ≤ t)
    (hpv : p + r + v = t * r * v) (hvr : v ≤ r) :
    (3 * v - 1) ^ 2 ≤ 3 * p + 1 := by
  have hpvz : (p : ℤ) + r + v = t * r * v := by exact_mod_cast hpv
  have hvz : (1 : ℤ) ≤ v := by exact_mod_cast hv
  have htz : (3 : ℤ) ≤ t := by exact_mod_cast ht
  have hvzr : (v : ℤ) ≤ r := by exact_mod_cast hvr
  have hcast : ((3 * v - 1 : ℕ) : ℤ) = 3 * (v : ℤ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ 3 * v)]
    push_cast
    ring
  have hmain : ((3 * v - 1 : ℕ) : ℤ) ^ 2 ≤ ((3 * p + 1 : ℕ) : ℤ) := by
    rw [hcast]
    push_cast
    nlinarith [mul_nonneg (show (0 : ℤ) ≤ (t : ℤ) - 3 by linarith)
                 (mul_nonneg (show (0 : ℤ) ≤ (v : ℤ) by linarith)
                   (show (0 : ℤ) ≤ (r : ℤ) by linarith)),
               mul_nonneg (show (0 : ℤ) ≤ 3 * (v : ℤ) - 1 by linarith)
                 (show (0 : ℤ) ≤ (r : ℤ) - (v : ℤ) by linarith)]
  exact_mod_cast hmain

/-- The cofactor side is strictly below `p`. -/
theorem v_lt_p {p r v t : ℕ} (hr4 : r % 4 = 3) (hv : 0 < v) (ht : 3 ≤ t)
    (hpv : p + r + v = t * r * v) : v < p := by
  have hr3 : (3 : ℕ) ≤ r := by omega
  have hpvz : (p : ℤ) + r + v = t * r * v := by exact_mod_cast hpv
  have hvz : (1 : ℤ) ≤ v := by exact_mod_cast hv
  have htz : (3 : ℤ) ≤ t := by exact_mod_cast ht
  have hrz : (3 : ℤ) ≤ r := by exact_mod_cast hr3
  have hmain : (v : ℤ) < (p : ℤ) := by
    nlinarith [mul_nonneg (show (0 : ℤ) ≤ (t : ℤ) - 3 by linarith)
                 (mul_nonneg (show (0 : ℤ) ≤ (r : ℤ) by linarith)
                   (show (0 : ℤ) ≤ (v : ℤ) by linarith)),
               mul_nonneg (show (0 : ℤ) ≤ (r : ℤ) - 3 by linarith)
                 (show (0 : ℤ) ≤ 3 * (v : ℤ) - 1 by linarith),
               mul_nonneg (show (0 : ℤ) ≤ 3 * (r : ℤ) by positivity)
                 (show (0 : ℤ) ≤ (v : ℤ) - 1 by linarith)]
  exact_mod_cast hmain

/-- The offset side is strictly below `p`. -/
theorem r_lt_p {p r v t : ℕ} (hr4 : r % 4 = 3) (hv : 0 < v) (ht : 3 ≤ t)
    (hpv : p + r + v = t * r * v) : r < p := by
  have hr3 : (3 : ℕ) ≤ r := by omega
  have hpvz : (p : ℤ) + r + v = t * r * v := by exact_mod_cast hpv
  have hvz : (1 : ℤ) ≤ v := by exact_mod_cast hv
  have htz : (3 : ℤ) ≤ t := by exact_mod_cast ht
  have hrz : (3 : ℤ) ≤ r := by exact_mod_cast hr3
  have hmain : (r : ℤ) < (p : ℤ) := by
    nlinarith [mul_nonneg (show (0 : ℤ) ≤ (t : ℤ) - 3 by linarith)
                 (mul_nonneg (show (0 : ℤ) ≤ (r : ℤ) by linarith)
                   (show (0 : ℤ) ≤ (v : ℤ) by linarith)),
               mul_nonneg (show (0 : ℤ) ≤ (r : ℤ) - 3 by linarith)
                 (show (0 : ℤ) ≤ 3 * (v : ℤ) - 2 by linarith)]
  exact_mod_cast hmain

/-- The offset-side test is exactly the weighted `u = 1` witness at fixed `r`. -/
theorem smallRSide_iff_weighted {p r : ℕ} (hp4 : p % 4 = 1) :
    SmallRSide p r ↔
      ∃ a v : ℕ, 0 < a ∧ 0 < v ∧ 4 * a * v = p + r ∧ r ∣ 4 * a + 1 := by
  constructor
  · rintro ⟨hr4, h4dvd, a, ha, hadiv, hrdiv⟩
    obtain ⟨v, hv⟩ := hadiv
    have hx : 4 * ((p + r) / 4) = p + r := Nat.mul_div_cancel' h4dvd
    have hxpos : 0 < (p + r) / 4 := by omega
    have hvpos : 0 < v := by
      rcases Nat.eq_zero_or_pos v with hv0 | hvp
      · rw [hv0, mul_zero] at hv
        omega
      · exact hvp
    refine ⟨a, v, ha, hvpos, ?_, hrdiv⟩
    have h2 : 4 * (a * v) = p + r := by rw [← hv]; exact hx
    simpa only [mul_assoc] using h2
  · rintro ⟨a, v, ha, hv, he, hrdiv⟩
    have h4 : 4 ∣ p + r := ⟨a * v, by rw [← he]; ring⟩
    have hx : 4 * ((p + r) / 4) = p + r := Nat.mul_div_cancel' h4
    have hxa : (p + r) / 4 = a * v := by
      apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 4)
      rw [hx, ← he]
      ring
    exact ⟨r_mod_four hp4 h4, h4, a, ha, ⟨v, hxa⟩, hrdiv⟩

/-- The cofactor-side test is exactly the weighted `u = 1` witness at fixed
`r`, `v`. The coprimality needed for Euclid's lemma is automatic for prime `p`. -/
theorem smallVSide_iff_weighted {p r v : ℕ} (hp : p.Prime) (hp4 : p % 4 = 1) :
    SmallVSide p r v ↔
      ∃ a : ℕ, 0 < a ∧ 4 * a * v = p + r ∧ r ∣ 4 * a + 1 := by
  constructor
  · rintro ⟨hv0, _hvp, _hr4, hrpv, h4v⟩
    obtain ⟨c, hc⟩ := h4v
    have hcpos : 0 < c := by
      rcases Nat.eq_zero_or_pos c with h0 | hpos
      · rw [h0, mul_zero] at hc
        have := hp.pos
        omega
      · exact hpos
    have hcop : Nat.Coprime r v := by
      rw [Nat.coprime_iff_gcd_eq_one]
      have hdr : Nat.gcd r v ∣ r := Nat.gcd_dvd_left r v
      have hdv : Nat.gcd r v ∣ v := Nat.gcd_dvd_right r v
      have hdp : Nat.gcd r v ∣ p :=
        (Nat.dvd_add_iff_left hdv).mpr (hdr.trans hrpv)
      rcases hp.eq_one_or_self_of_dvd (Nat.gcd r v) hdp with h1 | h1
      · exact h1
      · exfalso
        have hpv : p ∣ v := h1 ▸ hdv
        have hle := Nat.le_of_dvd hv0 hpv
        omega
    have hdiv : r ∣ (4 * c + 1) * v := by
      have hsum : (4 * c + 1) * v = p + r + v := by rw [hc]; ring
      rw [hsum]
      have hh : r ∣ p + r + v := by
        have h1 : r ∣ r + (p + v) := (Nat.dvd_add_iff_right (dvd_refl r)).mp hrpv
        simpa only [add_assoc, add_comm, add_left_comm] using h1
      exact hh
    refine ⟨c, hcpos, ?_, hcop.dvd_of_dvd_mul_right hdiv⟩
    rw [hc]
    ring
  · rintro ⟨a, ha, he, hrdiv⟩
    have hv0 : 0 < v := by
      rcases Nat.eq_zero_or_pos v with hvz | hvp
      · rw [hvz, mul_zero] at he
        have := hp.pos
        omega
      · exact hvp
    have h4 : 4 ∣ p + r := ⟨a * v, by rw [← he]; ring⟩
    have hr4 : r % 4 = 3 := r_mod_four hp4 h4
    have hrpos : 0 < r := by omega
    obtain ⟨t, ht3, hpv⟩ := weighted_data hp4 he hrdiv
    have hlt : v < p := v_lt_p hr4 hv0 ht3 hpv
    have hrpv : r ∣ p + v := by
      have hh : r ∣ p + r + v := ⟨t * v, by rw [hpv]; ring⟩
      exact (Nat.dvd_add_iff_right (dvd_refl r)).mpr
        (by simpa only [add_assoc, add_comm, add_left_comm] using hh)
    exact ⟨hv0, hlt, hr4, hrpv, ⟨a, by rw [← he]; ring⟩⟩

/-- The offset-side test yields a weighted `u = 1` witness. -/
theorem weightedUOne_of_smallRSide {p r : ℕ} (h : SmallRSide p r) :
    WeightedUOne p := by
  obtain ⟨hr4, h4dvd, a, ha, hadiv, hrdiv⟩ := h
  obtain ⟨v, hv⟩ := hadiv
  have hx : 4 * ((p + r) / 4) = p + r := Nat.mul_div_cancel' h4dvd
  have hxpos : 0 < (p + r) / 4 := by omega
  have hvpos : 0 < v := by
    rcases Nat.eq_zero_or_pos v with hv0 | hvp
    · rw [hv0, mul_zero] at hv
      omega
    · exact hvp
  refine ⟨a, r, v, ha, by omega, hvpos, ?_, hrdiv⟩
  have h2 : 4 * (a * v) = p + r := by rw [← hv]; exact hx
  simpa only [mul_assoc] using h2

/-- The cofactor-side test yields a weighted `u = 1` witness. -/
theorem weightedUOne_of_smallVSide {p r v : ℕ} (hp : p.Prime) (hp4 : p % 4 = 1)
    (h : SmallVSide p r v) : WeightedUOne p := by
  obtain ⟨a, ha, he, hdiv⟩ := (smallVSide_iff_weighted hp hp4).mp h
  have hrpos : 0 < r := by
    have hr4 : r % 4 = 3 := h.2.2.1
    omega
  exact ⟨a, r, v, ha, hrpos, h.1, he, hdiv⟩

/-- From a weighted witness, at least one of the two small sides satisfies its
exact quadratic bound. This is the rigorous finite split. -/
theorem weightedUOne_small_side_split {p : ℕ} (hp4 : p % 4 = 1)
    (h : WeightedUOne p) :
    (∃ r : ℕ, SmallRSide p r ∧ (3 * r - 1) ^ 2 ≤ 3 * p + 1) ∨
      (∃ r v : ℕ, SmallVSide p r v ∧ (3 * v - 1) ^ 2 ≤ 3 * p + 1) := by
  obtain ⟨a, r, v, ha, hr, hv, he, hdiv⟩ := h
  have h4 : 4 ∣ p + r := ⟨a * v, by rw [← he]; ring⟩
  have hr4 : r % 4 = 3 := r_mod_four hp4 h4
  obtain ⟨t, ht3, hpv⟩ := weighted_data hp4 he hdiv
  have hr1 : 1 ≤ r := by omega
  rcases le_total r v with hle | hle
  · left
    exact ⟨r, (smallRSide_iff_weighted hp4).mpr ⟨a, v, ha, hv, he, hdiv⟩,
      smallR_bound hr1 ht3 hpv hle⟩
  · right
    have hrpv : r ∣ p + v := by
      have hh : r ∣ p + r + v := ⟨t * v, by rw [hpv]; ring⟩
      exact (Nat.dvd_add_iff_right (dvd_refl r)).mpr
        (by simpa only [add_assoc, add_comm, add_left_comm] using hh)
    exact ⟨r, v, ⟨hv, v_lt_p hr4 hv ht3 hpv, hr4, hrpv, ⟨a, by rw [← he]; ring⟩⟩,
      smallV_bound hv ht3 hpv hle⟩

theorem weightedUOne_iff_exists_smallRSide {p : ℕ} (hp4 : p % 4 = 1) :
    WeightedUOne p ↔ ∃ r : ℕ, SmallRSide p r := by
  constructor
  · rintro ⟨a, r, v, ha, hr, hv, he, hdiv⟩
    exact ⟨r, (smallRSide_iff_weighted hp4).mpr ⟨a, v, ha, hv, he, hdiv⟩⟩
  · rintro ⟨r, hr⟩
    obtain ⟨a, v, ha, hv, he, hdiv⟩ := (smallRSide_iff_weighted hp4).mp hr
    have hrpos : 0 < r := by
      have hr4 : r % 4 = 3 := hr.1
      omega
    exact ⟨a, r, v, ha, hrpos, hv, he, hdiv⟩

theorem weightedUOne_iff_exists_smallVSide {p : ℕ} (hp : p.Prime) (hp4 : p % 4 = 1) :
    WeightedUOne p ↔ ∃ r v : ℕ, SmallVSide p r v := by
  constructor
  · rintro ⟨a, r, v, ha, hr, hv, he, hdiv⟩
    exact ⟨r, v, (smallVSide_iff_weighted hp hp4).mpr ⟨a, ha, he, hdiv⟩⟩
  · rintro ⟨r, v, hv⟩
    exact weightedUOne_of_smallVSide hp hp4 hv

/-- Every weighted `u = 1` witness yields `ES p` through the dual-divisor
criterion. -/
theorem ES_of_weightedUOne {p : ℕ} (hp : p.Prime) (hp4 : p % 4 = 1)
    (h : WeightedUOne p) : ES p := by
  obtain ⟨a, r, v, ha, hr, hv, he, hdiv⟩ := h
  refine (ES_iff_dual_divisor hp hp4).mpr (Or.inr ⟨a, 1, r, ha, by decide, hr,
    by simpa using hdiv, ?_⟩)
  exact ⟨v, by rw [← he]; ring⟩

/-- A divisor of `p+v` in the class `-1 mod 4*v` yields ED2. -/
theorem ED2Witness_of_p_add_divisor {p v q : ℕ} (hv : 0 < v)
    (hd : q ∣ p + v) (hq : 4 * v ∣ q + 1) : ED2Witness p := by
  obtain ⟨t, ht⟩ := hq
  have ht0 : 0 < t := Nat.pos_of_ne_zero fun e => by rw [e, mul_zero] at ht; omega
  refine ⟨t, v, 1, ht0, hv, by decide, ?_⟩
  have hq' : 4 * t * v * 1 - 1 = q := by
    rw [mul_one, show 4 * t * v = (4 * v) * t by ring, ← ht]; omega
  have hlin : p + 4 * t * v ^ 2 = (p + v) + q * v := by
    rw [← hq', mul_one]
    have hpos : 1 ≤ 4 * t * v := Nat.succ_le_of_lt (by positivity)
    zify [hpos]
    ring
  rw [hq', hlin]
  exact Nat.dvd_add hd (Nat.dvd_mul_right q v)

/-- A weighted unit-factor witness can fall into ED2 at either factor of
`p+v`. If `v` is divisible by four, the complementary factor does so. -/
theorem weightedUOne_cofactor_excluded {p a r v : ℕ} (hp : p.Prime) (hp4 : p % 4 = 1)
    (hv : 0 < v) (hx : 4 * a * v = p + r) (hd : r ∣ 4 * a + 1)
    (he : 4 ∣ v ∨ 4 * v ∣ p - 1) : ED2Witness p := by
  have hr4 : r % 4 = 3 := r_mod_four hp4 ⟨a * v, by rw [← hx]; ring⟩
  obtain ⟨s, hs, hdata⟩ := weighted_data hp4 hx hd
  have hrp : r < p := r_lt_p hr4 hv hs hdata
  have hd1 : r ∣ p + v := by
    have hm : (4 * a + 1) * v = (p + v) + r := by rw [Nat.add_mul, one_mul, hx]; ring
    exact (Nat.dvd_add_iff_left (dvd_refl r)).mpr (hm ▸ Dvd.dvd.mul_right hd v)
  rcases he with h4 | hpre
  · have hr0 : 0 < r := by omega
    have hcrp : r.Coprime p := (Nat.coprime_of_lt_prime hr0 hrp hp).symm
    have hvx : v ∣ p + r := ⟨4 * a, by rw [← hx]; ring⟩
    have hcrv := (Nat.coprime_add_self_right.mpr hcrp).of_dvd_right hvx
    obtain ⟨b, hb⟩ := hd1
    have hbd : v ∣ b + 1 := hcrv.symm.dvd_of_dvd_mul_left (by
      have he : r * (b + 1) = (p + r) + v := by rw [Nat.mul_add, mul_one, ← hb]; ring
      rw [he]
      exact Nat.dvd_add hvx (dvd_refl v))
    obtain ⟨a', ha'⟩ := h4
    obtain ⟨t, ht⟩ := hbd
    have ha0 : 0 < a' := Nat.pos_of_ne_zero fun e => by rw [e, mul_zero] at ha'; omega
    have ht0 : 0 < t := Nat.pos_of_ne_zero fun e => by rw [e, mul_zero] at ht; omega
    have he : 4 * a' * 1 * t - 1 = b := by rw [mul_one, ← ha', ← ht]; omega
    have hbdiv : b ∣ p + v := ⟨r, hb.trans (mul_comm r b)⟩
    refine ⟨a', 1, t, ha0, by decide, ht0, ?_⟩
    rw [he]
    simpa only [one_pow, mul_one, ← ha'] using hbdiv
  · have hsum : 4 * v ∣ (p - 1) + (r + 1) := by
      rw [show (p - 1) + (r + 1) = p + r by have := hp.pos; omega]
      exact ⟨a, by rw [← hx]; ring⟩
    exact ED2Witness_of_p_add_divisor hv hd1 ((Nat.dvd_add_iff_right hpre).mpr hsum)

/-- What is left of the unit-factor weighted branch after ED2. -/
def RestrictedWeightedUOne (p : ℕ) : Prop :=
  ∃ a r v : ℕ, 0 < a ∧ 0 < r ∧ 0 < v ∧ 4 * a * v = p + r ∧ r ∣ 4 * a + 1 ∧
    ¬ 4 ∣ v ∧ ¬ 4 * v ∣ p - 1 ∧ (p % 840 = 1 → 9 ≤ v)

theorem weightedUOne_iff_restricted_of_not_ED2 {p : ℕ} (hp : p.Prime)
    (hp4 : p % 4 = 1) (hno : ¬ ED2Witness p) :
    WeightedUOne p ↔ RestrictedWeightedUOne p := by
  constructor
  · rintro ⟨a, r, v, ha, hr, hv, hx, hd⟩
    have h4 : ¬ 4 ∣ v := fun h => hno (weightedUOne_cofactor_excluded hp hp4 hv hx hd (Or.inl h))
    have hpre : ¬ 4 * v ∣ p - 1 :=
      fun h => hno (weightedUOne_cofactor_excluded hp hp4 hv hx hd (Or.inr h))
    refine ⟨a, r, v, ha, hr, hv, hx, hd, h4, hpre, ?_⟩
    intro h840
    have hp840 : 840 ∣ p - 1 := ⟨p / 840, by omega⟩
    by_contra h
    have hv8 : v < 9 := by omega
    interval_cases v <;> first
      | exact h4 (by decide)
      | exact hpre (dvd_trans (by decide) hp840)
  · rintro ⟨a, r, v, ha, hr, hv, hx, hd, _, _, _⟩
    exact ⟨a, r, v, ha, hr, hv, hx, hd⟩

private def SmallModulatorLaw (s : ℕ) : Prop :=
  ∀ a u t : Fin s, (4 * a.val * u.val * t.val) % s = 1 →
    (u.val + t.val) % s = 0 →
    a.val = s - 1 ∨ u.val = s - 1 ∨ t.val = s - 1 ∨
    (a.val * u.val) % s = s - 1 ∨ (a.val * t.val) % s = s - 1 ∨
    (u.val * t.val) % s = s - 1

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem small_modulator_law {s : ℕ} (hs : s = 3 ∨ s = 7 ∨ s = 15) :
    SmallModulatorLaw s := by
  rcases hs with rfl | rfl | rfl <;> unfold SmallModulatorLaw <;> decide

/-- For each of the indicated modulators, a subproduct of the three
factors already meets the `u = 1` divisor class. -/
theorem weightedUOne_of_small_modulator {p a u t s : ℕ} (hp4 : p % 4 = 1)
    (hs : s = 3 ∨ s = 7 ∨ s = 15) (hN : 4 * a * u * t = p * s + 1)
    (hU : s ∣ u + t) : WeightedUOne p := by
  have hs1 : 1 < s := by rcases hs with h | h | h <;> omega
  let A := a * u * t
  have hA : 4 * A = p * s + 1 := by dsimp [A]; rw [← hN]; ring
  have hAN : A = (p * s + 1) / 4 := by omega
  have hm : (4 * a * u * t) ≡ 1 [MOD s] := by
    rw [hN]
    simpa using (Nat.dvd_mul_left s p).modEq_zero_nat.add_right 1
  let ar : Fin s := ⟨a % s, Nat.mod_lt _ (by omega)⟩
  let ur : Fin s := ⟨u % s, Nat.mod_lt _ (by omega)⟩
  let tr : Fin s := ⟨t % s, Nat.mod_lt _ (by omega)⟩
  have hrA : ar.val ≡ a [MOD s] := Nat.mod_modEq a s
  have hrU : ur.val ≡ u [MOD s] := Nat.mod_modEq u s
  have hrT : tr.val ≡ t [MOD s] := Nat.mod_modEq t s
  have he := small_modulator_law hs ar ur tr
    (Eq.trans ((((hrA.mul_left 4).mul hrU).mul hrT).trans hm) (Nat.mod_eq_of_lt hs1))
    (Eq.trans ((hrU.add hrT).trans hU.modEq_zero_nat) (Nat.zero_mod s))
  obtain ⟨b, hb, hbm⟩ : ∃ b, b ∣ A ∧ b % s = s - 1 := by
    rcases he with he | he | he | he | he | he
    · exact ⟨a, ⟨u * t, by dsimp [A]; ring⟩, he⟩
    · exact ⟨u, ⟨a * t, by dsimp [A]; ring⟩, he⟩
    · exact ⟨t, ⟨a * u, by dsimp [A]; ring⟩, he⟩
    · exact ⟨a * u, Nat.dvd_mul_right _ _, Eq.trans (hrA.mul hrU).symm he⟩
    · exact ⟨a * t, ⟨u, by dsimp [A]; ring⟩, Eq.trans (hrA.mul hrT).symm he⟩
    · exact ⟨u * t, ⟨a, by dsimp [A]; ring⟩, Eq.trans (hrU.mul hrT).symm he⟩
  have hs3 : s % 4 = 3 := by rcases hs with h | h | h <;> omega
  have hb1 : 1 < b := by
    have h := Nat.mod_le b s
    have hs2 : 2 < s := by rcases hs with h | h | h <;> omega
    omega
  have hApos : 0 < A := by omega
  have hproper : b < A := by
    refine lt_of_le_of_ne (Nat.le_of_dvd hApos hb) ?_
    intro heq
    have hbA : A % s = s - 1 := heq ▸ hbm
    have hsA : (4 * A) % s = 1 := by
      rw [hA]
      exact Eq.trans ((Nat.dvd_mul_left s p).modEq_zero_nat.add_right 1)
        (Nat.mod_eq_of_lt hs1)
    rw [Nat.mul_mod, hbA] at hsA
    rcases hs with rfl | rfl | rfl <;> norm_num at hsA
  rw [hAN] at hb hproper
  exact (weighted_u_one_iff_proper_divisor hp4).mpr ⟨s, b, hs3, hb1, hproper, hb, hbm⟩

private theorem weightedUOne_of_unit_modulator_factor {p a u v s : ℕ}
    (ha : 0 < a) (hv : 0 < v) (hA : 4 * a * u = p * s + 1)
    (hS : s * v = u + 1) : WeightedUOne p := by
  have hm : (4 * a * v) * s = p * s + (4 * a + 1) := by
    calc
      _ = 4 * a * (s * v) := by ring
      _ = _ := by rw [hS, Nat.mul_add, hA, mul_one]; omega
  have hp : p < 4 * a * v := Nat.lt_of_mul_lt_mul_right (a := s) (by omega)
  let r := 4 * a * v - p
  have hr : 0 < r := by dsimp [r]; omega
  have hx : 4 * a * v = p + r := by dsimp [r]; omega
  have hrs : r * s = 4 * a + 1 := by rw [hx, Nat.add_mul] at hm; omega
  exact ⟨a, r, v, ha, hr, hv, hx, ⟨s, hrs.symm⟩⟩

/-- A weighted modulator outside the three collapsing slices, with both
paired factors and the quotient strictly above one. -/
def ProperWeightedModulator (p : ℕ) : Prop :=
  ∃ a u t v s : ℕ, 0 < a ∧ 1 < u ∧ 1 < t ∧ 1 < v ∧
    11 ≤ s ∧ s % 4 = 3 ∧ s ≠ 15 ∧ 4 * a * u * t = p * s + 1 ∧ s * v = u + t

theorem ES_of_properWeightedModulator {p : ℕ} (hp : p.Prime) (hp4 : p % 4 = 1)
    (h : ProperWeightedModulator p) : ES p := by
  obtain ⟨a, u, t, v, s, ha, hu, ht, hv, _, _, _, hA, hS⟩ := h
  refine (ES_iff_factor_template hp hp4).mpr ⟨a, u, v, t, ha, by omega, by omega,
    by omega, Or.inr ?_⟩
  rw [hA, Nat.add_sub_cancel]
  calc
    p * s * v = p * (s * v) := by ring
    _ = p * (t + u) := by rw [hS, add_comm]

/-- Recover the short offset and retain the coefficient in the bound. -/
theorem weighted_modulator_coordinates_and_cap {p a u t v s : ℕ}
    (hp4 : p % 4 = 1) (hut : u ≤ t)
    (hs : 1 < s) (hA : 4 * a * u * t = p * s + 1) (hS : s * v = u + t) :
    ∃ r : ℕ, r % 4 = 3 ∧ r < p ∧ 4 * a * u * v = p + r ∧
      r * s = 4 * a * u ^ 2 + 1 ∧ a * v ^ 2 * (3 * s - 1) ≤ p ^ 2 := by
  have hsum : 4 * a * u * v * s = p * s + (4 * a * u ^ 2 + 1) := by
    calc
      _ = 4 * a * u * (s * v) := by ring
      _ = 4 * a * u * t + (4 * a * u ^ 2) := by rw [hS]; ring
      _ = _ := by rw [hA]; ring
  have hgt : p < 4 * a * u * v := Nat.lt_of_mul_lt_mul_right (a := s) (by omega)
  let r := 4 * a * u * v - p
  have hR : 4 * a * u * v = p + r := by dsimp [r]; omega
  have hr4 : r % 4 = 3 := by
    have hd : 4 ∣ p + r := ⟨a * u * v, by rw [← hR]; ring⟩
    have hz := Nat.mod_eq_zero_of_dvd hd
    omega
  have hr3 : 3 ≤ r := by omega
  have hrs : r * s = 4 * a * u ^ 2 + 1 := by rw [hR, Nat.add_mul] at hsum; omega
  have hle : 3 * s - 1 ≤ 4 * a * u ^ 2 := by
    have := Nat.mul_le_mul_right s hr3
    omega
  have hprod : (2 * a * u * v) * s ≤ p * s + 1 := by
    calc
      _ = (2 * a * u) * (s * v) := by ring
      _ ≤ (2 * a * u) * (t + t) := by
        rw [hS]
        exact Nat.mul_le_mul_left _ (Nat.add_le_add_right hut t)
      _ = p * s + 1 := by
        calc
          _ = 4 * a * u * t := by ring
          _ = _ := hA
  have hmid : 2 * a * u * v ≤ p := by
    by_contra hn
    have hm := Nat.mul_le_mul_right s (show p + 1 ≤ 2 * a * u * v by omega)
    rw [Nat.add_mul, one_mul] at hm
    omega
  have hrp : r < p := by
    have hdouble : 4 * a * u * v = 2 * (2 * a * u * v) := by ring
    omega
  refine ⟨r, hr4, hrp, hR, hrs, ?_⟩
  calc
    a * v ^ 2 * (3 * s - 1) ≤ a * v ^ 2 * (4 * a * u ^ 2) := Nat.mul_le_mul_left _ hle
    _ = (2 * a * u * v) ^ 2 := by ring
    _ ≤ p ^ 2 := Nat.pow_le_pow_left hmid 2

/-- A successful modulator is bounded by the input even when its
candidate construction generates arbitrarily large modulators. -/
theorem weighted_modulator_multiplier_bound {p a u t v s : ℕ}
    (hp4 : p % 4 = 1) (ha : 0 < a) (hut : u ≤ t)
    (hs : 1 < s) (hA : 4 * a * u * t = p * s + 1) (hS : s * v = u + t) :
    v ^ 2 * (3 * s - 1) ≤ p ^ 2 := by
  obtain ⟨r, _, _, _, _, hcap⟩ := weighted_modulator_coordinates_and_cap hp4 hut hs hA hS
  have hm := Nat.mul_le_mul_right (v ^ 2 * (3 * s - 1)) (show (1 : ℕ) ≤ a from ha)
  rw [one_mul, ← mul_assoc] at hm
  exact hm.trans hcap

private theorem modulator_factor_pair_bound {p s n u t : ℕ}
    (hp4 : p % 4 = 1) (hs : 1 < s) (hf : p * s + 1 = 4 * n)
    (hu : 0 < u) (ht : 0 < t) (hD : u * t ∣ n) (hS : s ∣ u + t) :
    3 * s ≤ p ^ 2 + 1 := by
  obtain ⟨a, ha⟩ := hD
  obtain ⟨v, hv⟩ := hS
  have he : 4 * a * u * t = p * s + 1 := by rw [hf, ha]; ring
  have ha0 : 0 < a := Nat.pos_of_ne_zero (fun e => by simp [e] at he)
  have hv0 : 0 < v := Nat.pos_of_ne_zero (fun e => by simp [e, hu.ne'] at hv)
  have hcap : v ^ 2 * (3 * s - 1) ≤ p ^ 2 := by
    rcases le_total u t with h | h
    · exact weighted_modulator_multiplier_bound hp4 ha0 h hs he hv.symm
    · exact weighted_modulator_multiplier_bound hp4 ha0 h hs
        (by simpa only [mul_assoc, mul_comm t u] using he)
        (by simpa only [add_comm u t] using hv.symm)
  have hv1 : (1 : ℕ) ≤ v ^ 2 := Nat.succ_le_of_lt (Nat.pow_pos hv0)
  have hcap' := (Nat.mul_le_mul_right (3 * s - 1) hv1).trans hcap
  rw [one_mul] at hcap'
  omega

/-- A divisor of `(23*p+1)/12` selects the cofactor and the short offset. -/
theorem short_weighted_of_23_divisor {p t : ℕ} (hp : 1 < p) (ht : 20 < t)
    (ht23 : t % 23 = 20) (hd : 12 * t ∣ 23 * p + 1) :
    ∃ r a v : ℕ, 0 < r ∧ r < p ∧ 0 < a ∧ 1 < v ∧
      t + 3 = 23 * v ∧ 12 * a * v = p + r ∧ t * r = 3 * p + v ∧
      23 * r = 36 * a + 1 := by
  obtain ⟨a, ha⟩ := hd
  let v := (t + 3) / 23
  have hv : 23 * v = t + 3 := by dsimp [v]; omega
  have hv1 : 1 < v := by omega
  have ha0 : 0 < a := Nat.pos_of_ne_zero (fun e => by simp [e] at ha)
  have he : 23 * (12 * a * v) = 23 * p + (36 * a + 1) := calc
    _ = (12 * a) * (23 * v) := by ring
    _ = (12 * a) * (t + 3) := by rw [hv]
    _ = (12 * t) * a + 36 * a := by ring
    _ = _ := by rw [← ha]; ring
  let r := 12 * a * v - p
  have hsum : 12 * a * v = p + r := by dsimp [r]; omega
  have hr23 : 23 * r = 36 * a + 1 := by rw [hsum, Nat.mul_add] at he; omega
  have hr : 0 < r := by omega
  have htr : t * r = 3 * p + v := by
    apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 23)
    calc
      _ = t * (23 * r) := by ring
      _ = 3 * ((12 * t) * a) + t := by rw [hr23]; ring
      _ = 23 * (3 * p) + (t + 3) := by rw [← ha]; ring
      _ = 23 * (3 * p + v) := by rw [← hv]; ring
  have hrp : r < p := by
    have hlt : v < p * (t - 3) := by
      have hlt' : v < t - 3 := by omega
      exact hlt'.trans_le (by simpa only [one_mul] using
        (Nat.mul_le_mul_right (t - 3) (show 1 ≤ p by omega)))
    have hep : p * (t - 3) + 3 * p = t * p := by
      calc
        _ = p * ((t - 3) + 3) := by ring
        _ = t * p := by rw [Nat.sub_add_cancel (by omega : 3 ≤ t), Nat.mul_comm]
    apply Nat.lt_of_mul_lt_mul_left (a := t)
    omega
  exact ⟨r, a, v, hr, hrp, ha0, hv1, hv.symm, hsum, htr, hr23⟩

theorem ES_of_23_divisor {p t : ℕ} (hp : 1 < p) (ht : 20 < t)
    (ht23 : t % 23 = 20) (hd : 12 * t ∣ 23 * p + 1) : ES p := by
  obtain ⟨r, a, v, hr, _, _, hv, _, hsum, htr, _⟩ := short_weighted_of_23_divisor hp ht ht23 hd
  apply es_of_weighted_offset_pair (p := p) (r := r) (u := 3) (v := v)
    (by omega) hr (by decide) (by omega)
  · exact ⟨a, by rw [← hsum]; ring⟩
  · exact ⟨t, by simpa only [Nat.mul_comm p 3, Nat.mul_comm r t] using htr.symm⟩

section SignedFactors23

open scoped Pointwise

/-- Exponents realized by splitting the supplied factors between two
disjoint products, or leaving each factor unused. -/
def signedExponentSums {q : ℕ} : List (ℕ × ZMod q) → Finset (ZMod q)
  | [] => {0}
  | f :: fs => ({0, f.2, -f.2} : Finset (ZMod q)) + signedExponentSums fs

private theorem signedExponentSums_zero {q : ℕ} (fs : List (ℕ × ZMod q)) :
    0 ∈ signedExponentSums fs := by
  induction fs with
  | nil => simp [signedExponentSums]
  | cons f fs ih => exact Finset.mem_add.mpr ⟨0, by simp, 0, ih, by simp⟩

/-- Each nonzero exponent adds two to the lower bound until the prime
order exponent group is covered. -/
theorem signedExponentSums_card {q : ℕ} (hq : q.Prime) (hq2 : 2 < q)
    (fs : List (ℕ × ZMod q)) (h : ∀ f ∈ fs, f.2 ≠ 0) :
    min q (2 * fs.length + 1) ≤ (signedExponentSums fs).card := by
  letI : Fact q.Prime := ⟨hq⟩
  have htwo : (2 : ZMod q) ≠ 0 := by
    intro h0
    have hd := (ZMod.natCast_zmod_eq_zero_iff_dvd 2 q).mp h0
    exact (not_le_of_gt hq2) (Nat.le_of_dvd (by decide) hd)
  induction fs with
  | nil => simpa [signedExponentSums] using (min_le_right q 1)
  | cons f fs ih =>
    have hf := h f List.mem_cons_self
    have hi := ih (fun w hw => h w (List.mem_cons_of_mem f hw))
    have hne : f.2 ≠ -f.2 := by
      intro he
      have hm : (2 : ZMod q) * f.2 = 0 := by linear_combination he
      exact hf ((mul_eq_zero.mp hm).resolve_left htwo)
    let F : Finset (ZMod q) := {0, f.2, -f.2}
    have hc : F.card = 3 := by
      simp [F, Finset.card_insert_of_not_mem, hf, hne, Ne.symm hf]
    have hb := ZMod.cauchy_davenport hq (s := F) (t := signedExponentSums fs)
      ⟨0, by simp [F]⟩ ⟨0, signedExponentSums_zero fs⟩
    rw [hc] at hb
    change _ ≤ (signedExponentSums (f :: fs)).card at hb
    simp only [List.length_cons]
    omega

theorem signedExponentSums_eq_univ {q : ℕ} [NeZero q] (hq : q.Prime) (hq2 : 2 < q)
    (fs : List (ℕ × ZMod q)) (h : ∀ f ∈ fs, f.2 ≠ 0) (hlen : q ≤ 2 * fs.length + 1) :
    signedExponentSums fs = Finset.univ := by
  apply Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
  rw [Finset.card_univ, ZMod.card]
  simpa only [min_eq_left hlen] using signedExponentSums_card hq hq2 fs h

private theorem power_residue_add {q s : ℕ} [NeZero q] (g : ZMod s) (hg : g ^ q = 1)
    (x y : ZMod q) : g ^ (x + y).val = g ^ x.val * g ^ y.val := by
  rw [← pow_add, ZMod.val_add]
  have he := Nat.mod_add_div (x.val + y.val) q
  conv_rhs => rw [← he, pow_add, pow_mul, hg, one_pow, mul_one]

private theorem signedExponentSums_rep {q s : ℕ} [NeZero q]
    (g : ZMod s) (hg : g ^ q = 1) (fs : List (ℕ × ZMod q)) (z : ZMod q)
    (h : ∀ f ∈ fs, 0 < f.1 ∧ (f.1 : ZMod s) = g ^ f.2.val)
    (hz : z ∈ signedExponentSums fs) :
    ∃ u t d : ℕ, 0 < u ∧ 0 < t ∧ u * t * d = (fs.map Prod.fst).prod ∧
      (u : ZMod s) = g ^ z.val * (t : ZMod s) := by
  induction fs generalizing z with
  | nil =>
    have e : z = 0 := by simpa [signedExponentSums] using hz
    exact ⟨1, 1, 1, by decide, by decide, rfl, by rw [e]; simp⟩
  | cons f fs ih =>
    obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_add.mp hz
    obtain ⟨u, t, d, hu, ht, hprod, he⟩ :=
      ih b (fun x hx => h x (List.mem_cons_of_mem _ hx)) hb
    have hf := h f List.mem_cons_self
    have hcases : a = 0 ∨ a = f.2 ∨ a = -f.2 := by simpa using ha
    rcases hcases with rfl | rfl | rfl
    · refine ⟨u, t, f.1 * d, hu, ht, ?_, by simpa using he⟩
      simp only [List.map_cons, List.prod_cons, ← hprod]
      ring
    · refine ⟨f.1 * u, t, d, Nat.mul_pos hf.1 hu, ht, ?_, ?_⟩
      · simp only [List.map_cons, List.prod_cons, ← hprod]; ring
      · rw [Nat.cast_mul, hf.2, he, power_residue_add g hg]; ring
    · refine ⟨u, f.1 * t, d, hu, Nat.mul_pos hf.1 ht, ?_, ?_⟩
      · simp only [List.map_cons, List.prod_cons, ← hprod]; ring
      · have hh : g ^ (-f.2).val * g ^ f.2.val = 1 := by
          rw [← power_residue_add g hg, neg_add_cancel]
          simp
        rw [Nat.cast_mul, hf.2, he, power_residue_add g hg]
        calc
          _ = (g ^ (-f.2).val * g ^ f.2.val) * (g ^ b.val * (t : ZMod s)) := by
            rw [hh, one_mul]
          _ = _ := by ring

private theorem weighted_pair_of_signedExponentSums {p s q f : ℕ} [NeZero q]
    (g : ZMod s) (hg : g ^ q = 1)
    {z : ZMod q} {fs : List (ℕ × ZMod q)}
    (hf : 0 < f) (hfz : (f : ZMod s) = -(g ^ z.val))
    (hfs : ∀ w ∈ fs, 0 < w.1 ∧ (w.1 : ZMod s) = g ^ w.2.val)
    (hz : z ∈ signedExponentSums fs) (hd : 4 * f * (fs.map Prod.fst).prod ∣ s * p + 1) :
    ∃ a u v t : ℕ, 0 < a ∧ 0 < u ∧ 0 < v ∧ 0 < t ∧
      4 * a * u * t = p * s + 1 ∧ s * v = u + t := by
  obtain ⟨k, hk⟩ := hd
  obtain ⟨u, t, d, hu, ht, hprod, he⟩ := signedExponentSums_rep g hg fs z hfs hz
  let T := f * t
  let a := d * k
  have hT : 0 < T := Nat.mul_pos hf ht
  have hA : 4 * a * u * T = p * s + 1 := by
    rw [Nat.mul_comm p s, hk, ← hprod]
    dsimp [a, T]
    ring
  have ha : 0 < a := Nat.pos_of_ne_zero (fun e => by simp [e] at hA)
  have hC : ((u + T : ℕ) : ZMod s) = 0 := by
    dsimp only [T]
    rw [Nat.cast_add, Nat.cast_mul, hfz, he]
    ring
  obtain ⟨v, hv⟩ := (ZMod.natCast_zmod_eq_zero_iff_dvd _ _).mp hC
  have hv0 : 0 < v := Nat.pos_of_ne_zero (fun e => by simp [e, hu.ne'] at hv)
  exact ⟨a, u, v, T, ha, hu, hv0, hT, hA, hv.symm⟩

/-- Signed-factor matching at any modulus with a chosen cyclic subgroup. -/
theorem ES_of_signedExponentSums {p s q f : ℕ} [NeZero q]
    (hp : p.Prime) (hp4 : p % 4 = 1) (g : ZMod s) (hg : g ^ q = 1)
    {z : ZMod q} {fs : List (ℕ × ZMod q)}
    (hf : 0 < f) (hfz : (f : ZMod s) = -(g ^ z.val))
    (hfs : ∀ w ∈ fs, 0 < w.1 ∧ (w.1 : ZMod s) = g ^ w.2.val)
    (hz : z ∈ signedExponentSums fs) (hd : 4 * f * (fs.map Prod.fst).prod ∣ s * p + 1) : ES p := by
  obtain ⟨a, u, v, T, ha, hu, hv0, hT, hA, hv⟩ :=
    weighted_pair_of_signedExponentSums g hg hf hfz hfs hz hd
  refine (ES_iff_factor_template hp hp4).mpr ⟨a, u, v, T, ha, hu, hv0, hT, Or.inr ?_⟩
  rw [hA, Nat.add_sub_cancel]
  calc
    p * s * v = p * (u + T) := by rw [← hv]; ring
    _ = p * (T + u) := by rw [add_comm]

/-- The input supplies the modulus, subgroup generator, and factorization. -/
def SignedFactorModulatorWitness (p : ℕ) : Prop :=
  ∃ s q f : ℕ, ∃ g : ZMod s, ∃ z : ZMod q, ∃ fs : List (ℕ × ZMod q),
    1 < q ∧ g ^ q = 1 ∧ 0 < f ∧ (f : ZMod s) = -(g ^ z.val) ∧
    (∀ w ∈ fs, 0 < w.1 ∧ (w.1 : ZMod s) = g ^ w.2.val) ∧
    z ∈ signedExponentSums fs ∧ 4 * f * (fs.map Prod.fst).prod ∣ s * p + 1

theorem ES_of_signedFactorModulatorWitness {p : ℕ} (hp : p.Prime) (hp4 : p % 4 = 1)
    (h : SignedFactorModulatorWitness p) : ES p := by
  obtain ⟨s, q, f, g, z, fs, hq, hg, hf, hfz, hfs, hz, hd⟩ := h
  letI : NeZero q := ⟨by omega⟩
  exact ES_of_signedExponentSums hp hp4 g hg hf hfz hfs hz hd

/-- If the generator and the factor list are unrestricted, a known
weighted pair already supplies a signed witness with a singleton list. -/
theorem signedFactorModulatorWitness_of_weighted_pair {p s a u v t : ℕ}
    (hs : 0 < s) (hu : 0 < u) (ht : 0 < t)
    (hA : 4 * a * u * t = p * s + 1) (hS : s * v = u + t) :
    SignedFactorModulatorWitness p := by
  letI : NeZero s := ⟨hs.ne'⟩
  have h : (u : ZMod s) * (4 * (a : ZMod s) * t) = 1 := by
    have hc := congrArg (fun n : ℕ => (n : ZMod s)) hA
    push_cast at hc
    rw [ZMod.natCast_self, mul_zero, zero_add] at hc
    linear_combination hc
  obtain ⟨w, hw⟩ := isUnit_of_mul_eq_one _ _ h
  let q := 2 * Fintype.card (ZMod s)ˣ
  have hq : 1 < q := by
    have hp : 0 < Fintype.card (ZMod s)ˣ := Fintype.card_pos_iff.mpr ⟨w⟩
    dsimp [q]
    omega
  have hg : (u : ZMod s) ^ q = 1 := by
    have huPow : w ^ Fintype.card (ZMod s)ˣ = 1 := pow_card_eq_one
    have hW : (w : ZMod s) ^ Fintype.card (ZMod s)ˣ = 1 := by
      simpa only [Units.val_pow_eq_pow_val, Units.val_one] using
        congrArg (fun x : (ZMod s)ˣ => (x : ZMod s)) huPow
    dsimp [q]
    rw [← hw, mul_comm, pow_mul, hW, one_pow]
  have hsum : (t : ZMod s) = -(u : ZMod s) := by
    have hc := congrArg (fun n : ℕ => (n : ZMod s)) hS
    push_cast at hc
    rw [ZMod.natCast_self, zero_mul] at hc
    linear_combination -hc
  have hv1 : (1 : ZMod q).val = 1 := ZMod.val_one'' (by omega)
  refine ⟨s, q, t, (u : ZMod s), (1 : ZMod q), [(u, 1)], hq, hg, ht, ?_, ?_, ?_, ?_⟩
  · simpa only [hv1, pow_one] using hsum
  · intro x hx
    obtain rfl := List.mem_singleton.mp hx
    exact ⟨hu, by simp [hv1]⟩
  · exact Finset.mem_add.mpr ⟨1, by simp, 0, by simp [signedExponentSums], by simp⟩
  · exact ⟨a, by rw [mul_comm s p, ← hA]; simp only [List.map_cons, List.map_nil, List.prod_cons,
      List.prod_nil, mul_one]; ring⟩

/-- With no restrictions on its parameters, the signed predicate is
exactly the weighted modulator branch, not a proper subfamily. -/
theorem signedFactorModulatorWitness_iff_weighted_pair {p : ℕ} :
    SignedFactorModulatorWitness p ↔
      ∃ s a u v t : ℕ, 0 < s ∧ 0 < a ∧ 0 < u ∧ 0 < v ∧ 0 < t ∧
        4 * a * u * t = p * s + 1 ∧ s * v = u + t := by
  constructor
  · rintro ⟨s, q, f, g, z, fs, hq, hg, hf, hfz, hfs, hz, hd⟩
    letI : NeZero q := ⟨by omega⟩
    obtain ⟨a, u, v, t, ha, hu, hv, ht, hA, hS⟩ :=
      weighted_pair_of_signedExponentSums g hg hf hfz hfs hz hd
    have hs : 0 < s := Nat.pos_of_ne_zero (fun e => by
      rw [e, zero_mul] at hS
      omega)
    exact ⟨s, a, u, v, t, hs, ha, hu, hv, ht, hA, hS⟩
  · rintro ⟨s, a, u, v, t, hs, _, hu, _, ht, hA, hS⟩
    exact signedFactorModulatorWitness_of_weighted_pair hs hu ht hA hS

theorem ES_iff_ED2_or_signedFactorModulatorWitness {p : ℕ} (hp : p.Prime) (hp4 : p % 4 = 1) :
    ES p ↔ ED2Witness p ∨ SignedFactorModulatorWitness p := by
  constructor
  · intro h
    obtain ⟨a, u, v, t, ha, hu, hv, ht, h | h⟩ := (ES_iff_factor_template hp hp4).mp h
    · let q := 4 * a * u * t - 1
      have he : 4 * a * u * t = q + 1 := by
        have := template_denominator_gt ha hu ht
        dsimp [q]
        omega
      have hqt : q.Coprime t :=
        (Nat.coprime_add_self_right.mpr (Nat.coprime_one_right q)).of_dvd_right
          (by rw [add_comm, ← he]; exact Nat.dvd_mul_left t _)
      have hsum : t * (p + 4 * a * u ^ 2) = (p * t + u) + q * u := by
        calc
          _ = p * t + (4 * a * u * t) * u := by ring
          _ = _ := by rw [he]; ring
      have hd : q ∣ p + 4 * a * u ^ 2 := hqt.dvd_of_dvd_mul_left
        (by rw [hsum]; exact Nat.dvd_add ⟨v, h.symm⟩ (Nat.dvd_mul_right q u))
      exact Or.inl ⟨a, u, t, ha, hu, ht, hd⟩
    · obtain ⟨s, hs⟩ := weighted_template_prime_dvd hp ha hu ht h
      have hpos : 0 < 4 * a * u * t := by positivity
      have hA : 4 * a * u * t = p * s + 1 := by omega
      have hS : s * v = u + t := by
        apply Nat.eq_of_mul_eq_mul_left hp.pos
        rw [← mul_assoc, ← hs, h, add_comm u t]
      have hs0 : 0 < s := Nat.pos_of_ne_zero (fun e => by
        rw [e, zero_mul] at hS
        omega)
      exact Or.inr (signedFactorModulatorWitness_of_weighted_pair hs0 hu ht hA hS)
  · rintro (h | h)
    · exact ES_of_ED2Witness hp.pos h
    · exact ES_of_signedFactorModulatorWitness hp hp4 h

private def pow23 (z : ZMod 11) : ZMod 23 := 2 ^ z.val

private theorem pow23_add : ∀ x y, pow23 (x + y) = pow23 x * pow23 y := by decide
private theorem pow23_zero : pow23 0 = 1 := by decide

private def signedSums23 : List (ℕ × ZMod 11) → Finset (ZMod 11)
  | [] => {0}
  | q :: qs => ({0, q.2, -q.2} : Finset (ZMod 11)) + signedSums23 qs

private theorem signedSums23_zero (qs : List (ℕ × ZMod 11)) : 0 ∈ signedSums23 qs := by
  induction qs with
  | nil => simp [signedSums23]
  | cons q qs ih =>
    exact Finset.mem_add.mpr ⟨0, by simp, 0, ih, by simp⟩

private theorem signedSums23_card (qs : List (ℕ × ZMod 11))
    (h : ∀ q ∈ qs, q.2 ≠ 0) : min 11 (2 * qs.length + 1) ≤ (signedSums23 qs).card := by
  induction qs with
  | nil => decide
  | cons q qs ih =>
    have hq := h q List.mem_cons_self
    have hi := ih (fun w hw => h w (List.mem_cons_of_mem q hw))
    have hne : ∀ x : ZMod 11, x ≠ 0 → x ≠ -x := by decide
    let F : Finset (ZMod 11) := {0, q.2, -q.2}
    have hc : F.card = 3 := by
      simp [F, Finset.card_insert_of_not_mem, hq, hne q.2 hq, Ne.symm hq]
    have hb := ZMod.cauchy_davenport (show Nat.Prime 11 by decide)
      (s := F) (t := signedSums23 qs) ⟨0, by simp [F]⟩ ⟨0, signedSums23_zero qs⟩
    rw [hc] at hb
    change _ ≤ (signedSums23 (q :: qs)).card at hb
    simp only [List.length_cons]
    omega

private theorem signedSums23_rep (qs : List (ℕ × ZMod 11)) (z : ZMod 11)
    (h : ∀ q ∈ qs, 0 < q.1 ∧ (q.1 : ZMod 23) = pow23 q.2)
    (hz : z ∈ signedSums23 qs) : ∃ u t d : ℕ, 0 < u ∧ 0 < t ∧
      u * t * d = (qs.map Prod.fst).prod ∧ (u : ZMod 23) = pow23 z * (t : ZMod 23) := by
  induction qs generalizing z with
  | nil =>
    have e : z = 0 := by simpa [signedSums23] using hz
    exact ⟨1, 1, 1, by decide, by decide, rfl, by rw [e, pow23_zero]; simp⟩
  | cons q qs ih =>
    obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_add.mp hz
    obtain ⟨u, t, d, hu, ht, hprod, he⟩ := ih b (fun q hq => h q (List.mem_cons_of_mem _ hq)) hb
    have hq := h q List.mem_cons_self
    have ha' : a = 0 ∨ a = q.2 ∨ a = -q.2 := by simpa using ha
    rcases ha' with rfl | rfl | rfl
    · refine ⟨u, t, q.1 * d, hu, ht, ?_, by simpa using he⟩
      simp only [List.map_cons, List.prod_cons, ← hprod]
      ring
    · refine ⟨q.1 * u, t, d, Nat.mul_pos hq.1 hu, ht, ?_, ?_⟩
      · simp only [List.map_cons, List.prod_cons, ← hprod]; ring
      · rw [Nat.cast_mul, hq.2, he, pow23_add]; ring
    · refine ⟨u, q.1 * t, d, hu, Nat.mul_pos hq.1 ht, ?_, ?_⟩
      · simp only [List.map_cons, List.prod_cons, ← hprod]; ring
      · have hh : pow23 (-q.2) * pow23 q.2 = 1 := by rw [← pow23_add, neg_add_cancel, pow23_zero]
        rw [Nat.cast_mul, hq.2, he, pow23_add]
        calc
          _ = (pow23 (-q.2) * pow23 q.2) * (pow23 b * (t : ZMod 23)) := by rw [hh, one_mul]
          _ = _ := by ring

private theorem signedSums23_five {qs : List (ℕ × ZMod 11)} (hlen : 5 ≤ qs.length)
    (h : ∀ q ∈ qs, q.2 ≠ 0) (z : ZMod 11) : z ∈ signedSums23 qs := by
  have hc := signedSums23_card qs h
  have hf : Fintype.card (ZMod 11) = 11 := ZMod.card 11
  have hall : signedSums23 qs = Finset.univ := Finset.eq_of_subset_of_card_le (Finset.subset_univ _) (by
    rw [Finset.card_univ, hf]; omega)
  simp [hall]

/-- One nonsquare factor and five nonidentity square factors of
`(23*p+1)/4`, with multiplicity. Each listed exponent records a residue. -/
def SignedFactors23 (p : ℕ) : Prop :=
  ∃ q : ℕ, ∃ z : ZMod 11, ∃ qs : List (ℕ × ZMod 11),
    0 < q ∧ (q : ZMod 23) = -(2 ^ z.val) ∧ 5 ≤ qs.length ∧
    (∀ w ∈ qs, 0 < w.1 ∧ w.2 ≠ 0 ∧ (w.1 : ZMod 23) = 2 ^ w.2.val) ∧
    4 * q * (qs.map Prod.fst).prod ∣ 23 * p + 1

private theorem es_of_signedSums23 {p q : ℕ} (hp : p.Prime) (hp4 : p % 4 = 1)
    {z : ZMod 11} {qs : List (ℕ × ZMod 11)} (hq : 0 < q) (hqz : (q : ZMod 23) = -pow23 z)
    (hqs : ∀ w ∈ qs, 0 < w.1 ∧ (w.1 : ZMod 23) = pow23 w.2)
    (hz : z ∈ signedSums23 qs) (hd : 4 * q * (qs.map Prod.fst).prod ∣ 23 * p + 1) : ES p := by
  obtain ⟨k, hk⟩ := hd
  obtain ⟨u, t, d, hu, ht, hprod, he⟩ := signedSums23_rep qs z hqs hz
  let T := q * t
  let a := d * k
  have hT : 0 < T := Nat.mul_pos hq ht
  have hA : 4 * a * u * T = p * 23 + 1 := by
    rw [Nat.mul_comm p 23, hk, ← hprod]
    dsimp [a, T]
    ring
  have ha : 0 < a := Nat.pos_of_ne_zero (fun e => by simp [e] at hA)
  have hC : ((u + T : ℕ) : ZMod 23) = 0 := by
    dsimp only [T]
    rw [Nat.cast_add, Nat.cast_mul, hqz, he]
    unfold pow23
    ring
  obtain ⟨v, hv⟩ := (ZMod.natCast_zmod_eq_zero_iff_dvd _ _).mp hC
  have hv0 : 0 < v := Nat.pos_of_ne_zero (fun e => by simp [e, hu.ne'] at hv)
  refine (ES_iff_factor_template hp hp4).mpr ⟨a, u, v, T, ha, hu, hv0, hT, Or.inr ?_⟩
  rw [hA, Nat.add_sub_cancel]
  calc
    p * 23 * v = p * (u + T) := by rw [hv]; ring
    _ = p * (T + u) := by rw [add_comm]

/-- Signed products need not individually contain the old target divisor:
Cauchy–Davenport makes their ratios cover the square subgroup. -/
theorem ES_of_signedFactors23 {p : ℕ} (hp : p.Prime) (hp4 : p % 4 = 1)
    (h : SignedFactors23 p) : ES p := by
  obtain ⟨q, z, qs, hq, hqz, hlen, hqs, hd⟩ := h
  exact es_of_signedSums23 hp hp4 hq hqz
    (fun w hw => ⟨(hqs w hw).1, (hqs w hw).2.2⟩)
    (signedSums23_five hlen (fun w hw => (hqs w hw).2.1) z) hd

/-- After removing the forced factors `2` and `3`, either a single
nonresidue already matches, or one additional nonidentity square factor
allows every nonresidue to match. -/
def BaseSignedFactors23 (p : ℕ) : Prop :=
  ∃ q : ℕ, ∃ z : ZMod 11, 0 < q ∧ (q : ZMod 23) = -(2 ^ z.val) ∧
    ((z ≠ 5 ∧ z ≠ 6 ∧ 24 * q ∣ 23 * p + 1) ∨
      ∃ b : ℕ, ∃ w : ZMod 11, 0 < b ∧ w ≠ 0 ∧ (b : ZMod 23) = 2 ^ w.val ∧
        24 * q * b ∣ 23 * p + 1)

private theorem signedSums23_two_three :
    ∀ z : ZMod 11, z ≠ 5 → z ≠ 6 → z ∈ signedSums23 [(2, 1), (3, 8)] := by decide

private theorem signedSums23_extend_two_three :
    ∀ w : ZMod 11, w ≠ 0 → ∀ z : ZMod 11,
      z ∈ ({0, w, -w} : Finset (ZMod 11)) + signedSums23 [(2, 1), (3, 8)] := by decide

theorem ES_of_baseSignedFactors23 {p : ℕ} (hp : p.Prime) (hp4 : p % 4 = 1)
    (h : BaseSignedFactors23 p) : ES p := by
  obtain ⟨q, z, hq, hqz, h⟩ := h
  rcases h with ⟨h5, h6, hd⟩ | ⟨b, w, hb, hw, hbw, hd⟩
  · apply es_of_signedSums23 (qs := [(2, 1), (3, 8)]) hp hp4 hq hqz
      (hz := signedSums23_two_three z h5 h6)
    · intro c hc
      simp at hc
      rcases hc with rfl | rfl <;> decide
    · simpa only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
        show (2 : ℕ) * 3 = 6 by decide, show ∀ q : ℕ, 4 * q * 6 = 24 * q by intro; ring] using hd
  · apply es_of_signedSums23 (qs := [(b, w), (2, 1), (3, 8)]) hp hp4 hq hqz
      (hz := signedSums23_extend_two_three w hw z)
    · intro c hc
      simp at hc
      rcases hc with rfl | rfl | rfl
      · exact ⟨hb, hbw⟩
      · decide
      · decide
    · change 4 * q * (b * (2 * (3 * 1))) ∣ 23 * p + 1
      rw [show 4 * q * (b * (2 * (3 * 1))) = 24 * q * b by ring]
      exact hd

/-- The eleven nonzero square residues, represented by their powers of 2. -/
def SquareResidue23 (x : ZMod 23) : Prop :=
  ∃ z : ZMod 11, x = 2 ^ z.val

private instance squareResidue23Decidable (x : ZMod 23) : Decidable (SquareResidue23 x) :=
  inferInstanceAs (Decidable (∃ z : ZMod 11, x = 2 ^ z.val))

/-- The two possible obstructions at modulator 23, after removing `2*3`. -/
def Modulator23Obstruction (m : ℕ) : Prop :=
  (∀ d : ℕ, d ∣ m → SquareResidue23 (d : ZMod 23)) ∨
    ∃ a b : ℕ, m = a * b ∧ (a : ZMod 23) = 5 ∧ (b : ZMod 23) = 14 ∧
      (∀ d : ℕ, d ∣ a → (d : ZMod 23) = 1 ∨ (d : ZMod 23) = 5) ∧
      (∀ d : ℕ, d ∣ b → (d : ZMod 23) = 1 ∨ (d : ZMod 23) = 14)

private theorem outside_squares23 :
    ∀ x : ZMod 23, x ≠ 0 → ¬ SquareResidue23 x → ∃ z : ZMod 11, x = -pow23 z := by decide

private theorem missing_square23_exponents :
    ∀ z : ZMod 11, z = 5 ∨ z = 6 → -pow23 z = 5 ∨ -pow23 z = 14 := by decide

private theorem opposite_bad_residue23 :
    ∀ x y : ZMod 23, (x = 5 ∨ x = 14) → x * y = 1 →
      (x = 5 ∧ y = 14) ∨ (x = 14 ∧ y = 5) := by decide

private theorem bad_residue23_nonsquare :
    ∀ x : ZMod 23, (x = 5 ∨ x = 14) → ¬ SquareResidue23 x := by decide

private theorem residue23_not_one_within_bad :
    ∀ x y : ZMod 23, (x = 5 ∨ x = 14) → (y = 5 ∨ y = 14) →
      x ≠ y → ∀ z : ZMod 23, x * z = y → SquareResidue23 z ∧ z ≠ 1 := by decide

theorem modulator23_obstruction_of_no_base {p m : ℕ} (hm : 24 * m = 23 * p + 1)
    (hno : ¬ BaseSignedFactors23 p) : Modulator23Obstruction m := by
  have hM : (m : ZMod 23) = 1 := by
    have he := congrArg (fun n : ℕ => (n : ZMod 23)) hm
    push_cast at he
    change (24 : ZMod 23) * (m : ZMod 23) = 23 * (p : ZMod 23) + 1 at he
    simpa only [show (24 : ZMod 23) = 1 by decide, show (23 : ZMod 23) = 0 by decide,
      one_mul, zero_mul, zero_add] using he
  have hm0 : 0 < m := by omega
  have hneg {d : ℕ} (hd : d ∣ m) (hn : ¬ SquareResidue23 (d : ZMod 23)) :
      (d : ZMod 23) = 5 ∨ (d : ZMod 23) = 14 := by
    have hd0 : (d : ZMod 23) ≠ 0 := by
      intro hz
      have h23 := ((ZMod.natCast_zmod_eq_zero_iff_dvd d 23).mp hz).trans hd
      have hz' := (ZMod.natCast_zmod_eq_zero_iff_dvd m 23).mpr h23
      rw [hM] at hz'
      exact (by decide : (1 : ZMod 23) ≠ 0) hz'
    obtain ⟨z, hz⟩ := outside_squares23 d hd0 hn
    have hzbad : z = 5 ∨ z = 6 := by
      apply Classical.byContradiction
      intro hb
      exact hno ⟨d, z, Nat.pos_of_dvd_of_pos hd hm0, hz, Or.inl
        ⟨fun h => hb (Or.inl h), fun h => hb (Or.inr h),
          hm ▸ Nat.mul_dvd_mul_left 24 hd⟩⟩
    rw [hz]
    exact missing_square23_exponents z hzbad
  have hone {q d : ℕ} (hd : q * d ∣ m) (hn : ¬ SquareResidue23 (q : ZMod 23))
      (hs : SquareResidue23 (d : ZMod 23)) : (d : ZMod 23) = 1 := by
    obtain ⟨w, hw⟩ := hs
    apply Classical.byContradiction
    intro hne
    have hw0 : w ≠ 0 := fun h => hne (hw.trans (by rw [h]; decide))
    have hqD := (Nat.dvd_mul_right q d).trans hd
    have hdD := (Nat.dvd_mul_left d q).trans hd
    obtain ⟨z, hz⟩ := outside_squares23 q (by
      rcases hneg hqD hn with e | e <;> rw [e] <;> decide) hn
    exact hno ⟨q, z, Nat.pos_of_dvd_of_pos hqD hm0, hz, Or.inr
      ⟨d, w, Nat.pos_of_dvd_of_pos hdD hm0, hw0, hw, by
        rw [mul_assoc, ← hm]
        exact Nat.mul_dvd_mul_left 24 hd⟩⟩
  by_cases hS : ∀ d : ℕ, d ∣ m → SquareResidue23 (d : ZMod 23)
  · exact Or.inl hS
  push_neg at hS
  obtain ⟨a, ha, haN⟩ := hS
  obtain ⟨b, hab⟩ := ha
  have hM' : (a : ZMod 23) * (b : ZMod 23) = 1 := by
    rw [← Nat.cast_mul, ← hab, hM]
  have hAB := opposite_bad_residue23 a b (hneg ⟨b, hab⟩ haN) hM'
  have hshape {u v : ℕ} (hprod : m = u * v)
      (hu : (u : ZMod 23) = 5 ∨ (u : ZMod 23) = 14)
      (hv : (v : ZMod 23) = 5 ∨ (v : ZMod 23) = 14) :
      ∀ d : ℕ, d ∣ u → (d : ZMod 23) = 1 ∨ (d : ZMod 23) = (u : ZMod 23) := by
    intro d hd
    have haux {k : ℕ} (hk : k ∣ u) (hs : SquareResidue23 (k : ZMod 23)) :
        (k : ZMod 23) = 1 := by
      apply hone (q := v) _ (bad_residue23_nonsquare _ hv) hs
      rw [hprod, mul_comm u v]
      exact Nat.mul_dvd_mul_left _ hk
    by_cases hDS : SquareResidue23 (d : ZMod 23)
    · exact Or.inl (haux hd hDS)
    right
    apply Classical.byContradiction
    intro h
    obtain ⟨k, hk⟩ := hd
    have hkm : (d : ZMod 23) * (k : ZMod 23) = (u : ZMod 23) := by
      rw [← Nat.cast_mul, ← hk]
    have hdM : d ∣ m := (show d ∣ u from ⟨k, hk⟩).trans
      (hprod.symm ▸ Nat.dvd_mul_right u v)
    obtain ⟨hs, hn⟩ := residue23_not_one_within_bad d u (hneg hdM hDS) hu h k hkm
    exact hn (haux ⟨d, hk.trans (mul_comm d k)⟩ hs)
  apply Or.inr
  rcases hAB with ⟨ha5, hb14⟩ | ⟨ha14, hb5⟩
  · exact ⟨a, b, hab, ha5, hb14,
      fun d hd => by simpa [ha5] using hshape hab (Or.inl ha5) (Or.inr hb14) d hd,
      fun d hd => by simpa [hb14] using hshape (hab.trans (mul_comm a b)) (Or.inr hb14) (Or.inl ha5) d hd⟩
  · exact ⟨b, a, hab.trans (mul_comm a b), hb5, ha14,
      fun d hd => by simpa [hb5] using hshape (hab.trans (mul_comm a b)) (Or.inl hb5) (Or.inr ha14) d hd,
      fun d hd => by simpa [ha14] using hshape hab (Or.inr ha14) (Or.inl hb5) d hd⟩

private theorem square23_mul {x y : ZMod 23}
    (hx : SquareResidue23 x) (hy : SquareResidue23 y) : SquareResidue23 (x * y) := by
  obtain ⟨a, rfl⟩ := hx
  obtain ⟨b, rfl⟩ := hy
  exact ⟨a + b, (pow23_add a b).symm⟩

private theorem square23_no_opposite :
    ∀ x y : ZMod 23, SquareResidue23 x → SquareResidue23 y → x + y ≠ 0 := by decide

private def Bad23DivisorResidue (x : ZMod 23) : Prop :=
  ∃ i : Fin 7, i.val ∣ 6 ∧ ∃ a b : Bool,
    x = (i.val : ZMod 23) * (if a then 5 else 1) * (if b then 14 else 1)

private instance (x : ZMod 23) : Decidable (Bad23DivisorResidue x) :=
  inferInstanceAs (Decidable (∃ i : Fin 7, i.val ∣ 6 ∧ ∃ a b : Bool,
    x = (i.val : ZMod 23) * (if a then 5 else 1) * (if b then 14 else 1)))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem bad23DivisorResidue_no_opposite :
    ∀ x y : ZMod 23, Bad23DivisorResidue x → Bad23DivisorResidue y → x + y ≠ 0 := by decide

/-- In either obstruction, even two arbitrary divisors of `6*m` cannot
have opposite residues. No disjointness assumption is required. -/
theorem modulator23_obstruction_no_pair {m u t : ℕ} (h : Modulator23Obstruction m)
    (hu : u ∣ 6 * m) (ht : t ∣ 6 * m) : ¬ 23 ∣ u + t := by
  have hsq6 (i : ℕ) (hi : i ∣ 6) : SquareResidue23 (i : ZMod 23) := by
    have := Nat.le_of_dvd (by decide : 0 < 6) hi
    interval_cases i <;> first | decide | (norm_num at hi)
  intro hsum
  have hz := (ZMod.natCast_zmod_eq_zero_iff_dvd (u + t) 23).mpr hsum
  rw [Nat.cast_add] at hz
  rcases h with h | ⟨a, b, hprod, _, _, ha, hb⟩
  · have hS {d : ℕ} (hd : d ∣ 6 * m) : SquareResidue23 (d : ZMod 23) := by
      obtain ⟨i, j, hi, hj, rfl⟩ := exists_dvd_and_dvd_of_dvd_mul hd
      rw [Nat.cast_mul]
      exact square23_mul (hsq6 i hi) (h j hj)
    exact square23_no_opposite u t (hS hu) (hS ht) hz
  · have hB {d : ℕ} (hd : d ∣ 6 * m) : Bad23DivisorResidue (d : ZMod 23) := by
      rw [hprod] at hd
      obtain ⟨i, j, hi, hj, rfl⟩ := exists_dvd_and_dvd_of_dvd_mul hd
      obtain ⟨k, l, hk, hl, rfl⟩ := exists_dvd_and_dvd_of_dvd_mul hj
      have hi7 : i < 7 := (Nat.le_of_dvd (by decide : 0 < 6) hi).trans_lt (by decide)
      refine ⟨⟨i, hi7⟩, hi, ?_⟩
      rcases ha k hk with hK | hK <;> rcases hb l hl with hL | hL
      · exact ⟨false, false, by simp [Nat.cast_mul, hK, hL, mul_assoc]⟩
      · exact ⟨false, true, by simp [Nat.cast_mul, hK, hL, mul_assoc]⟩
      · exact ⟨true, false, by simp [Nat.cast_mul, hK, hL, mul_assoc]⟩
      · exact ⟨true, true, by simp [Nat.cast_mul, hK, hL, mul_assoc]⟩
    exact bad23DivisorResidue_no_opposite u t (hB hu) (hB ht) hz

private theorem modulator23_pair_of_base {p m : ℕ} (hm : 24 * m = 23 * p + 1)
    (hBase : BaseSignedFactors23 p) : ∃ u t : ℕ, u * t ∣ 6 * m ∧ 23 ∣ u + t := by
  apply Classical.byContradiction
  intro hn
  obtain ⟨q, z, _, hqz, h⟩ := hBase
  suffices False by contradiction
  · have hpair {qs : List (ℕ × ZMod 11)}
        (hqs : ∀ w ∈ qs, 0 < w.1 ∧ (w.1 : ZMod 23) = pow23 w.2)
        (hz : z ∈ signedSums23 qs)
        (hd : 4 * q * (qs.map Prod.fst).prod ∣ 23 * p + 1) : False := by
      obtain ⟨u, t, d, _, _, hprod, he⟩ := signedSums23_rep qs z hqs hz
      apply hn
      refine ⟨u, q * t, ?_, (ZMod.natCast_zmod_eq_zero_iff_dvd _ _).mp ?_⟩
      · apply Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 4)
        have hd' : 4 * q * (qs.map Prod.fst).prod ∣ 4 * (6 * m) := by
          rwa [show 4 * (6 * m) = 24 * m by ring, hm]
        exact (show 4 * (u * (q * t)) ∣ 4 * q * (qs.map Prod.fst).prod from
          ⟨d, by rw [← hprod]; ring⟩).trans hd'
      · rw [Nat.cast_add, Nat.cast_mul, he, hqz]
        unfold pow23
        ring
    rcases h with ⟨h5, h6, hd⟩ | ⟨b, w, hb, hw, hbw, hd⟩
    · apply hpair (qs := [(2, 1), (3, 8)]) (hz := signedSums23_two_three z h5 h6)
      · intro c hc
        simp at hc
        rcases hc with rfl | rfl <;> decide
      · change 4 * q * 6 ∣ 23 * p + 1
        rwa [show 4 * q * 6 = 24 * q by ring]
    · apply hpair (qs := [(b, w), (2, 1), (3, 8)]) (hz := signedSums23_extend_two_three w hw z)
      · intro c hc
        simp at hc
        rcases hc with rfl | rfl | rfl
        · exact ⟨hb, hbw⟩
        · decide
        · decide
      · change 4 * q * (b * (2 * (3 * 1))) ∣ 23 * p + 1
        rwa [show 4 * q * (b * (2 * (3 * 1))) = 24 * q * b by ring]

/-- Classify exactly when the modulator-23 factor-pair route fails. -/
theorem modulator23_no_pair_iff_obstruction {p m : ℕ} (hm : 24 * m = 23 * p + 1) :
    (¬ ∃ u t : ℕ, u * t ∣ 6 * m ∧ 23 ∣ u + t) ↔ Modulator23Obstruction m := by
  constructor
  · intro hn
    exact modulator23_obstruction_of_no_base hm (fun h => hn (modulator23_pair_of_base hm h))
  · intro h
    rintro ⟨u, t, hd, hs⟩
    exact modulator23_obstruction_no_pair h
      ((Nat.dvd_mul_right u t).trans hd) ((Nat.dvd_mul_left t u).trans hd) hs

private def pow11 (z : ZMod 5) : ZMod 11 := 3 ^ z.val

/-- A nonsquare factor matches the forced factor 3, either on its own or
with one more square factor of the remaining quotient. -/
def BaseSignedFactors11 (m : ℕ) : Prop :=
  ∃ q : ℕ, ∃ z : ZMod 5, 0 < q ∧ (q : ZMod 11) = -pow11 z ∧
    ((z ≠ 2 ∧ z ≠ 3 ∧ q ∣ m) ∨
      ∃ b : ℕ, ∃ w : ZMod 5, 0 < b ∧ w ≠ 0 ∧ (b : ZMod 11) = pow11 w ∧ q*b ∣ m)

private theorem signedSums11_one : ∀ z : ZMod 5, z ≠ 2 → z ≠ 3 →
    z ∈ signedExponentSums [(3, 1)] := by decide

private theorem signedSums11_two : ∀ w : ZMod 5, w ≠ 0 → ∀ z : ZMod 5,
    z ∈ signedExponentSums [(3, 1), (1, w)] := by decide

private theorem modulator11_pair_of_base {p m : ℕ} (hm : 12*m = 11*p+1)
    (h : BaseSignedFactors11 m) : ∃ a u t v : ℕ, 0 < a ∧ 0 < u ∧ 0 < t ∧ 0 < v ∧
      4*a*u*t = 11*p+1 ∧ 11*v = u+t := by
  obtain ⟨q, z, hq, hqz, h | h⟩ := h
  · obtain ⟨h2, h3, hqD⟩ := h
    obtain ⟨a, u, v, t, ha, hu, hv, ht, hA, hS⟩ :=
      weighted_pair_of_signedExponentSums (s := 11) (p := p) (q := 5) (f := q)
        (3 : ZMod 11) (by decide) (fs := [(3, 1)]) hq hqz
        (by intro c hc; obtain rfl := List.mem_singleton.mp hc; decide)
        (signedSums11_one z h2 h3) (by
          rw [← hm]; change 4*q*(3*1) ∣ 12*m
          rw [show 4*q*(3*1) = 12*q by ring]
          exact Nat.mul_dvd_mul_left 12 hqD)
    exact ⟨a, u, t, v, ha, hu, ht, hv, by simpa only [mul_comm p 11] using hA, hS⟩
  · obtain ⟨b, w, hb, hw, hbw, hqbD⟩ := h
    have hz : z ∈ signedExponentSums [(3, 1), (b, w)] := by
      simpa only [signedExponentSums] using signedSums11_two w hw z
    obtain ⟨a, u, v, t, ha, hu, hv, ht, hA, hS⟩ :=
      weighted_pair_of_signedExponentSums (s := 11) (p := p) (q := 5) (f := q)
        (3 : ZMod 11) (by decide) (fs := [(3, 1), (b, w)]) hq hqz
        (by
          intro c hc
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
          rcases hc with rfl | rfl
          · decide
          · exact ⟨hb, hbw⟩) hz (by
          rw [← hm]; change 4*q*(3*(b*1)) ∣ 12*m
          rw [show 4*q*(3*(b*1)) = 12*(q*b) by ring]
          exact Nat.mul_dvd_mul_left 12 hqbD)
    exact ⟨a, u, t, v, ha, hu, ht, hv, by simpa only [mul_comm p 11] using hA, hS⟩

theorem ES_of_baseSignedFactors11 {p m : ℕ} (hp : p.Prime) (hp4 : p % 4 = 1)
    (hm : 12*m = 11*p+1) (h : BaseSignedFactors11 m) : ES p := by
  obtain ⟨a, u, t, v, _, hu, ht, _, hA, hS⟩ := modulator11_pair_of_base hm h
  exact ES_of_signedFactorModulatorWitness hp hp4
    (signedFactorModulatorWitness_of_weighted_pair (a := a) (by decide : 0 < 11) hu ht
      (by simpa only [mul_comm 11 p] using hA) hS)

/-- The five nonzero square residues, represented by their powers of 3. -/
def SquareResidue11 (x : ZMod 11) : Prop :=
  ∃ z : ZMod 5, x = 3 ^ z.val

private instance squareResidue11Decidable (x : ZMod 11) : Decidable (SquareResidue11 x) :=
  inferInstanceAs (Decidable (∃ z : ZMod 5, x = 3 ^ z.val))

/-- The two possible obstructions at modulator 11, after removing the forced factor `3`. -/
def Modulator11Obstruction (m : ℕ) : Prop :=
  (∀ d : ℕ, d ∣ m → SquareResidue11 (d : ZMod 11)) ∨
    ∃ a b : ℕ, m = a * b ∧ (a : ZMod 11) = 2 ∧ (b : ZMod 11) = 6 ∧
      (∀ d : ℕ, d ∣ a → (d : ZMod 11) = 1 ∨ (d : ZMod 11) = 2) ∧
      (∀ d : ℕ, d ∣ b → (d : ZMod 11) = 1 ∨ (d : ZMod 11) = 6)

private theorem outside_squares11 :
    ∀ x : ZMod 11, x ≠ 0 → ¬ SquareResidue11 x → ∃ z : ZMod 5, x = -pow11 z := by decide

private theorem missing_square11_exponents :
    ∀ z : ZMod 5, z = 2 ∨ z = 3 → -pow11 z = 2 ∨ -pow11 z = 6 := by decide

private theorem opposite_bad_residue11 :
    ∀ x y : ZMod 11, (x = 2 ∨ x = 6) → x * y = 1 →
      (x = 2 ∧ y = 6) ∨ (x = 6 ∧ y = 2) := by decide

private theorem bad_residue11_nonsquare :
    ∀ x : ZMod 11, (x = 2 ∨ x = 6) → ¬ SquareResidue11 x := by decide

private theorem residue11_not_one_within_bad :
    ∀ x y : ZMod 11, (x = 2 ∨ x = 6) → (y = 2 ∨ y = 6) →
      x ≠ y → ∀ z : ZMod 11, x * z = y → SquareResidue11 z ∧ z ≠ 1 := by decide

theorem modulator11_obstruction_of_no_base {p m : ℕ} (hm : 12 * m = 11 * p + 1)
    (hno : ¬ BaseSignedFactors11 m) : Modulator11Obstruction m := by
  have hM : (m : ZMod 11) = 1 := by
    have he := congrArg (fun n : ℕ => (n : ZMod 11)) hm
    push_cast at he
    change (12 : ZMod 11) * (m : ZMod 11) = 11 * (p : ZMod 11) + 1 at he
    simpa only [show (12 : ZMod 11) = 1 by decide, show (11 : ZMod 11) = 0 by decide,
      one_mul, zero_mul, zero_add] using he
  have hm0 : 0 < m := by omega
  have hneg {d : ℕ} (hd : d ∣ m) (hn : ¬ SquareResidue11 (d : ZMod 11)) :
      (d : ZMod 11) = 2 ∨ (d : ZMod 11) = 6 := by
    have hd0 : (d : ZMod 11) ≠ 0 := by
      intro hz
      have h11 := ((ZMod.natCast_zmod_eq_zero_iff_dvd d 11).mp hz).trans hd
      have hz' := (ZMod.natCast_zmod_eq_zero_iff_dvd m 11).mpr h11
      rw [hM] at hz'
      exact (by decide : (1 : ZMod 11) ≠ 0) hz'
    obtain ⟨z, hz⟩ := outside_squares11 d hd0 hn
    have hzbad : z = 2 ∨ z = 3 := by
      apply Classical.byContradiction
      intro hb
      exact hno ⟨d, z, Nat.pos_of_dvd_of_pos hd hm0, hz, Or.inl
        ⟨fun h => hb (Or.inl h), fun h => hb (Or.inr h),
          hd⟩⟩
    rw [hz]
    exact missing_square11_exponents z hzbad
  have hone {q d : ℕ} (hd : q * d ∣ m) (hn : ¬ SquareResidue11 (q : ZMod 11))
      (hs : SquareResidue11 (d : ZMod 11)) : (d : ZMod 11) = 1 := by
    obtain ⟨w, hw⟩ := hs
    apply Classical.byContradiction
    intro hne
    have hw0 : w ≠ 0 := fun h => hne (hw.trans (by rw [h]; decide))
    have hqD := (Nat.dvd_mul_right q d).trans hd
    have hdD := (Nat.dvd_mul_left d q).trans hd
    obtain ⟨z, hz⟩ := outside_squares11 q (by
      rcases hneg hqD hn with e | e <;> rw [e] <;> decide) hn
    exact hno ⟨q, z, Nat.pos_of_dvd_of_pos hqD hm0, hz, Or.inr
      ⟨d, w, Nat.pos_of_dvd_of_pos hdD hm0, hw0, hw, hd⟩⟩
  by_cases hS : ∀ d : ℕ, d ∣ m → SquareResidue11 (d : ZMod 11)
  · exact Or.inl hS
  push_neg at hS
  obtain ⟨a, ha, haN⟩ := hS
  obtain ⟨b, hab⟩ := ha
  have hM' : (a : ZMod 11) * (b : ZMod 11) = 1 := by
    rw [← Nat.cast_mul, ← hab, hM]
  have hAB := opposite_bad_residue11 a b (hneg ⟨b, hab⟩ haN) hM'
  have hshape {u v : ℕ} (hprod : m = u * v)
      (hu : (u : ZMod 11) = 2 ∨ (u : ZMod 11) = 6)
      (hv : (v : ZMod 11) = 2 ∨ (v : ZMod 11) = 6) :
      ∀ d : ℕ, d ∣ u → (d : ZMod 11) = 1 ∨ (d : ZMod 11) = (u : ZMod 11) := by
    intro d hd
    have haux {k : ℕ} (hk : k ∣ u) (hs : SquareResidue11 (k : ZMod 11)) :
        (k : ZMod 11) = 1 := by
      apply hone (q := v) _ (bad_residue11_nonsquare _ hv) hs
      rw [hprod, mul_comm u v]
      exact Nat.mul_dvd_mul_left _ hk
    by_cases hDS : SquareResidue11 (d : ZMod 11)
    · exact Or.inl (haux hd hDS)
    right
    apply Classical.byContradiction
    intro h
    obtain ⟨k, hk⟩ := hd
    have hkm : (d : ZMod 11) * (k : ZMod 11) = (u : ZMod 11) := by
      rw [← Nat.cast_mul, ← hk]
    have hdM : d ∣ m := (show d ∣ u from ⟨k, hk⟩).trans
      (hprod.symm ▸ Nat.dvd_mul_right u v)
    obtain ⟨hs, hn⟩ := residue11_not_one_within_bad d u (hneg hdM hDS) hu h k hkm
    exact hn (haux ⟨d, hk.trans (mul_comm d k)⟩ hs)
  apply Or.inr
  rcases hAB with ⟨ha5, hb14⟩ | ⟨ha14, hb5⟩
  · exact ⟨a, b, hab, ha5, hb14,
      fun d hd => by simpa [ha5] using hshape hab (Or.inl ha5) (Or.inr hb14) d hd,
      fun d hd => by simpa [hb14] using hshape (hab.trans (mul_comm a b)) (Or.inr hb14) (Or.inl ha5) d hd⟩
  · exact ⟨b, a, hab.trans (mul_comm a b), hb5, ha14,
      fun d hd => by simpa [hb5] using hshape (hab.trans (mul_comm a b)) (Or.inl hb5) (Or.inr ha14) d hd,
      fun d hd => by simpa [ha14] using hshape hab (Or.inr ha14) (Or.inl hb5) d hd⟩

private theorem pow11_add : ∀ x y, pow11 (x + y) = pow11 x * pow11 y := by decide

private theorem square11_mul {x y : ZMod 11}
    (hx : SquareResidue11 x) (hy : SquareResidue11 y) : SquareResidue11 (x * y) := by
  obtain ⟨a, rfl⟩ := hx
  obtain ⟨b, rfl⟩ := hy
  exact ⟨a + b, (pow11_add a b).symm⟩

private theorem square11_no_opposite :
    ∀ x y : ZMod 11, SquareResidue11 x → SquareResidue11 y → x + y ≠ 0 := by decide

private def Bad11DivisorResidue (x : ZMod 11) : Prop :=
  ∃ i : Fin 4, i.val ∣ 3 ∧ ∃ a b : Bool,
    x = (i.val : ZMod 11) * (if a then 2 else 1) * (if b then 6 else 1)

private instance (x : ZMod 11) : Decidable (Bad11DivisorResidue x) :=
  inferInstanceAs (Decidable (∃ i : Fin 4, i.val ∣ 3 ∧ ∃ a b : Bool,
    x = (i.val : ZMod 11) * (if a then 2 else 1) * (if b then 6 else 1)))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem bad11DivisorResidue_no_opposite :
    ∀ x y : ZMod 11, Bad11DivisorResidue x → Bad11DivisorResidue y → x + y ≠ 0 := by decide

/-- In either obstruction, even two arbitrary divisors of `3*m` cannot
have opposite residues. No disjointness assumption is required. -/
theorem modulator11_obstruction_no_pair {m u t : ℕ} (h : Modulator11Obstruction m)
    (hu : u ∣ 3 * m) (ht : t ∣ 3 * m) : ¬ 11 ∣ u + t := by
  have hsq6 (i : ℕ) (hi : i ∣ 3) : SquareResidue11 (i : ZMod 11) := by
    have := Nat.le_of_dvd (by decide : 0 < 3) hi
    interval_cases i <;> first | decide | (norm_num at hi)
  intro hsum
  have hz := (ZMod.natCast_zmod_eq_zero_iff_dvd (u + t) 11).mpr hsum
  rw [Nat.cast_add] at hz
  rcases h with h | ⟨a, b, hprod, _, _, ha, hb⟩
  · have hS {d : ℕ} (hd : d ∣ 3 * m) : SquareResidue11 (d : ZMod 11) := by
      obtain ⟨i, j, hi, hj, rfl⟩ := exists_dvd_and_dvd_of_dvd_mul hd
      rw [Nat.cast_mul]
      exact square11_mul (hsq6 i hi) (h j hj)
    exact square11_no_opposite u t (hS hu) (hS ht) hz
  · have hB {d : ℕ} (hd : d ∣ 3 * m) : Bad11DivisorResidue (d : ZMod 11) := by
      rw [hprod] at hd
      obtain ⟨i, j, hi, hj, rfl⟩ := exists_dvd_and_dvd_of_dvd_mul hd
      obtain ⟨k, l, hk, hl, rfl⟩ := exists_dvd_and_dvd_of_dvd_mul hj
      have hi7 : i < 4 := (Nat.le_of_dvd (by decide : 0 < 3) hi).trans_lt (by decide)
      refine ⟨⟨i, hi7⟩, hi, ?_⟩
      rcases ha k hk with hK | hK <;> rcases hb l hl with hL | hL
      · exact ⟨false, false, by simp [Nat.cast_mul, hK, hL, mul_assoc]⟩
      · exact ⟨false, true, by simp [Nat.cast_mul, hK, hL, mul_assoc]⟩
      · exact ⟨true, false, by simp [Nat.cast_mul, hK, hL, mul_assoc]⟩
      · exact ⟨true, true, by simp [Nat.cast_mul, hK, hL, mul_assoc]⟩
    exact bad11DivisorResidue_no_opposite u t (hB hu) (hB ht) hz

/-- A full divisor search at 11 fails exactly in the two stated configurations. -/
theorem modulator11_no_pair_iff_obstruction {p m : ℕ} (hm : 12*m = 11*p+1) :
    (¬ ∃ u t : ℕ, u*t ∣ 3*m ∧ 11 ∣ u+t) ↔ Modulator11Obstruction m := by
  constructor
  · intro hn
    apply modulator11_obstruction_of_no_base hm
    intro h
    obtain ⟨a, u, t, v, _, _, _, _, hA, hS⟩ := modulator11_pair_of_base hm h
    exact hn ⟨u, t, ⟨a, by apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 4); nlinarith only [hA, hm]⟩,
      ⟨v, hS.symm⟩⟩
  · intro h
    rintro ⟨u, t, hd, hs⟩
    exact modulator11_obstruction_no_pair h
      ((Nat.dvd_mul_right u t).trans hd) ((Nat.dvd_mul_left t u).trans hd) hs

private theorem square_root23_sign :
    ∀ x : ZMod 23, x * x = 1 → x = 1 ∨ x = -1 := by decide

private theorem bad23_square_and_inverse :
    ∀ x y : ZMod 23, (x = 5 ∨ x = 14) → x * y = 1 →
      (∃ w : ZMod 11, w ≠ 0 ∧ x * x = pow23 w) ∧ y ≠ 0 ∧ ¬ SquareResidue23 y := by
  decide

/-- One nonsquare divisor of the square root suffices: the extra copy
of that divisor inside the square supplies the missing square factor. -/
theorem baseSignedFactors23_of_square_root_nonresidue {p b q : ℕ}
    (hm : 24 * (b * b) = 23 * p + 1) (hq : q ∣ b)
    (hqn : ¬ SquareResidue23 (q : ZMod 23)) : BaseSignedFactors23 p := by
  have hbb : (b : ZMod 23) * (b : ZMod 23) = 1 := by
    have he := congrArg (fun n : ℕ => (n : ZMod 23)) hm
    push_cast at he
    change (24 : ZMod 23) * ((b : ZMod 23) * (b : ZMod 23)) = 23 * (p : ZMod 23) + 1 at he
    simpa only [show (24 : ZMod 23) = 1 by decide, show (23 : ZMod 23) = 0 by decide,
      one_mul, zero_mul, zero_add] using he
  have hb : 0 < b := by
    apply Nat.pos_of_ne_zero
    intro h
    simp [h] at hm
  have hq0 : 0 < q := Nat.pos_of_dvd_of_pos hq hb
  obtain ⟨c, hc⟩ := hq
  have hc0 : 0 < c := Nat.pos_of_dvd_of_pos ⟨q, hc.trans (mul_comm q c)⟩ hb
  have hqc : (q : ZMod 23) * (c : ZMod 23) = (b : ZMod 23) := by rw [← Nat.cast_mul, ← hc]
  have hqz : (q : ZMod 23) ≠ 0 := by
    intro h
    rw [h, zero_mul] at hqc
    rw [← hqc, zero_mul] at hbb
    exact (by decide : (0 : ZMod 23) ≠ 1) hbb
  rcases square_root23_sign b hbb with hb1 | hbN
  · obtain ⟨z, hz⟩ := outside_squares23 q hqz hqn
    by_cases hbad : z = 5 ∨ z = 6
    · have hbq : (q : ZMod 23) = 5 ∨ (q : ZMod 23) = 14 :=
        by rw [hz]; exact missing_square23_exponents z hbad
      obtain ⟨⟨w, hw0, hw⟩, hcz, hcn⟩ := bad23_square_and_inverse q c hbq (hqc.trans hb1)
      obtain ⟨j, hj⟩ := outside_squares23 c hcz hcn
      refine ⟨c, j, hc0, hj, Or.inr ⟨q * q, w, Nat.mul_pos hq0 hq0, hw0, ?_, ?_⟩⟩
      · rw [Nat.cast_mul]; exact hw
      · exact ⟨c, by rw [← hm, hc]; ring⟩
    · exact ⟨q, z, hq0, hz, Or.inl ⟨fun h => hbad (Or.inl h), fun h => hbad (Or.inr h),
        ⟨b * c, by rw [← hm, hc]; ring⟩⟩⟩
  · refine ⟨b, 0, hb, ?_, Or.inl ⟨by decide, by decide, ⟨b, ?_⟩⟩⟩
    · exact hbN.trans (by decide)
    · rw [← hm]; ring

/-- A square quotient cannot realize the mixed `5,14` obstruction. -/
theorem modulator23_square_no_pair_iff {p b : ℕ} (hm : 24 * (b * b) = 23 * p + 1) :
    (¬ ∃ u t : ℕ, u * t ∣ 6 * (b * b) ∧ 23 ∣ u + t) ↔
      ∀ q : ℕ, q ∣ b → SquareResidue23 (q : ZMod 23) := by
  constructor
  · intro hno q hd
    apply Classical.byContradiction
    intro hn
    exact hno (modulator23_pair_of_base hm (baseSignedFactors23_of_square_root_nonresidue hm hd hn))
  · intro h
    rw [modulator23_no_pair_iff_obstruction hm]
    apply Or.inl
    intro d hd
    obtain ⟨i, j, hi, hj, rfl⟩ := exists_dvd_and_dvd_of_dvd_mul hd
    rw [Nat.cast_mul]
    exact square23_mul (h i hi) (h j hj)

/-- A Pell solution transfers a weighted square to a difference of
squares at the new modulator `s*k^2`. -/
theorem pell_modulator_factorization {p s D b k l : ℕ}
    (hm : 4 * D * b ^ 2 = s * p + 1) (hk : k ^ 2 = 4 * D * l ^ 2 + 1)
    (hl : l ≤ k * b) :
    p * (s * k ^ 2) + 1 = 4 * D * ((k * b - l) * (k * b + l)) := by
  have he : (k * b - l) * (k * b + l) + l ^ 2 = (k * b) ^ 2 := by
    let d := k * b - l
    have hs : d + l = k * b := Nat.sub_add_cancel hl
    change d * (k * b + l) + l ^ 2 = (k * b) ^ 2
    rw [← hs]
    ring
  have hprod : 4 * D * (k * b) ^ 2 = (s * p + 1) * k ^ 2 := by
    calc
      _ = (4 * D * b ^ 2) * k ^ 2 := by ring
      _ = _ := by rw [hm]
  have he' : 4 * D * ((k * b - l) * (k * b + l)) + 4 * D * l ^ 2 =
      p * (s * k ^ 2) + (4 * D * l ^ 2 + 1) := by
    calc
      _ = 4 * D * ((k * b - l) * (k * b + l) + l ^ 2) := by ring
      _ = _ := by rw [he, hprod]; nlinarith only [hk]
  omega

theorem pell_modulator23_factorization {p b k l : ℕ}
    (hm : 24 * b ^ 2 = 23 * p + 1) (hk : k ^ 2 = 24 * l ^ 2 + 1)
    (hl : l ≤ k * b) :
    p * (23 * k ^ 2) + 1 = 24 * ((k * b - l) * (k * b + l)) :=
  pell_modulator_factorization (D := 6) hm hk hl

theorem ES_of_pell_modulator_factors {p s D b k l u t : ℕ}
    (hp : p.Prime) (hp4 : p % 4 = 1)
    (hm : 4 * D * b ^ 2 = s * p + 1) (hk : k ^ 2 = 4 * D * l ^ 2 + 1) (hl : l ≤ k * b)
    (hu : 0 < u) (ht : 0 < t)
    (hD : u * t ∣ D * ((k * b - l) * (k * b + l))) (hS : s * k ^ 2 ∣ u + t) :
    ES p := by
  obtain ⟨a, ha⟩ := hD
  obtain ⟨v, hv⟩ := hS
  have he : 4 * a * u * t = p * (s * k ^ 2) + 1 := by
    rw [pell_modulator_factorization hm hk hl]
    calc
      _ = 4 * ((u * t) * a) := by ring
      _ = 4 * (D * ((k * b - l) * (k * b + l))) := by rw [← ha]
      _ = _ := by ring
  have ha0 : 0 < a := Nat.pos_of_ne_zero (fun e => by simp [e] at he)
  have hv0 : 0 < v := Nat.pos_of_ne_zero (fun e => by simp [e, hu.ne'] at hv)
  refine (ES_iff_factor_template hp hp4).mpr ⟨a, u, v, t, ha0, hu, hv0, ht, Or.inr ?_⟩
  rw [he, Nat.add_sub_cancel]
  calc
    p * (s * k ^ 2) * v = p * (s * k ^ 2 * v) := by ring
    _ = p * (t + u) := by rw [← hv, add_comm u t]

theorem ES_of_pell_modulator23_factors {p b k l u t : ℕ} (hp : p.Prime) (hp4 : p % 4 = 1)
    (hm : 24 * b ^ 2 = 23 * p + 1) (hk : k ^ 2 = 24 * l ^ 2 + 1) (hl : l ≤ k * b)
    (hu : 0 < u) (ht : 0 < t)
    (hD : u * t ∣ 6 * ((k * b - l) * (k * b + l))) (hS : 23 * k ^ 2 ∣ u + t) :
    ES p :=
  ES_of_pell_modulator_factors (D := 6) hp hp4 hm hk hl hu ht hD hS

/-- Transfer to a distinct Pell modulator before searching the factor pair. -/
def PellModulator23Witness (p : ℕ) : Prop :=
  ∃ b k l u t : ℕ, 24 * b ^ 2 = 23 * p + 1 ∧ k ^ 2 = 24 * l ^ 2 + 1 ∧
    0 < l ∧ l ≤ k * b ∧ 0 < u ∧ 0 < t ∧
    u * t ∣ 6 * ((k * b - l) * (k * b + l)) ∧ 23 * k ^ 2 ∣ u + t

theorem ES_of_pellModulator23Witness {p : ℕ} (hp : p.Prime) (hp4 : p % 4 = 1)
    (h : PellModulator23Witness p) : ES p := by
  obtain ⟨b, k, l, u, t, hm, hk, _, hl, hu, ht, hD, hS⟩ := h
  exact ES_of_pell_modulator23_factors hp hp4 hm hk hl hu ht hD hS

/-- This transfer does not require the quotient `(23*p+1)/24` to be a square. -/
def WeightedPellModulator23Witness (p : ℕ) : Prop :=
  ∃ d b k l u t : ℕ, 24 * d * b ^ 2 = 23 * p + 1 ∧ k ^ 2 = 24 * d * l ^ 2 + 1 ∧
    0 < l ∧ l ≤ k * b ∧ 0 < u ∧ 0 < t ∧
    u * t ∣ 6 * d * ((k * b - l) * (k * b + l)) ∧ 23 * k ^ 2 ∣ u + t

theorem pell_modulator23_factor_pair_bound {p d b k l u t : ℕ}
    (hp4 : p % 4 = 1) (hm : 24 * d * b ^ 2 = 23 * p + 1) (hk : k ^ 2 = 24 * d * l ^ 2 + 1)
    (hl : l ≤ k * b) (hu : 0 < u) (ht : 0 < t)
    (hD : u * t ∣ 6 * d * ((k * b - l) * (k * b + l))) (hS : 23 * k ^ 2 ∣ u + t) :
    69 * k ^ 2 ≤ p ^ 2 + 1 := by
  have hcoef : 4 * (6 * d) = 24 * d := by ring
  have hf := pell_modulator_factorization (hcoef.symm ▸ hm) (hcoef.symm ▸ hk) hl
  have hs : 1 < 23 * k ^ 2 := by omega
  have h4 : p * (23 * k ^ 2) + 1 = 4 * (6 * d * ((k * b - l) * (k * b + l))) := by
    rw [hf]
    ring
  have hcap := modulator_factor_pair_bound hp4 hs h4 hu ht hD hS
  omega

theorem weightedPellModulator23Witness_iff_bounded {p : ℕ} (hp4 : p % 4 = 1) :
    WeightedPellModulator23Witness p ↔
      ∃ d b k l u t : ℕ, 24 * d * b ^ 2 = 23 * p + 1 ∧ k ^ 2 = 24 * d * l ^ 2 + 1 ∧
        0 < l ∧ l ≤ k * b ∧ 0 < u ∧ 0 < t ∧ 69 * k ^ 2 ≤ p ^ 2 + 1 ∧
        u * t ∣ 6 * d * ((k * b - l) * (k * b + l)) ∧ 23 * k ^ 2 ∣ u + t := by
  constructor
  · rintro ⟨d, b, k, l, u, t, hm, hk, h0, hl, hu, ht, hD, hS⟩
    exact ⟨d, b, k, l, u, t, hm, hk, h0, hl, hu, ht,
      pell_modulator23_factor_pair_bound hp4 hm hk hl hu ht hD hS, hD, hS⟩
  · rintro ⟨d, b, k, l, u, t, hm, hk, h0, hl, hu, ht, _, hD, hS⟩
    exact ⟨d, b, k, l, u, t, hm, hk, h0, hl, hu, ht, hD, hS⟩

/-- The Pell search seeded directly by `23*p+1` only needs coordinates
with `1587*l^2 < p`. -/
theorem direct_pell_modulator23_search_bound {p k l u t : ℕ}
    (hp4 : p % 4 = 1) (hk : k ^ 2 = (23 * p + 1) * l ^ 2 + 1) (hl : l ≤ k)
    (hu : 0 < u) (ht : 0 < t) (hD : 4 * (u * t) ∣ (23 * p + 1) * ((k - l) * (k + l)))
    (hS : 23 * k ^ 2 ∣ u + t) : 1587 * l ^ 2 < p := by
  let D := (23 * p + 1) / 4
  have hD0 : 4 * D = 23 * p + 1 := by dsimp [D]; omega
  have hF : u * t ∣ D * ((k - l) * (k + l)) := by
    have hm' : 4 * (D * ((k - l) * (k + l))) = (23 * p + 1) * ((k - l) * (k + l)) := by
      rw [← mul_assoc, hD0]
    exact Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 4) (hm'.symm ▸ hD)
  have hm : 4 * D * (1 : ℕ) ^ 2 = 23 * p + 1 := by simpa using hD0
  have hk' : k ^ 2 = 4 * D * l ^ 2 + 1 := by rw [hD0]; exact hk
  have hfac := pell_modulator_factorization hm hk' (by simpa using hl : l ≤ k * 1)
  have hs : 1 < 23 * k ^ 2 := by omega
  have h4 : p * (23 * k ^ 2) + 1 = 4 * (D * ((k - l) * (k + l))) := by
    simpa only [mul_one, mul_assoc] using hfac
  have hcap := modulator_factor_pair_bound hp4 hs h4 hu ht hF hS
  have heq : 69 * k ^ 2 = p * (1587 * l ^ 2) + 69 * l ^ 2 + 69 := by rw [hk]; ring
  by_contra hn
  have hle := Nat.mul_le_mul_left p (Nat.le_of_not_gt hn)
  rw [← pow_two] at hle
  omega

/-- Absorbing square factors of the coefficient into both coordinates
preserves the modulus and the entire factor-pair test. -/
theorem weightedPellModulator23Witness_iff_squarefree_coefficient {p : ℕ} :
    WeightedPellModulator23Witness p ↔
      ∃ d b k l u t : ℕ, Squarefree d ∧ 24 * d * b ^ 2 = 23 * p + 1 ∧
        k ^ 2 = 24 * d * l ^ 2 + 1 ∧
        0 < l ∧ l ≤ k * b ∧ 0 < u ∧ 0 < t ∧
        u * t ∣ 6 * d * ((k * b - l) * (k * b + l)) ∧ 23 * k ^ 2 ∣ u + t := by
  constructor
  · rintro ⟨d, b, k, l, u, t, hm, hk, hl0, hl, hu, ht, hd, hs⟩
    have hd0 : 0 < d := Nat.pos_of_ne_zero (fun h => by simp [h] at hm)
    obtain ⟨e, c, _, hc, he, hsf⟩ := Nat.sq_mul_squarefree_of_pos hd0
    refine ⟨e, c * b, k, c * l, u, t, hsf, ?_, ?_, Nat.mul_pos hc hl0, ?_, hu, ht, ?_, hs⟩
    · rw [← hm, ← he]
      ring
    · rw [hk, ← he]
      ring
    · calc
        _ ≤ c * (k * b) := Nat.mul_le_mul_left c hl
        _ = _ := by ring
    · have hminus : k * (c * b) - c * l = c * (k * b - l) := by
        rw [show k * (c * b) = c * (k * b) by ring, Nat.mul_sub]
      have hplus : k * (c * b) + c * l = c * (k * b + l) := by ring
      rw [hminus, hplus, show 6 * e * ((c * (k * b - l)) * (c * (k * b + l))) =
        6 * d * ((k * b - l) * (k * b + l)) by rw [← he]; ring]
      exact hd
  · rintro ⟨d, b, k, l, u, t, _, hm, hk, h0, hl, hu, ht, hd, hs⟩
    exact ⟨d, b, k, l, u, t, hm, hk, h0, hl, hu, ht, hd, hs⟩

theorem ES_of_weightedPellModulator23Witness {p : ℕ} (hp : p.Prime) (hp4 : p % 4 = 1)
    (h : WeightedPellModulator23Witness p) : ES p := by
  obtain ⟨d, b, k, l, u, t, hm, hk, _, hl, hu, ht, hD, hS⟩ := h
  have hcoef : 4 * (6 * d) = 24 * d := by ring
  exact ES_of_pell_modulator_factors hp hp4
    (hcoef.symm ▸ hm) (hcoef.symm ▸ hk) hl hu ht hD hS

/-- A coefficient admits an adaptive seed exactly when it is a nonzero
square residue of the input prime. -/
theorem adaptive_modulator_seed_iff {p D : ℕ} (hp : p.Prime) (hp4 : p % 4 = 1) :
    (∃ b s : ℕ, 0 < b ∧ b < p ∧ s % 4 = 3 ∧ 4 * D * b ^ 2 = s * p + 1) ↔
      (D : ZMod p) ≠ 0 ∧ IsSquare (D : ZMod p) := by
  letI : Fact p.Prime := ⟨hp⟩
  constructor
  · rintro ⟨b, s, _, _, _, h⟩
    have hc := congrArg (fun n : ℕ => (n : ZMod p)) h
    push_cast at hc
    rw [ZMod.natCast_self, mul_zero, zero_add] at hc
    refine ⟨fun hz => by simp [hz] at hc, ⟨2 * (D : ZMod p) * (b : ZMod p), ?_⟩⟩
    linear_combination -(D : ZMod p) * hc
  · rintro ⟨hD, x, hx⟩
    have hD0 : 0 < D := Nat.pos_of_ne_zero (fun h => hD (by simp [h]))
    have hx0 : x ≠ 0 := by intro h; exact hD (by rw [hx, h, mul_zero])
    have h2 : (2 : ZMod p) ≠ 0 := by
      intro h
      have hd := (ZMod.natCast_zmod_eq_zero_iff_dvd 2 p).mp h
      have hp' := Nat.le_of_dvd (by decide : 0 < 2) hd
      have := hp.two_le
      omega
    let y := (2 * x)⁻¹
    have hy : (4 : ZMod p) * (D : ZMod p) * y ^ 2 = 1 := by
      have he : (4 : ZMod p) * (D : ZMod p) = (2 * x) ^ 2 := by rw [hx]; ring
      rw [he]
      dsimp [y]
      rw [← mul_pow, mul_inv_cancel₀ (mul_ne_zero h2 hx0), one_pow]
    let b := y.val
    have hcast : (4 * D * b ^ 2 : ℕ) ≡ 1 [MOD p] := by
      apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
      push_cast
      have hb : (b : ZMod p) = y := ZMod.natCast_zmod_val y
      rw [hb]
      exact hy
    have hb0 : 0 < b := by
      apply Nat.pos_of_ne_zero
      intro h
      rw [h] at hcast
      change 0 % p = 1 % p at hcast
      rw [Nat.zero_mod, Nat.mod_eq_of_lt hp.one_lt] at hcast
      omega
    have hb1 : 1 ≤ 4 * D * b ^ 2 := Nat.succ_le_of_lt (by positivity)
    obtain ⟨s, hs⟩ := (Nat.modEq_iff_dvd' hb1).mp hcast.symm
    have hprod : 4 * D * b ^ 2 = s * p + 1 := by rw [mul_comm s p]; omega
    have hs4 : s % 4 = 3 := by
      have he : (s * p + 1) % 4 = 0 := by
        rw [← hprod, mul_assoc]
        exact Nat.mod_eq_zero_of_dvd (Nat.dvd_mul_right _ _)
      rw [Nat.add_mod, Nat.mul_mod s p 4, hp4, mul_one] at he
      omega
    exact ⟨b, s, hb0, y.val_lt, hs4, hprod⟩

theorem exists_modulator_seed_eight_square {p : ℕ} (hp : p.Prime) (hp8 : p % 8 = 1) :
    ∃ b s : ℕ, 0 < b ∧ b < p ∧ s % 8 = 7 ∧ 8 * b ^ 2 = s * p + 1 := by
  letI : Fact p.Prime := ⟨hp⟩
  have hD : (2 : ZMod p) ≠ 0 := by
    intro h
    have hd := (ZMod.natCast_zmod_eq_zero_iff_dvd 2 p).mp h
    have hp' := Nat.le_of_dvd (by decide : 0 < 2) hd
    have := hp.two_le
    omega
  obtain ⟨b, s, hb0, hbp, _, hprod⟩ := (adaptive_modulator_seed_iff (D := 2) hp
    (by omega)).mpr ⟨hD, (ZMod.exists_sq_eq_two_iff (p := p) (by omega)).mpr (Or.inl hp8)⟩
  change 8 * b ^ 2 = s * p + 1 at hprod
  have hs8 : s % 8 = 7 := by
    have he : (s * p + 1) % 8 = 0 := by rw [← hprod]; exact Nat.mod_eq_zero_of_dvd (Nat.dvd_mul_right _ _)
    rw [Nat.add_mod, Nat.mul_mod s p 8, hp8, mul_one] at he
    omega
  exact ⟨b, s, hb0, hbp, hs8, hprod⟩

/-- The first nontrivial Pell step `(3,1)` for the coefficient 8
produces a new factorization at `9*s`, with the seed `s` read from `p`. -/
def AdaptivePellEightWitness (p : ℕ) : Prop :=
  ∃ b s u t : ℕ, 0 < b ∧ b < p ∧ s % 8 = 7 ∧ 8 * b ^ 2 = s * p + 1 ∧
    0 < u ∧ 0 < t ∧ u * t ∣ 2 * ((3 * b - 1) * (3 * b + 1)) ∧ 9 * s ∣ u + t

theorem ES_of_adaptivePellEightWitness {p : ℕ} (hp : p.Prime) (hp4 : p % 4 = 1)
    (h : AdaptivePellEightWitness p) : ES p := by
  obtain ⟨b, s, u, t, hb, _, _, hm, hu, ht, hd, hs⟩ := h
  exact ES_of_pell_modulator_factors (D := 2) (k := 3) (l := 1) hp hp4 hm
    (by decide) (by omega) hu ht hd (by simpa [mul_comm s 9] using hs)

theorem adaptive_modulator_seed_roots {p D b c s t : ℕ}
    (hp : p.Prime) (hbp : b < p) (hcp : c < p)
    (hb : 4 * D * b ^ 2 = s * p + 1) (hc : 4 * D * c ^ 2 = t * p + 1) :
    b = c ∨ b + c = p := by
  letI : Fact p.Prime := ⟨hp⟩
  have hrel {b s : ℕ} (h : 4 * D * b ^ 2 = s * p + 1) :
      (4 : ZMod p) * (D : ZMod p) * (b : ZMod p) ^ 2 = 1 := by
    have hh := congrArg (fun n : ℕ => (n : ZMod p)) h
    push_cast at hh
    rwa [ZMod.natCast_self, mul_zero, zero_add] at hh
  have hb' := hrel hb
  have hc' := hrel hc
  have hmul : ((b : ZMod p) - c) * ((b : ZMod p) + c) = 0 := by
    linear_combination (c : ZMod p) ^ 2 * hb' - (b : ZMod p) ^ 2 * hc'
  rcases mul_eq_zero.mp hmul with he | he
  · left
    have hz := (ZMod.natCast_eq_natCast_iff b c p).mp (sub_eq_zero.mp he)
    change b % p = c % p at hz
    rwa [Nat.mod_eq_of_lt hbp, Nat.mod_eq_of_lt hcp] at hz
  · right
    have hz : ((b + c : ℕ) : ZMod p) = 0 := by exact_mod_cast he
    have hd := (ZMod.natCast_zmod_eq_zero_iff_dvd (b + c) p).mp hz
    have hb0 : 0 < b := Nat.pos_of_ne_zero (fun h => by simp [h] at hb')
    obtain ⟨n, hn⟩ := hd
    by_cases h : n ≤ 1
    · interval_cases n <;> simp_all
    · have hh := Nat.mul_le_mul_left p (show 2 ≤ n by omega)
      rw [← hn] at hh
      omega

/-- A movable seed, nontrivial Pell transfer, and a factor-pair match,
without fixing the coefficient to 2 or the seed modulus to 23. -/
def AdaptivePellWitness (p : ℕ) : Prop :=
  ∃ D b s k l u t : ℕ, 0 < b ∧ b < p ∧ s % 4 = 3 ∧ 4 * D * b ^ 2 = s * p + 1 ∧
    k ^ 2 = 4 * D * l ^ 2 + 1 ∧ 0 < l ∧ l ≤ k * b ∧ 0 < u ∧ 0 < t ∧
    u * t ∣ D * ((k * b - l) * (k * b + l)) ∧ s * k ^ 2 ∣ u + t

theorem ES_of_adaptivePellWitness {p : ℕ} (hp : p.Prime) (hp4 : p % 4 = 1)
    (h : AdaptivePellWitness p) : ES p := by
  obtain ⟨D, b, s, k, l, u, t, _, _, _, hm, hk, _, hl, hu, ht, hd, hs⟩ := h
  exact ES_of_pell_modulator_factors hp hp4 hm hk hl hu ht hd hs

theorem adaptivePellWitness_of_eight {p : ℕ} (h : AdaptivePellEightWitness p) :
    AdaptivePellWitness p := by
  obtain ⟨b, s, u, t, hb, hbp, hs8, hm, hu, ht, hd, hs⟩ := h
  exact ⟨2, b, s, 3, 1, u, t, hb, hbp, by omega, hm, by decide, by decide,
    by omega, hu, ht, hd, by simpa [mul_comm s 9] using hs⟩

theorem adaptivePellWitness_iff_bounded {p : ℕ} (hp4 : p % 4 = 1) :
    AdaptivePellWitness p ↔
      ∃ D b s k l u t : ℕ, 0 < b ∧ b < p ∧ s % 4 = 3 ∧ 4 * D * b ^ 2 = s * p + 1 ∧
        k ^ 2 = 4 * D * l ^ 2 + 1 ∧ 0 < l ∧ l ≤ k * b ∧ 0 < u ∧ 0 < t ∧
        3 * (s * k ^ 2) ≤ p ^ 2 + 1 ∧
        u * t ∣ D * ((k * b - l) * (k * b + l)) ∧ s * k ^ 2 ∣ u + t := by
  constructor
  · rintro ⟨D, b, s, k, l, u, t, hb, hbp, hs4, hm, hk, hl0, hl, hu, ht, hd, hs⟩
    have hsf : 1 < s * k ^ 2 := by
      have hbound := Nat.mul_le_mul_left s (show 1 ≤ k ^ 2 by omega)
      rw [mul_one] at hbound
      omega
    have hf := pell_modulator_factorization hm hk hl
    have hbound := modulator_factor_pair_bound hp4 hsf
      (show p * (s * k ^ 2) + 1 = 4 * (D * ((k * b - l) * (k * b + l))) by
        rw [hf]; ring) hu ht hd hs
    exact ⟨D, b, s, k, l, u, t, hb, hbp, hs4, hm, hk, hl0, hl, hu, ht, hbound, hd, hs⟩
  · rintro ⟨D, b, s, k, l, u, t, hb, hbp, hs4, hm, hk, hl0, hl, hu, ht, _, hd, hs⟩
    exact ⟨D, b, s, k, l, u, t, hb, hbp, hs4, hm, hk, hl0, hl, hu, ht, hd, hs⟩

/-- Recover the primitive Pell coordinates from the seed and multiplier.
The divisor search uses the transferred integer directly. -/
def AdaptivePellGcdCandidate (p s k : ℕ) : Prop :=
  let A := (s * p + 1) / 4
  let B := (k ^ 2 - 1) / 4
  let g := A.gcd B
  let b := Nat.sqrt (A / g)
  let l := Nat.sqrt (B / g)
  s % 4 = 3 ∧ 1 < k ∧ Odd k ∧ 3 * (s * k ^ 2) ≤ p ^ 2 + 1 ∧
    0 < b ∧ b < p ∧ 0 < l ∧ l ≤ k * b ∧
    b ^ 2 = A / g ∧ l ^ 2 = B / g ∧
    ∃ u t : ℕ, 0 < u ∧ 0 < t ∧ u * t ∣ (p * (s * k ^ 2) + 1) / 4 ∧
      s * k ^ 2 ∣ u + t

theorem adaptivePellWitness_iff_gcdCandidate {p : ℕ} (hp4 : p % 4 = 1) :
    AdaptivePellWitness p ↔ ∃ s k : ℕ, AdaptivePellGcdCandidate p s k := by
  constructor
  · intro hw
    obtain ⟨D, b, s, k, l, u, t, hb, hbp, hs, hm, hk, hl, hkl, hu, ht, hcap, hprod, hsum⟩ :=
      (adaptivePellWitness_iff_bounded hp4).mp hw
    have hD : 0 < D := Nat.pos_of_ne_zero (fun e => by simp [e] at hm)
    have hk1 : 1 < k := by
      have hpos : 0 < 4 * D * l ^ 2 := by positivity
      by_contra hn
      have hle := Nat.pow_le_pow_left (Nat.le_of_not_gt hn) 2
      omega
    have hkodd : Odd k := Nat.odd_iff.mpr (by
      have he := congrArg (· % 2) hk
      change k ^ 2 % 2 = (4 * D * l ^ 2 + 1) % 2 at he
      have hz : (4 * D * l ^ 2) % 2 = 0 :=
        Nat.mod_eq_zero_of_dvd ⟨2 * D * l ^ 2, by ring⟩
      rw [pow_two k, Nat.mul_mod k k 2, Nat.add_mod (4 * D * l ^ 2), hz] at he
      by_contra h
      have h0 : k % 2 = 0 := by omega
      rw [h0] at he
      omega)
    let c := b.gcd l
    let x := b / c
    let y := l / c
    have hc : 0 < c := Nat.gcd_pos_of_pos_left _ hb
    have hbx : c * x = b := Nat.mul_div_cancel' (Nat.gcd_dvd_left b l)
    have hly : c * y = l := Nat.mul_div_cancel' (Nat.gcd_dvd_right b l)
    have hxy : x.Coprime y := Nat.coprime_div_gcd_div_gcd hc
    have hx : 0 < x := Nat.pos_of_ne_zero (fun h => by
      rw [h, mul_zero] at hbx
      exact hb.ne' hbx.symm)
    have hy : 0 < y := Nat.pos_of_ne_zero (fun h => by
      rw [h, mul_zero] at hly
      exact hl.ne' hly.symm)
    have hxle : x ≤ b := Nat.div_le_self _ _
    have hkxy : y ≤ k * x := by
      apply Nat.le_of_mul_le_mul_left _ hc
      calc
        c * y = l := hly
        _ ≤ k * b := hkl
        _ = c * (k * x) := by rw [← hbx]; ring
    let A := (s * p + 1) / 4
    let B := (k ^ 2 - 1) / 4
    let g := D * c ^ 2
    have hg : 0 < g := by dsimp [g]; positivity
    have hA : A = g * x ^ 2 := by
      have he : s * p + 1 = 4 * (g * x ^ 2) := by rw [← hm, ← hbx]; dsimp [g]; ring
      dsimp only [A]
      rw [he, Nat.mul_div_cancel_left _ (by decide : 0 < 4)]
    have hB : B = g * y ^ 2 := by
      have he : k ^ 2 - 1 = 4 * (g * y ^ 2) := by
        rw [hk, Nat.add_sub_cancel, ← hly]
        dsimp [g]
        ring
      dsimp only [B]
      rw [he, Nat.mul_div_cancel_left _ (by decide : 0 < 4)]
    have hG : A.gcd B = g := by
      rw [hA, hB, Nat.gcd_mul_left, (hxy.pow 2 2).gcd_eq_one, mul_one]
    have hAX : A / A.gcd B = x ^ 2 := by
      rw [hG, hA, Nat.mul_div_cancel_left _ hg]
    have hBY : B / A.gcd B = y ^ 2 := by
      rw [hG, hB, Nat.mul_div_cancel_left _ hg]
    have hdiv : u * t ∣ (p * (s * k ^ 2) + 1) / 4 := by
      rw [pell_modulator_factorization hm hk hkl, mul_assoc, Nat.mul_div_cancel_left _ (by decide : 0 < 4)]
      exact hprod
    refine ⟨s, k, ?_⟩
    change s % 4 = 3 ∧ 1 < k ∧ Odd k ∧ 3 * (s * k ^ 2) ≤ p ^ 2 + 1 ∧
      0 < Nat.sqrt (A / A.gcd B) ∧ Nat.sqrt (A / A.gcd B) < p ∧
      0 < Nat.sqrt (B / A.gcd B) ∧ Nat.sqrt (B / A.gcd B) ≤ k * Nat.sqrt (A / A.gcd B) ∧
      (Nat.sqrt (A / A.gcd B)) ^ 2 = A / A.gcd B ∧
      (Nat.sqrt (B / A.gcd B)) ^ 2 = B / A.gcd B ∧ _
    rw [hAX, hBY, Nat.sqrt_eq', Nat.sqrt_eq']
    exact ⟨hs, hk1, hkodd, hcap, hx, hxle.trans_lt hbp, hy, hkxy, rfl, rfl, u, t, hu, ht, hdiv, hsum⟩
  · rintro ⟨s, k, hs, hk1, hkodd, hcap, hb, hbp, hl, hkl, hb2, hl2, u, t, hu, ht, hd, hs'⟩
    let A := (s * p + 1) / 4
    let B := (k ^ 2 - 1) / 4
    let g := A.gcd B
    let b := Nat.sqrt (A / g)
    let l := Nat.sqrt (B / g)
    have hA : 4 * A = s * p + 1 := by
      dsimp [A]
      have hm : (s * p + 1) % 4 = 0 := by rw [Nat.add_mod, Nat.mul_mod s p 4, hs, hp4]
      omega
    have hB : 4 * B = k ^ 2 - 1 := by
      have hodd : k % 2 = 1 := Nat.odd_iff.mp hkodd
      have hsquare : k ^ 2 % 4 = 1 := by
        have hm := Nat.mod_mod_of_dvd k (by decide : 2 ∣ 4)
        have hlt := Nat.mod_lt k (by decide : 0 < 4)
        have hx : k % 4 = 1 ∨ k % 4 = 3 := by omega
        rw [pow_two, Nat.mul_mod k k 4]
        rcases hx with h | h <;> rw [h]
      dsimp [B]
      omega
    have hm : 4 * g * b ^ 2 = s * p + 1 := by
      change b ^ 2 = A / g at hb2
      rw [hb2, mul_assoc, Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _), hA]
    have hk : k ^ 2 = 4 * g * l ^ 2 + 1 := by
      change l ^ 2 = B / g at hl2
      rw [hl2, mul_assoc, Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _), hB]
      exact (Nat.sub_add_cancel (Nat.succ_le_of_lt
        (show 0 < k ^ 2 from Nat.pow_pos (by omega)))).symm
    have hf := pell_modulator_factorization hm hk hkl
    have hprod : u * t ∣ g * ((k * b - l) * (k * b + l)) := by
      rw [hf, mul_assoc, Nat.mul_div_cancel_left _ (by decide : 0 < 4)] at hd
      exact hd
    exact ⟨g, b, s, k, l, u, t, hb, hbp, hs, hm, hk, hl, hkl, hu, ht, hprod, hs'⟩

/-- A large seed must have a nontrivial square divisor. This rules out a
class of seeds before testing any transferred factor pairs. -/
theorem adaptivePellGcdCandidate_small_seed_of_squarefree {p s k : ℕ}
    (hp4 : p % 4 = 1) (h : AdaptivePellGcdCandidate p s k)
    (hsf : Squarefree ((s * p + 1) / 4)) : 3 * s ^ 2 < p := by
  obtain ⟨hs, _, _, hcap, _, _, hl, _, hb2, hl2, _⟩ := h
  let A := (s * p + 1) / 4
  let B := (k ^ 2 - 1) / 4
  let g := A.gcd B
  let b := Nat.sqrt (A / g)
  let l := Nat.sqrt (B / g)
  change b ^ 2 = A / g at hb2
  change l ^ 2 = B / g at hl2
  change 0 < l at hl
  have hA : g * b ^ 2 = A := by rw [hb2, Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)]
  have hb1 : b = 1 := Nat.isUnit_iff.mp (hsf b ⟨g, by
    change A = b * b * g
    rw [← hA, pow_two]
    ring⟩)
  have hg : g = A := by simpa [hb1] using hA
  have hAB : A * l ^ 2 = B := by
    rw [← hg, hl2, Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)]
  have h4A : 4 * A = s * p + 1 := by
    dsimp [A]
    have h0 : (s * p + 1) % 4 = 0 := by rw [Nat.add_mod, Nat.mul_mod s p 4, hp4, hs]
    omega
  have hk : (s * p + 1) * l ^ 2 ≤ k ^ 2 - 1 := by
    calc
      _ = 4 * (A * l ^ 2) := by rw [← h4A]; ring
      _ = 4 * B := by rw [hAB]
      _ ≤ k ^ 2 - 1 := by dsimp [B]; omega
  have hle : s * p + 1 ≤ (s * p + 1) * l ^ 2 := by
    have hl2 : (1 : ℕ) ≤ l ^ 2 := Nat.succ_le_of_lt (Nat.pow_pos hl)
    simpa only [mul_one] using Nat.mul_le_mul_left (s * p + 1) hl2
  have hsk : s * p + 2 ≤ k ^ 2 := by have := hle.trans hk; omega
  have hL := Nat.mul_le_mul_left (3 * s) hsk
  have hR : (3 * s) * (s * p + 2) = p * (3 * s ^ 2) + 6 * s := by ring
  have hK : (3 * s) * k ^ 2 = 3 * (s * k ^ 2) := by ring
  rw [hR, hK] at hL
  apply lt_of_not_ge
  intro hn
  have hp' := Nat.mul_le_mul_left p hn
  rw [← pow_two] at hp'
  omega

private theorem exists_nat_pell_gt {D : ℕ} (hD : 0 < D) (hn : ¬ IsSquare (D : ℤ))
    (N : ℕ) : ∃ k l : ℕ, N < k ∧ 0 < l ∧ k ^ 2 = D * l ^ 2 + 1 := by
  obtain ⟨a, hx, hy⟩ := Pell.Solution₁.exists_pos_of_not_isSquare (by exact_mod_cast hD) hn
  let k := a.x.toNat
  let l := a.y.toNat
  have hkZ : (k : ℤ) = a.x := Int.toNat_of_nonneg (by omega)
  have hlZ : (l : ℤ) = a.y := Int.toNat_of_nonneg (by omega)
  have hk : 1 < k := by omega
  have hl : 0 < l := by omega
  have heZ : (k : ℤ) ^ 2 = (D : ℤ) * (l : ℤ) ^ 2 + 1 := by
    rw [hkZ, hlZ, a.prop_x, add_comm]
  have he : k ^ 2 = D * l ^ 2 + 1 := by exact_mod_cast heZ
  induction N with
  | zero => exact ⟨k, l, by omega, hl, he⟩
  | succ N ih =>
    obtain ⟨x, y, hxN, hy0, hxy⟩ := ih
    have hx0 : 0 < x := by omega
    refine ⟨k * x + D * l * y, k * y + l * x, ?_, by positivity, ?_⟩
    · have hlt := Nat.mul_lt_mul_of_pos_right hk hx0
      rw [one_mul] at hlt
      omega
    · have hxyZ : (x : ℤ) ^ 2 = (D : ℤ) * (y : ℤ) ^ 2 + 1 := by exact_mod_cast hxy
      zify
      linear_combination ((x : ℤ) ^ 2 - (D : ℤ) * (y : ℤ) ^ 2) * heZ + hxyZ

private theorem prime_large_nonsquare_23p_plus_one {p : ℕ}
    (hp : p.Prime) (h25 : 25 < p) : ¬ IsSquare (23 * (p : ℤ) + 1) := by
  rintro ⟨z, hz⟩
  let x := z.natAbs
  have hz' : ((23 * p + 1 : ℕ) : ℤ) = z * z := by push_cast; exact hz
  have hx : 23 * p + 1 = x ^ 2 := by
    simpa only [Int.natAbs_natCast, Int.natAbs_mul, pow_two, x] using congrArg Int.natAbs hz'
  have hx1 : 1 < x := by
    by_contra h
    have hb := Nat.pow_le_pow_left (show x ≤ 1 by omega) 2
    omega
  have hprod : (x - 1) * (x + 1) = 23 * p := by
    have he : x - 1 + 1 = x := Nat.sub_add_cancel (by omega)
    have hv : (x - 1) * (x + 1) + 1 = x ^ 2 := by
      generalize x - 1 = y at he ⊢
      rw [← he]
      ring
    omega
  have hb : x + 1 < p := by
    by_contra h
    have hle := Nat.pow_le_pow_left (show p - 1 ≤ x by omega) 2
    have hpZ : (0 : ℤ) < (p : ℤ) := by omega
    have hZ : (p : ℤ) - 25 > 0 := by omega
    zify [show 1 ≤ p by omega] at hle hx
    nlinarith only [hle, hx, mul_pos hpZ hZ]
  have hd : p ∣ (x - 1) * (x + 1) := hprod ▸ Nat.dvd_mul_left p 23
  rcases hp.dvd_mul.mp hd with h | h
  · have hle := Nat.le_of_dvd (show 0 < x - 1 by omega) h
    omega
  · exact (not_le_of_gt hb) (Nat.le_of_dvd (by omega) h)

/-- Every sufficiently large prime in the `1 mod 4` classes has explicitly
factorable, arbitrarily large Pell modulators. The factor-pair test is separate. -/
theorem arbitrarily_large_factorable_pell_modulators23 {p : ℕ}
    (hp : p.Prime) (h25 : 25 < p) (hp4 : p % 4 = 1) (N : ℕ) :
    ∃ k l : ℕ, N < 23 * k ^ 2 ∧ 0 < l ∧ l < k ∧
      (23 * k ^ 2) % 4 = 3 ∧
      p * (23 * k ^ 2) + 1 = (23 * p + 1) * ((k - l) * (k + l)) := by
  let D := (23 * p + 1) / 4
  have hD : 4 * D = 23 * p + 1 := by dsimp [D]; omega
  have hpos : 0 < 23 * p + 1 := by omega
  have hns : ¬ IsSquare ((23 * p + 1 : ℕ) : ℤ) := by
    push_cast
    exact prime_large_nonsquare_23p_plus_one hp h25
  obtain ⟨k, l, hN, hl, hk⟩ := exists_nat_pell_gt hpos hns N
  have hlt : l < k := by
    by_contra hc
    have he := Nat.pow_le_pow_left (Nat.le_of_not_gt hc) 2
    have hle := Nat.mul_le_mul_right (l ^ 2) (show 1 ≤ 23 * p + 1 from hpos)
    rw [one_mul] at hle
    omega
  have hk' : k ^ 2 = 4 * D * l ^ 2 + 1 := by rw [hD]; exact hk
  have hbound : N < 23 * k ^ 2 := by
    have hx : k ≤ k ^ 2 := by
      simpa [pow_two] using Nat.mul_le_mul_right k (show 1 ≤ k by omega)
    omega
  have hm : 4 * D * (1 : ℕ) ^ 2 = 23 * p + 1 := by simpa using hD
  have he := pell_modulator_factorization hm hk' (by simpa using hlt.le : l ≤ k * 1)
  have hk4 : k ^ 2 % 4 = 1 := by
    rw [hk', show 4 * D * l ^ 2 = 4 * (D * l ^ 2) by ring]
    omega
  have hs4 : (23 * k ^ 2) % 4 = 3 := by rw [Nat.mul_mod 23 (k ^ 2) 4, hk4]
  refine ⟨k, l, hbound, hl, hlt, hs4, ?_⟩
  simpa only [hD, mul_one] using he

/-- Large Pell parameters cannot match a factor pair by assigning the two
displayed factors whole, even with arbitrary positive scaling factors
from the fixed coefficient. The argument already obstructs `k^2`. -/
theorem pell_whole_blocks_miss_above {D b k l a c : ℕ}
    (hD : 0 < D) (hb : 0 < b) (ha : 0 < a) (hc : 0 < c)
    (haD : a ≤ D) (hcD : c ≤ D) (hl : l ≤ k * b)
    (hk : k ^ 2 = 4 * D * l ^ 2 + 1)
    (hbig : (4 * D + 1) * D ^ 2 + 2 * D * b < k) :
    let x := k * b - l
    let y := k * b + l
    ∀ n ∈ [a + c, a * x + c, a * y + c, a * (x * y) + c, a * x + c * y],
      ¬ k ^ 2 ∣ n := by
  dsimp only
  let x := k * b - l
  let y := k * b + l
  have hD2 : D ≤ D ^ 2 := by
    rw [pow_two]
    simpa only [one_mul] using Nat.mul_le_mul_right D (show 1 ≤ D from hD)
  have hbigD : D < k := by nlinarith only [hbig, hD2, Nat.zero_le (4 * D * (D ^ 2))]
  have hk0 : 0 < k := by omega
  letI : NeZero k := ⟨hk0.ne'⟩
  have hsum : x + l = k * b := Nat.sub_add_cancel hl
  have hx : (x : ZMod k) = -(l : ZMod k) := by
    have he := congrArg (fun n : ℕ => (n : ZMod k)) hsum
    have he' : (x : ZMod k) + (l : ZMod k) = 0 := by
      simpa only [Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, zero_mul] using he
    exact eq_neg_of_add_eq_zero_left he'
  have hy : (y : ZMod k) = (l : ZMod k) := by
    simp only [y, Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, zero_mul, zero_add]
  have hn : (4 : ZMod k) * D * (l : ZMod k) ^ 2 = -1 := by
    have he := congrArg (fun n : ℕ => (n : ZMod k)) hk
    have he' : (4 : ZMod k) * D * (l : ZMod k) ^ 2 + 1 = 0 := by
      push_cast at he
      simpa only [ZMod.natCast_self, zero_pow (by decide : (2 : ℕ) ≠ 0)] using he.symm
    exact eq_neg_of_add_eq_zero_left he'
  have hkd (n : ℕ) (hd : k ^ 2 ∣ n) : (n : ZMod k) = 0 :=
    (ZMod.natCast_zmod_eq_zero_iff_dvd n k).mpr
      ((show k ∣ k ^ 2 from by rw [pow_two]; exact Nat.dvd_mul_right k k).trans hd)
  have hsmall {n : ℕ} (h0 : 0 < n) (hle : n ≤ (4 * D + 1) * D ^ 2 + 2 * D * b)
      (hz : (n : ZMod k) = 0) : False :=
    (not_le_of_gt (hle.trans_lt hbig))
      (Nat.le_of_dvd h0 ((ZMod.natCast_zmod_eq_zero_iff_dvd n k).mp hz))
  have hA : a ^ 2 ≤ D ^ 2 := Nat.pow_le_pow_left haD 2
  have hC : c ^ 2 ≤ D ^ 2 := Nat.pow_le_pow_left hcD 2
  have hbound : a ^ 2 + 4 * D * c ^ 2 ≤ (4 * D + 1) * D ^ 2 + 2 * D * b := by
    nlinarith only [hA, Nat.mul_le_mul_left (4 * D) hC, Nat.zero_le (2 * D * b)]
  have hsingle (hsq : (c : ZMod k) ^ 2 = (a : ZMod k) ^ 2 * (l : ZMod k) ^ 2) :
      False := by
    apply hsmall (n := a ^ 2 + 4 * D * c ^ 2) (by positivity) hbound
    push_cast
    calc
      _ = (a : ZMod k) ^ 2 + (a : ZMod k) ^ 2 * (4 * D * (l : ZMod k) ^ 2) := by
        rw [hsq]
        ring
      _ = 0 := by rw [hn]; ring
  intro n hn' hd
  change n ∈ [a + c, a * x + c, a * y + c, a * (x * y) + c, a * x + c * y] at hn'
  simp at hn'
  rcases hn' with rfl | rfl | rfl | rfl | rfl
  · exact hsmall (by positivity) (by
      nlinarith only [haD, hcD, hD2, Nat.zero_le (4 * D * (D ^ 2)),
        Nat.mul_le_mul_left (2 * D) (show 1 ≤ b from hb)]) (hkd _ hd)
  · have he := hkd _ hd
    push_cast at he
    rw [hx] at he
    have hc' : (c : ZMod k) = (a : ZMod k) * l := by
      linear_combination he
    exact hsingle (by rw [hc']; ring)
  · have he := hkd _ hd
    push_cast at he
    rw [hy] at he
    have hc' : (c : ZMod k) = -((a : ZMod k) * l) := by
      linear_combination he
    exact hsingle (by rw [hc']; ring)
  · have he := hkd _ hd
    push_cast at he
    rw [hx, hy] at he
    have hcz : ((a + 4 * D * c : ℕ) : ZMod k) = 0 := by
      push_cast
      linear_combination (4 * (D : ZMod k)) * he + (a : ZMod k) * hn
    exact hsmall (by positivity) (by
      nlinarith only [haD, hD2, Nat.mul_le_mul_left (4 * D) (hcD.trans hD2),
        Nat.zero_le (2 * D * b)]) hcz
  · have he := hkd _ hd
    push_cast at he
    rw [hx, hy] at he
    have hac : (a : ZMod k) = (c : ZMod k) := by
      linear_combination (4 * (D : ZMod k) * (l : ZMod k)) * he +
        ((a : ZMod k) - (c : ZMod k)) * hn
    have hacN := (ZMod.natCast_eq_natCast_iff a c k).mp hac
    change a % k = c % k at hacN
    rw [Nat.mod_eq_of_lt (haD.trans_lt hbigD), Nat.mod_eq_of_lt (hcD.trans_lt hbigD)] at hacN
    have hxy : x + y = 2 * (k * b) := by dsimp only [y]; omega
    have hs : a * x + c * y = k * (2 * a * b) := by
      rw [← hacN, ← Nat.mul_add, hxy]
      ring
    have hd' : k ∣ 2 * a * b := by
      rw [hs, pow_two] at hd
      exact Nat.dvd_of_mul_dvd_mul_left hk0 hd
    exact hsmall (by positivity) (by
      nlinarith only [Nat.mul_le_mul_right (2 * b) haD, Nat.zero_le ((4 * D + 1) * D ^ 2)])
      ((ZMod.natCast_zmod_eq_zero_iff_dvd _ _).mpr hd')

private theorem split_factor_pair_across_product {u t X Y : ℕ}
    (hu : 0 < u) (h : u * t ∣ X * Y) :
    ∃ a b c d : ℕ, u = a * b ∧ t = c * d ∧ a * c ∣ X ∧ b * d ∣ Y := by
  obtain ⟨A, B, hA, hB, hab⟩ := exists_dvd_and_dvd_of_dvd_mul h
  obtain ⟨a, b, ha, hb, he⟩ := exists_dvd_and_dvd_of_dvd_mul
    (hab ▸ Nat.dvd_mul_right u t)
  obtain ⟨c, hc⟩ := ha
  obtain ⟨d, hd⟩ := hb
  have htd : t = c * d := by
    apply Nat.eq_of_mul_eq_mul_left hu
    calc
      _ = A * B := hab
      _ = u * (c * d) := by rw [hc, hd, he]; ring
  exact ⟨a, b, c, d, he, htd, hc ▸ hA, hd ▸ hB⟩

private theorem allocation_of_prime_block {q a c : ℕ} (hq : q.Prime) (hd : a * c ∣ q) :
    (a = 1 ∧ c = 1) ∨ (a = q ∧ c = 1) ∨ (a = 1 ∧ c = q) := by
  rcases hq.eq_one_or_self_of_dvd _ hd with h | h
  · exact Or.inl ⟨Nat.dvd_one.mp (h ▸ Nat.dvd_mul_right a c),
      Nat.dvd_one.mp (h ▸ Nat.dvd_mul_left c a)⟩
  · have ha : a ∣ q := h ▸ Nat.dvd_mul_right a c
    rcases hq.eq_one_or_self_of_dvd _ ha with h1 | h1
    · exact Or.inr (Or.inr ⟨h1, by simpa [h1] using h⟩)
    · exact Or.inr (Or.inl ⟨h1, Nat.eq_of_mul_eq_mul_left hq.pos
        (by simpa [h1] using (show a * c = q * 1 by simpa using h))⟩)

/-- With both new blocks prime, the whole-block obstruction rules out
all factor pairs at this Pell modulator, not merely the displayed split. -/
theorem pell_prime_blocks_no_pair_above {D b k l u t : ℕ}
    (hD : 0 < D) (hb : 0 < b) (hl : l ≤ k * b)
    (hk : k ^ 2 = 4 * D * l ^ 2 + 1)
    (hbig : (4 * D + 1) * D ^ 2 + 2 * D * b < k)
    (hx : (k * b - l).Prime) (hy : (k * b + l).Prime)
    (hu : 0 < u) (ht : 0 < t)
    (hd : u * t ∣ D * ((k * b - l) * (k * b + l))) : ¬ k ^ 2 ∣ u + t := by
  let x := k * b - l
  let y := k * b + l
  change x.Prime at hx
  change y.Prime at hy
  change u * t ∣ D * (x * y) at hd
  obtain ⟨a, U, c, T, huEq, htEq, ha, hUT⟩ := split_factor_pair_across_product hu hd
  have hU0 : 0 < U := Nat.pos_of_ne_zero (fun h => by simp [h, hu.ne'] at huEq)
  have ha0 : 0 < a := Nat.pos_of_ne_zero (fun h => by simp [h, hu.ne'] at huEq)
  have hc0 : 0 < c := Nat.pos_of_ne_zero (fun h => by simp [h, ht.ne'] at htEq)
  have haD : a ≤ D := Nat.le_of_dvd hD ((Nat.dvd_mul_right a c).trans ha)
  have hcD : c ≤ D := Nat.le_of_dvd hD ((Nat.dvd_mul_left c a).trans ha)
  obtain ⟨v, w, z, j, hU, hT, hvz, hwj⟩ := split_factor_pair_across_product hU0 hUT
  have hleft := pell_whole_blocks_miss_above hD hb ha0 hc0 haD hcD hl hk hbig
  have hright := pell_whole_blocks_miss_above hD hb hc0 ha0 hcD haD hl hk hbig
  change ∀ n ∈ [a + c, a * x + c, a * y + c, a * (x * y) + c, a * x + c * y],
    ¬ k ^ 2 ∣ n at hleft
  change ∀ n ∈ [c + a, c * x + a, c * y + a, c * (x * y) + a, c * x + a * y],
    ¬ k ^ 2 ∣ n at hright
  intro hs
  rw [huEq, htEq, hU, hT] at hs
  rcases allocation_of_prime_block hx hvz with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    rcases allocation_of_prime_block hy hwj with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      simp only [one_mul, mul_one] at hs
  · exact hleft (a + c) (by simp) hs
  · exact hleft (a * y + c) (by simp) hs
  · exact hright (c * y + a) (by simp) (by simpa only [add_comm] using hs)
  · exact hleft (a * x + c) (by simp) hs
  · exact hleft (a * (x * y) + c) (by simp) hs
  · exact hleft (a * x + c * y) (by simp) hs
  · exact hright (c * x + a) (by simp) (by simpa only [add_comm] using hs)
  · exact hright (c * x + a * y) (by simp) (by simpa only [add_comm] using hs)
  · exact hright (c * (x * y) + a) (by simp) (by simpa only [add_comm] using hs)

private theorem pell_positive_period {D : ℤ} (a : Pell.Solution₁ D) (M : ℕ) [NeZero M] :
    ∃ n : ℕ, 0 < n ∧ (((a ^ n).x : ℤ) : ZMod M) = 1 ∧
      (((a ^ n).y : ℤ) : ZMod M) = 0 := by
  let f (i : ℕ) : ZMod M × ZMod M := (↑(a ^ i).x, ↑(a ^ i).y)
  have hper {i j : ℕ} (hij : i < j) (he : f i = f j) :
      ∃ n : ℕ, 0 < n ∧ (((a ^ n).x : ℤ) : ZMod M) = 1 ∧
        (((a ^ n).y : ℤ) : ZMod M) = 0 := by
    have hX : (((a ^ i).x : ℤ) : ZMod M) = ↑(a ^ j).x := congrArg Prod.fst he
    have hY : (((a ^ i).y : ℤ) : ZMod M) = ↑(a ^ j).y := congrArg Prod.snd he
    have hm : a ^ (j - i) = a ^ j * (a ^ i)⁻¹ := by
      conv_rhs => rw [show j = j - i + i by omega, pow_add]
      simp
    have hn := congrArg (fun z : ℤ => (z : ZMod M)) (a ^ i).prop
    push_cast at hn
    refine ⟨j - i, by omega, ?_, ?_⟩
    · rw [hm, Pell.Solution₁.x_mul, Pell.Solution₁.x_inv, Pell.Solution₁.y_inv]
      push_cast
      rw [← hX, ← hY]
      linear_combination hn
    · rw [hm, Pell.Solution₁.y_mul, Pell.Solution₁.x_inv, Pell.Solution₁.y_inv]
      push_cast
      rw [← hX, ← hY]
      ring
  obtain ⟨i, j, hne, he⟩ := Finite.exists_ne_map_eq_of_infinite f
  rcases lt_or_gt_of_ne hne with h | h
  · exact hper h he
  · exact hper h he.symm

/-- A positive Pell solution can be lifted arbitrarily far while preserving
both coordinate residues modulo a prescribed positive modulus. -/
theorem pell_lift_same_residue {D k₀ l₀ M : ℕ} (hD : 0 < D) (hM : 0 < M)
    (hk₀ : 1 < k₀) (hl₀ : 0 < l₀) (he : k₀ ^ 2 = D * l₀ ^ 2 + 1) (N : ℕ) :
    ∃ k l : ℕ, N < k ∧ 0 < l ∧ k ^ 2 = D * l ^ 2 + 1 ∧
      k ≡ k₀ [MOD M] ∧ l ≡ l₀ [MOD M] := by
  letI : NeZero M := ⟨hM.ne'⟩
  have heZ : (k₀ : ℤ) ^ 2 = (D : ℤ) * (l₀ : ℤ) ^ 2 + 1 := by exact_mod_cast he
  let a := Pell.Solution₁.mk (d := (D : ℤ)) (k₀ : ℤ) (l₀ : ℤ) (by linarith)
  have hax : 0 < a.x := by change (0 : ℤ) < (k₀ : ℤ); omega
  have hay : 0 < a.y := by change (0 : ℤ) < (l₀ : ℤ); omega
  obtain ⟨n, hn, hX, hY⟩ := pell_positive_period a M
  let v := a ^ n
  have hvx : 0 < v.x := Pell.Solution₁.x_pow_pos hax _
  have hvy : 0 < v.y := by
    change 0 < (a ^ n).y
    cases n with
    | zero => omega
    | succ j => exact Pell.Solution₁.y_pow_succ_pos hax hay j
  have hvx' : 1 < v.x := by
    have hpos : 0 < (D : ℤ) * v.y ^ 2 := by positivity
    have he' := v.prop_x
    by_contra! h
    have hv1 : v.x = 1 := by omega
    rw [hv1] at he'
    norm_num at he'
    omega
  have hg (B : ℕ) : ∃ w : Pell.Solution₁ (D : ℤ), (B : ℤ) < w.x ∧ 0 < w.y ∧
      (w.x : ZMod M) = (a.x : ZMod M) ∧ (w.y : ZMod M) = (a.y : ZMod M) := by
    induction B with
    | zero => exact ⟨a, hax, hay, rfl, rfl⟩
    | succ B ih =>
      obtain ⟨w, hw, hwy, hwX, hwY⟩ := ih
      have hwx : 0 < w.x := by omega
      refine ⟨w * v, ?_, Pell.Solution₁.y_mul_pos hwx hwy hvx hvy, ?_, ?_⟩
      · rw [Pell.Solution₁.x_mul]
        push_cast
        have hh := mul_lt_mul_of_pos_left hvx' hwx
        have ha : 0 ≤ (D : ℤ) * (w.y * v.y) := by positivity
        simp only [mul_one] at hh
        omega
      · rw [Pell.Solution₁.x_mul]
        push_cast
        change (v.x : ZMod M) = 1 at hX
        change (v.y : ZMod M) = 0 at hY
        rw [hX, hY, mul_one, mul_zero, mul_zero, add_zero, hwX]
      · rw [Pell.Solution₁.y_mul]
        push_cast
        change (v.x : ZMod M) = 1 at hX
        change (v.y : ZMod M) = 0 at hY
        rw [hX, hY, mul_one, mul_zero, zero_add, hwY]
  obtain ⟨w, hw, hw0, hwX, hwY⟩ := hg N
  let k := w.x.toNat
  let l := w.y.toNat
  have hkZ : (k : ℤ) = w.x := Int.toNat_of_nonneg (by omega)
  have hlZ : (l : ℤ) = w.y := Int.toNat_of_nonneg hw0.le
  have hwZ : (k : ℤ) ^ 2 = (D : ℤ) * (l : ℤ) ^ 2 + 1 := by
    rw [hkZ, hlZ, w.prop_x, add_comm]
  refine ⟨k, l, by omega, by omega, by exact_mod_cast hwZ, ?_, ?_⟩
  · apply (ZMod.natCast_eq_natCast_iff k k₀ M).mp
    push_cast [← hkZ] at hwX
    simpa [a] using hwX
  · apply (ZMod.natCast_eq_natCast_iff l l₀ M).mp
    push_cast [← hlZ] at hwY
    simpa [a] using hwY

private theorem coprime_quotient_of_modEq_square {x q : ℕ} (hq : 0 < q)
    (h : x ≡ q [MOD q ^ 2]) : ∃ c : ℕ, x = q * c ∧ c.Coprime q := by
  have hmod := h.of_dvd (show q ∣ q ^ 2 from by rw [pow_two]; exact Nat.dvd_mul_right q q)
  obtain ⟨c, hc⟩ := (hmod.dvd_iff (dvd_refl q)).mpr (dvd_refl q)
  have hm : q * c ≡ q * 1 [MOD q * q] := by simpa [← hc, pow_two] using h
  have he : c ≡ 1 [MOD q] := Nat.ModEq.mul_left_cancel' hq.ne' hm
  refine ⟨c, hc, ?_⟩
  change c.gcd q = 1
  rw [he.gcd_eq, Nat.gcd_one_left]

private theorem pell_lift_preserves_internal_factors_mod {D b k₀ l₀ R : ℕ}
    (hD : 0 < D) (hb : 0 < b) (hR : 0 < R)
    (hl₀ : 0 < l₀) (he : k₀ ^ 2 = 4 * D * l₀ ^ 2 + 1) (N : ℕ) :
    ∃ k l a c : ℕ, N < k ∧ 0 < l ∧ k ^ 2 = 4 * D * l ^ 2 + 1 ∧
      1 < k₀ * b - l₀ ∧ 1 < a ∧ 1 < c ∧
      k * b - l = (k₀ * b - l₀) * a ∧ k * b + l = (k₀ * b + l₀) * c ∧
      a.Coprime (k₀ * b - l₀) ∧ c.Coprime (k₀ * b + l₀) ∧
      k ≡ k₀ [MOD R] ∧ l ≡ l₀ [MOD R] := by
  have hlk {k l : ℕ} (h : k ^ 2 = 4 * D * l ^ 2 + 1) : 2 * l < k := by
    by_contra hc
    have hm := Nat.pow_le_pow_left (show k ≤ 2 * l by omega) 2
    have hb' := Nat.mul_le_mul_right (l ^ 2) (show 4 ≤ 4 * D by omega)
    nlinarith only [h, hm, hb']
  have hk₀ : 1 < k₀ := by have := hlk he; omega
  let X := k₀ * b - l₀
  let Y := k₀ * b + l₀
  have hkb (k : ℕ) : k ≤ k * b := by
    simpa only [mul_one] using Nat.mul_le_mul_left k (show 1 ≤ b from hb)
  have hX : 1 < X := by dsimp [X]; have := hkb k₀; have := hlk he; omega
  have hY : 1 < Y := by dsimp [Y]; have := hkb k₀; omega
  let M := R * (X ^ 2 * Y ^ 2)
  have hM : 0 < M := by dsimp [M]; positivity
  have hRD : R ∣ M := Nat.dvd_mul_right R _
  have hXYD : X ^ 2 * Y ^ 2 ∣ M := Nat.dvd_mul_left _ R
  obtain ⟨k, l, hN, hl, hk, hkM, hlM⟩ :=
    pell_lift_same_residue (show 0 < 4 * D by omega) hM hk₀ hl₀ he (2 * (N + X + Y))
  have hxB : X < k * b - l := by have := hlk hk; have := hkb k; omega
  have hyB : Y < k * b + l := by have := hkb k; omega
  have hxm : k * b - l ≡ X [MOD M] := by
    apply Nat.ModEq.add_right_cancel hlM
    rw [Nat.sub_add_cancel (by have := hlk hk; have := hkb k; omega)]
    change k * b ≡ k₀ * b - l₀ + l₀ [MOD M]
    rw [Nat.sub_add_cancel (by have := hlk he; have := hkb k₀; omega)]
    exact hkM.mul_right b
  have hym : k * b + l ≡ Y [MOD M] := (hkM.mul_right b).add hlM
  obtain ⟨a, ha, hac⟩ := coprime_quotient_of_modEq_square
    (show 0 < X by omega) (hxm.of_dvd ((Nat.dvd_mul_right (X ^ 2) (Y ^ 2)).trans hXYD))
  obtain ⟨c, hc, hcc⟩ := coprime_quotient_of_modEq_square
    (show 0 < Y by omega) (hym.of_dvd ((Nat.dvd_mul_left (Y ^ 2) (X ^ 2)).trans hXYD))
  have hA : 1 < a := by
    by_contra hh
    have hle := Nat.mul_le_mul_left X (show a ≤ 1 by omega)
    rw [mul_one, ← ha] at hle
    omega
  have hC : 1 < c := by
    by_contra hh
    have hle := Nat.mul_le_mul_left Y (show c ≤ 1 by omega)
    rw [mul_one, ← hc] at hle
    omega
  exact ⟨k, l, a, c, by omega, hl, hk, hX, hA, hC, ha, hc, hac, hcc,
    hkM.of_dvd hRD, hlM.of_dvd hRD⟩

/-- For a fixed Pell seed, both displayed blocks can be made arbitrarily
large while keeping the entire old blocks as coprime proper factors. -/
theorem pell_lift_preserves_internal_factors {D b k₀ l₀ : ℕ} (hD : 0 < D) (hb : 0 < b)
    (hl₀ : 0 < l₀) (he : k₀ ^ 2 = 4 * D * l₀ ^ 2 + 1) (N : ℕ) :
    ∃ k l a c : ℕ, N < k ∧ 0 < l ∧ k ^ 2 = 4 * D * l ^ 2 + 1 ∧
      1 < k₀ * b - l₀ ∧ 1 < a ∧ 1 < c ∧
      k * b - l = (k₀ * b - l₀) * a ∧ k * b + l = (k₀ * b + l₀) * c ∧
      a.Coprime (k₀ * b - l₀) ∧ c.Coprime (k₀ * b + l₀) := by
  obtain ⟨k, l, a, c, hkN, hl, hk, hX, ha, hc, hx, hy, hax, hcy, _⟩ :=
    pell_lift_preserves_internal_factors_mod hD hb (show 0 < 1 by decide) hl₀ he N
  exact ⟨k, l, a, c, hkN, hl, hk, hX, ha, hc, hx, hy, hax, hcy⟩

private theorem pell_seed_mod_identity {D k₀ l₀ R : ℕ} (hR : 0 < R)
    (hk₀ : 1 < k₀) (hl₀ : 0 < l₀) (he : k₀ ^ 2 = D * l₀ ^ 2 + 1) :
    ∃ k l : ℕ, 0 < k ∧ 0 < l ∧ k ^ 2 = D * l ^ 2 + 1 ∧
      k ≡ 1 [MOD R] ∧ l ≡ 0 [MOD R] := by
  letI : NeZero R := ⟨hR.ne'⟩
  have heZ : (k₀ : ℤ) ^ 2 = (D : ℤ) * (l₀ : ℤ) ^ 2 + 1 := by exact_mod_cast he
  let a := Pell.Solution₁.mk (d := (D : ℤ)) (k₀ : ℤ) (l₀ : ℤ) (by linarith)
  have hax : 0 < a.x := by change (0 : ℤ) < (k₀ : ℤ); omega
  have hay : 0 < a.y := by change (0 : ℤ) < (l₀ : ℤ); omega
  obtain ⟨n, hn, hX, hY⟩ := pell_positive_period a R
  let v := a ^ n
  have hvx : 0 < v.x := Pell.Solution₁.x_pow_pos hax _
  have hvy : 0 < v.y := by
    change 0 < (a ^ n).y
    cases n with
    | zero => omega
    | succ j => exact Pell.Solution₁.y_pow_succ_pos hax hay j
  let k := v.x.toNat
  let l := v.y.toNat
  have hkZ : (k : ℤ) = v.x := Int.toNat_of_nonneg hvx.le
  have hlZ : (l : ℤ) = v.y := Int.toNat_of_nonneg hvy.le
  have hV : (k : ℤ) ^ 2 = (D : ℤ) * (l : ℤ) ^ 2 + 1 := by
    rw [hkZ, hlZ, v.prop_x, add_comm]
  refine ⟨k, l, by omega, by omega, by exact_mod_cast hV, ?_, ?_⟩
  · apply (ZMod.natCast_eq_natCast_iff k 1 R).mp
    change (v.x : ZMod R) = 1 at hX
    push_cast [← hkZ] at hX
    simpa using hX
  · apply (ZMod.natCast_eq_natCast_iff l 0 R).mp
    change (v.y : ZMod R) = 0 at hY
    push_cast [← hlZ] at hY
    simpa using hY

/-- The two Pell blocks can simultaneously have arbitrarily many distinct
prime factors, all larger than a prescribed bound. -/
theorem pell_blocks_with_many_large_prime_factors {D k₀ l₀ : ℕ} (hD : 0 < D)
    (hk₀ : 1 < k₀) (hl₀ : 0 < l₀) (he : k₀ ^ 2 = 4 * D * l₀ ^ 2 + 1)
    (B C N : ℕ) :
    ∃ k l : ℕ, N < k ∧ 0 < l ∧ k ^ 2 = 4 * D * l ^ 2 + 1 ∧
      C ≤ (k - l).primeFactors.card ∧ C ≤ (k + l).primeFactors.card ∧
      ∀ q ∈ (k - l).primeFactors ∪ (k + l).primeFactors, B < q := by
  let R := B.factorial
  have hR : 0 < R := Nat.factorial_pos B
  obtain ⟨a, b, ha, hb, hab, haR, hbR⟩ := pell_seed_mod_identity hR hk₀ hl₀ he
  obtain ⟨a', b', ha'N, hb'0, hab', ha'R, hb'R⟩ :=
    pell_lift_same_residue (show 0 < 4 * D by omega) hR
      (show 1 < a by
        by_contra hc
        have hle := Nat.pow_le_pow_left (show a ≤ 1 by omega) 2
        nlinarith only [hle, hab, Nat.mul_pos (show 0 < 4 * D by omega) (pow_pos hb 2)])
      hb hab N
  have hi (c : ℕ) : ∃ k l : ℕ, N < k ∧ 0 < l ∧ k ^ 2 = 4 * D * l ^ 2 + 1 ∧
      c ≤ (k - l).primeFactors.card ∧ c ≤ (k + l).primeFactors.card ∧
      k ≡ 1 [MOD R] ∧ l ≡ 0 [MOD R] := by
    induction c with
    | zero => exact ⟨a', b', ha'N, hb'0, hab', Nat.zero_le _, Nat.zero_le _,
        ha'R.trans haR, hb'R.trans hbR⟩
    | succ c ih =>
      obtain ⟨k, l, _, hl, hk, hX, hY, hkR, hlR⟩ := ih
      obtain ⟨u, v, a, b, hu, hv, huv, _, ha, hb, hx, hy, hax, hby, huR, hvR⟩ :=
        pell_lift_preserves_internal_factors_mod hD (show 0 < 1 by decide) hR hl hk N
      simp only [mul_one] at hx hy hax hby
      refine ⟨u, v, hu, hv, huv, ?_, ?_, huR.trans hkR, hvR.trans hlR⟩
      · rw [hx, hax.symm.primeFactors_mul, Finset.card_union_of_disjoint hax.symm.disjoint_primeFactors]
        have he := Finset.card_pos.mpr (Nat.nonempty_primeFactors.mpr ha)
        omega
      · rw [hy, hby.symm.primeFactors_mul, Finset.card_union_of_disjoint hby.symm.disjoint_primeFactors]
        have he := Finset.card_pos.mpr (Nat.nonempty_primeFactors.mpr hb)
        omega
  obtain ⟨k, l, hkN, hl, hk, hX, hY, hkR, hlR⟩ := hi C
  have hkl : l ≤ k := by
    by_contra h
    have hle := Nat.pow_le_pow_left (show k ≤ l by omega) 2
    have hD' := Nat.mul_le_mul_right (l ^ 2) (show 1 ≤ 4 * D by omega)
    rw [one_mul] at hD'
    omega
  have hx : k - l ≡ 1 [MOD R] := by
    apply Nat.ModEq.add_right_cancel hlR
    simpa [Nat.sub_add_cancel hkl] using hkR
  have hy : k + l ≡ 1 [MOD R] := by simpa using hkR.add hlR
  refine ⟨k, l, hkN, hl, hk, hX, hY, ?_⟩
  intro q hq
  have havoid {m : ℕ} (hm : m ≡ 1 [MOD R]) (hq : q ∈ m.primeFactors) : B < q := by
    have ⟨hqp, hqd, _⟩ := Nat.mem_primeFactors.mp hq
    by_contra h
    have hd : q ∣ R := Nat.dvd_factorial hqp.pos (Nat.le_of_not_gt h)
    exact hqp.not_dvd_one (((hm.of_dvd hd).dvd_iff (dvd_refl q)).mp hqd)
  rcases Finset.mem_union.mp hq with h | h
  · exact havoid hx h
  · exact havoid hy h

/-- Factor-rich Pell modulators exist for each individual prime in the
residual range; this does not assert a factor-pair match. -/
theorem prime_pell_modulators23_with_many_large_prime_factors {p : ℕ}
    (hp : p.Prime) (h25 : 25 < p) (hp4 : p % 4 = 1) (B C N : ℕ) :
    ∃ k l : ℕ, N < 23 * k ^ 2 ∧ (23 * k ^ 2) % 4 = 3 ∧ 0 < l ∧ l < k ∧
      p * (23 * k ^ 2) + 1 = (23 * p + 1) * ((k - l) * (k + l)) ∧
      C ≤ (k - l).primeFactors.card ∧ C ≤ (k + l).primeFactors.card ∧
      ∀ q ∈ (k - l).primeFactors ∪ (k + l).primeFactors, B < q := by
  let D := (23 * p + 1) / 4
  have hD : 4 * D = 23 * p + 1 := by dsimp [D]; omega
  have hD0 : 0 < D := by omega
  have hns : ¬ IsSquare ((23 * p + 1 : ℕ) : ℤ) := by
    push_cast
    exact prime_large_nonsquare_23p_plus_one hp h25
  obtain ⟨k₀, l₀, hk₀, hl₀, he⟩ :=
    exists_nat_pell_gt (show 0 < 23 * p + 1 by omega) hns 1
  have he' : k₀ ^ 2 = 4 * D * l₀ ^ 2 + 1 := by rw [hD]; exact he
  obtain ⟨k, l, hkN, hl, hk, hX, hY, hq⟩ :=
    pell_blocks_with_many_large_prime_factors hD0 hk₀ hl₀ he' B C N
  have hlt : l < k := by
    by_contra h
    have hle := Nat.pow_le_pow_left (show k ≤ l by omega) 2
    have hD' := Nat.mul_le_mul_right (l ^ 2) (show 1 ≤ 4 * D by omega)
    rw [one_mul] at hD'
    omega
  have hk4 : k ^ 2 % 4 = 1 := by
    rw [hk, show 4 * D * l ^ 2 = 4 * (D * l ^ 2) by ring]
    omega
  have hs4 : (23 * k ^ 2) % 4 = 3 := by rw [Nat.mul_mod 23 (k ^ 2) 4, hk4]
  have hbound : N < 23 * k ^ 2 := by
    have hx : k ≤ k ^ 2 := by
      simpa [pow_two] using Nat.mul_le_mul_right k (show 1 ≤ k by omega)
    omega
  have hm : 4 * D * (1 : ℕ) ^ 2 = 23 * p + 1 := by simpa using hD
  have hf := pell_modulator_factorization hm hk (by simpa using hlt.le : l ≤ k * 1)
  exact ⟨k, l, hbound, hs4, hl, hlt, by simpa only [hD, mul_one] using hf, hX, hY, hq⟩

end SignedFactors23

private theorem prime_21425019841 : Nat.Prime 21425019841 := by
  apply lucas_primality _ (47 : ZMod 21425019841)
  · reduce_mod_char
  · intro q hq hd
    change q ∣ ([2, 2, 2, 2, 2, 2, 3, 3, 5, 7, 89, 11941] : List ℕ).prod at hd
    obtain ⟨a, ha, hqa⟩ := ((Nat.prime_iff.mp hq).dvd_prod_iff).mp hd
    have haP : a.Prime := by
      simp at ha
      rcases ha with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
    have he : q = a := (haP.eq_one_or_self_of_dvd q hqa).resolve_left hq.ne_one
    subst q
    simp at ha
    rcases ha with rfl | rfl | rfl | rfl | rfl | rfl <;> reduce_mod_char <;> decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem pellModulator23_on_modular_survivor :
    (21425019841 : ℕ).Prime ∧ 21425019841 % 840 = 1 ∧
      RemainingAfterMod17And19And23 21425019841 ∧
      Modulator23Obstruction ((23 * 21425019841 + 1) / 24) ∧
      PellModulator23Witness 21425019841 ∧ ES 21425019841 := by
  have hp := prime_21425019841
  have hw : PellModulator23Witness 21425019841 :=
    ⟨143291, 5, 1, 13, 2862, by decide, by decide, by decide, by decide, by decide,
      by decide, by decide, by decide⟩
  have hs : RemainingAfterMod17And19And23 21425019841 := by
    unfold RemainingAfterMod17And19And23 RemainingAfterMod17And19 RemainingAfterMod17Lift
    decide
  refine ⟨hp, by decide, hs, ?_, hw, ES_of_pellModulator23Witness hp (by decide) hw⟩
  apply Or.inl
  intro d hd
  change d ∣ 143291 * 143291 at hd
  obtain ⟨i, j, hi, hj, rfl⟩ := exists_dvd_and_dvd_of_dvd_mul hd
  have hq : Nat.Prime 143291 := by norm_num
  rcases hq.eq_one_or_self_of_dvd i hi with rfl | rfl <;>
    rcases hq.eq_one_or_self_of_dvd j hj with rfl | rfl <;> decide

private theorem prime_3359322389809 : Nat.Prime 3359322389809 := by
  apply lucas_primality _ (31 : ZMod 3359322389809)
  · reduce_mod_char
  · intro q hq hd
    change q ∣ ([2, 2, 2, 2, 3, 3, 7, 7, 11, 47, 173, 5323] : List ℕ).prod at hd
    obtain ⟨a, ha, hqa⟩ := ((Nat.prime_iff.mp hq).dvd_prod_iff).mp hd
    have haP : a.Prime := by
      simp at ha
      rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
    have he : q = a := (haP.eq_one_or_self_of_dvd q hqa).resolve_left hq.ne_one
    subst q
    simp at ha
    rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> reduce_mod_char <;> decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem weightedPellModulator23_on_nonsquare_survivor :
    (3359322389809 : ℕ).Prime ∧ 3359322389809 % 840 = 169 ∧
      RemainingAfterMod17And19And23 3359322389809 ∧
      Modulator23Obstruction ((23 * 3359322389809 + 1) / 24) ∧
      ¬ PellModulator23Witness 3359322389809 ∧
      WeightedPellModulator23Witness 3359322389809 ∧ ES 3359322389809 := by
  have hp := prime_3359322389809
  have hw : WeightedPellModulator23Witness 3359322389809 :=
    ⟨1807, 42209, 833, 4, 2154, 47876187, by decide, by decide, by decide, by decide,
      by decide, by decide, by decide, by decide⟩
  have hs : RemainingAfterMod17And19And23 3359322389809 := by
    unfold RemainingAfterMod17And19And23 RemainingAfterMod17And19 RemainingAfterMod17Lift
    decide
  refine ⟨hp, by decide, hs, ?_, ?_, hw, ES_of_weightedPellModulator23Witness hp (by decide) hw⟩
  · apply Or.inl
    intro d hd
    change d ∣ ([13, 139, 42209, 42209] : List ℕ).prod at hd
    have hm := mem_primeSubproducts_of_dvd_prod (qs := [13, 139, 42209, 42209])
      (by intro q hq; simp at hq; rcases hq with rfl | rfl | rfl <;> norm_num) hd
    have htable : ∀ x : ZMod 23, x ≠ 0 → x.val ∈
        [1, 2, 3, 4, 6, 8, 9, 12, 13, 16, 18] → SquareResidue23 x := by decide
    have hc : (primeSubproducts [13, 139, 42209, 42209]).all
        (fun x => ([1, 2, 3, 4, 6, 8, 9, 12, 13, 16, 18] : List ℕ).contains (x % 23)) =
          true := by decide
    have hdmod := List.contains_iff_mem.mp (List.all_eq_true.mp hc d hm)
    apply htable
    · intro h0
      have hz : d % 23 = 0 := by
        simpa only [ZMod.val_natCast] using congrArg ZMod.val h0
      rw [hz] at hdmod
      exact (by decide : 0 ∉ ([1, 2, 3, 4, 6, 8, 9, 12, 13, 16, 18] : List ℕ)) hdmod
    · simpa only [ZMod.val_natCast] using hdmod
  · rintro ⟨b, k, l, u, t, hb, _⟩
    have hsq : b ^ 2 = 3219350623567 := by omega
    by_cases hl : b ≤ 1794254
    · have hle := Nat.pow_le_pow_left hl 2
      rw [hsq] at hle
      exact (by decide : ¬ 3219350623567 ≤ (1794254 : ℕ) ^ 2) hle
    · have hle := Nat.pow_le_pow_left (show 1794255 ≤ b by omega) 2
      rw [hsq] at hle
      exact (by decide : ¬ (1794255 : ℕ) ^ 2 ≤ 3219350623567) hle

private theorem squarefree_169051 : Squarefree (169051 : ℕ) := by
  change Squarefree ((71 : ℕ) * 2381)
  exact (Nat.squarefree_mul (by decide)).mpr
    ⟨(show Nat.Prime 71 by norm_num).squarefree, (show Nat.Prime 2381 by norm_num).squarefree⟩

private theorem no_weightedPellModulator23_176401 :
    ¬ WeightedPellModulator23Witness 176401 := by
  rintro ⟨d, b, k, l, u, t, hm, hk, hl0, hl, hu, ht, hD, hS⟩
  rw [mul_assoc] at hm
  have hm' : d * b ^ 2 = 169051 := by omega
  have hb : b = 1 := Nat.isUnit_iff.mp (squarefree_169051 b
    ⟨d, by rw [← hm', pow_two]; ring⟩)
  subst b
  simp only [one_pow, mul_one] at hm' hl hD
  subst d
  have hdiv : 4 * (u * t) ∣ (23 * (176401 : ℕ) + 1) * ((k - l) * (k + l)) := by
    convert Nat.mul_dvd_mul_left 4 hD using 1
    ring
  have hk' : k ^ 2 = (23 * (176401 : ℕ) + 1) * l ^ 2 + 1 := hk
  have hcap := direct_pell_modulator23_search_bound (by decide) hk' hl hu ht hdiv hS
  have hL : l < 11 := by
    by_contra hn
    have hle := Nat.pow_le_pow_left (Nat.le_of_not_gt hn) 2
    change (121 : ℕ) ≤ l ^ 2 at hle
    omega
  let lo (i : Fin 11) : ℕ :=
    [1, 2014, 4028, 6042, 8057, 10071, 12085, 14099, 16114, 18128, 20142].getD i.val 0
  have htable : ∀ i : Fin 11, 0 < i.val →
      (lo i) ^ 2 < 4057224 * i.val ^ 2 + 1 ∧
      4057224 * i.val ^ 2 + 1 < (lo i + 1) ^ 2 := by decide
  obtain ⟨hlo, hhi⟩ := htable ⟨l, hL⟩ hl0
  change (lo ⟨l, hL⟩) ^ 2 < 4057224 * l ^ 2 + 1 at hlo
  change 4057224 * l ^ 2 + 1 < (lo ⟨l, hL⟩ + 1) ^ 2 at hhi
  have hh : 4057224 * l ^ 2 + 1 = k ^ 2 := hk'.symm
  rw [hh] at hlo hhi
  by_cases hle : k ≤ lo ⟨l, hL⟩
  · exact (not_le_of_gt hlo) (Nat.pow_le_pow_left hle 2)
  · exact (not_le_of_gt hhi) (Nat.pow_le_pow_left (show lo ⟨l, hL⟩ + 1 ≤ k by omega) 2)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
/-- The weighted Pell route is not a cover of even the modular survivors
with a modulator-23 obstruction. ED1 resolves this particular survivor. -/
theorem weightedPellModulator23_misses_176401 :
    (176401 : ℕ).Prime ∧ 176401 % 840 = 1 ∧
      RemainingAfterMod17And19And23 176401 ∧
      Modulator23Obstruction ((23 * 176401 + 1) / 24) ∧
      ¬ WeightedPellModulator23Witness 176401 ∧ ES 176401 := by
  have hp : Nat.Prime 176401 := by norm_num
  have hs : RemainingAfterMod17And19And23 176401 := by
    unfold RemainingAfterMod17And19And23 RemainingAfterMod17And19 RemainingAfterMod17Lift
    decide
  refine ⟨hp, by decide, hs, ?_, no_weightedPellModulator23_176401, ?_⟩
  · apply Or.inl
    intro d hd
    change d ∣ (71 : ℕ) * 2381 at hd
    obtain ⟨i, j, hi, hj, rfl⟩ := exists_dvd_and_dvd_of_dvd_mul hd
    rcases (show Nat.Prime 71 by norm_num).eq_one_or_self_of_dvd i hi with rfl | rfl <;>
      rcases (show Nat.Prime 2381 by norm_num).eq_one_or_self_of_dvd j hj with rfl | rfl <;> decide
  · exact ES_of_ed1_divisor 176401 11 241 (by decide) (by decide) (by decide)
      (by decide) (by decide)

private theorem squarefree_483001 : Squarefree (483001 : ℕ) := by
  change Squarefree ((547 : ℕ) * 883)
  exact (Nat.squarefree_mul (by decide)).mpr
    ⟨(show Nat.Prime 547 by norm_num).squarefree, (show Nat.Prime 883 by norm_num).squarefree⟩

private theorem no_weightedPellModulator23_504001 : ¬ WeightedPellModulator23Witness 504001 := by
  rintro ⟨d, b, k, l, u, t, hm, hk, hl0, hl, hu, ht, hD, hS⟩
  rw [mul_assoc] at hm
  have hm' : d * b ^ 2 = 483001 := by omega
  have hb : b = 1 := Nat.isUnit_iff.mp (squarefree_483001 b ⟨d, by rw [← hm', pow_two]; ring⟩)
  subst b
  simp only [one_pow, mul_one] at hm' hl hD
  subst d
  have hdiv : 4 * (u * t) ∣ (23 * (504001 : ℕ) + 1) * ((k - l) * (k + l)) := by
    convert Nat.mul_dvd_mul_left 4 hD using 1
    ring
  have hk' : k ^ 2 = (23 * (504001 : ℕ) + 1) * l ^ 2 + 1 := hk
  have hcap := direct_pell_modulator23_search_bound (by decide) hk' hl hu ht hdiv hS
  have hL : l < 18 := by
    by_contra hn
    have hle := Nat.pow_le_pow_left (Nat.le_of_not_gt hn) 2
    change (324 : ℕ) ≤ l ^ 2 at hle
    omega
  let lo (i : Fin 18) : ℕ :=
    [1, 3404, 6809, 10214, 13618, 17023, 20428, 23832, 27237, 30642, 34047, 37451,
      40856, 44261, 47665, 51070, 54475, 57880].getD i.val 0
  have htable : ∀ i : Fin 18, 0 < i.val →
      (lo i) ^ 2 < 11592024 * i.val ^ 2 + 1 ∧
      11592024 * i.val ^ 2 + 1 < (lo i + 1) ^ 2 := by decide
  obtain ⟨hlo, hhi⟩ := htable ⟨l, hL⟩ hl0
  change (lo ⟨l, hL⟩) ^ 2 < 11592024 * l ^ 2 + 1 at hlo
  change 11592024 * l ^ 2 + 1 < (lo ⟨l, hL⟩ + 1) ^ 2 at hhi
  have hh : 11592024 * l ^ 2 + 1 = k ^ 2 := hk'.symm
  rw [hh] at hlo hhi
  by_cases hle : k ≤ lo ⟨l, hL⟩
  · exact (not_le_of_gt hlo) (Nat.pow_le_pow_left hle 2)
  · exact (not_le_of_gt hhi) (Nat.pow_le_pow_left (show lo ⟨l, hL⟩ + 1 ≤ k by omega) 2)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem signedFactorModulator_on_23_pell_miss :
    (504001 : ℕ).Prime ∧ 504001 % 840 = 1 ∧
      RemainingAfterMod17And19And23 504001 ∧
      Modulator23Obstruction ((23 * 504001 + 1) / 24) ∧
      ¬ WeightedPellModulator23Witness 504001 ∧ SignedFactorModulatorWitness 504001 ∧ ES 504001 := by
  have hp : Nat.Prime 504001 := by norm_num
  have hw : SignedFactorModulatorWitness 504001 := by
    refine ⟨227, 113, 383, 3, 108, [(3, 1), (11, 35), (73, 31)],
      by decide, by decide, by decide, by decide, ?_, by decide, by decide⟩
    intro w hw'
    simp at hw'
    rcases hw' with rfl | rfl | rfl <;> decide
  have hs : RemainingAfterMod17And19And23 504001 := by
    unfold RemainingAfterMod17And19And23 RemainingAfterMod17And19 RemainingAfterMod17Lift
    decide
  refine ⟨hp, by decide, hs, ?_, no_weightedPellModulator23_504001, hw,
    ES_of_signedFactorModulatorWitness hp (by decide) hw⟩
  apply Or.inl
  intro d hd
  change d ∣ (547 : ℕ) * 883 at hd
  obtain ⟨i, j, hi, hj, rfl⟩ := exists_dvd_and_dvd_of_dvd_mul hd
  rcases (show Nat.Prime 547 by norm_num).eq_one_or_self_of_dvd i hi with rfl | rfl <;>
    rcases (show Nat.Prime 883 by norm_num).eq_one_or_self_of_dvd j hj with rfl | rfl <;> decide

private theorem no_weightedPellModulator23_5876641 :
    ¬ WeightedPellModulator23Witness 5876641 := by
  rintro ⟨d, b, k, l, u, t, hm, hk, hl0, hl, hu, ht, hD, hS⟩
  rw [mul_assoc] at hm
  have hm' : d * b ^ 2 = 5631781 := by omega
  have hq : Nat.Prime 5631781 := by norm_num
  have hb : b = 1 := Nat.isUnit_iff.mp (hq.squarefree b
    ⟨d, by rw [← hm', pow_two]; ring⟩)
  subst b
  simp only [one_pow, mul_one] at hm' hl hD
  subst d
  have hdiv : 4 * (u * t) ∣ (23 * (5876641 : ℕ) + 1) * ((k - l) * (k + l)) := by
    convert Nat.mul_dvd_mul_left 4 hD using 1
    ring
  have hk' : k ^ 2 = (23 * (5876641 : ℕ) + 1) * l ^ 2 + 1 := hk
  have hcap := direct_pell_modulator23_search_bound (by decide) hk' hl hu ht hdiv hS
  have hL : l < 61 := by
    by_contra hn
    have hle := Nat.pow_le_pow_left (Nat.le_of_not_gt hn) 2
    change (3721 : ℕ) ≤ l ^ 2 at hle
    omega
  let lo (i : Fin 61) : ℕ :=
    [1, 11625, 23251, 34877, 46503, 58129, 69755, 81381, 93007, 104633, 116259,
     127885, 139511, 151137, 162763, 174389, 186015, 197641, 209267, 220893,
     232519, 244144, 255770, 267396, 279022, 290648, 302274, 313900, 325526,
     337152, 348778, 360404, 372030, 383656, 395282, 406908, 418534, 430160,
     441786, 453412, 465038, 476664, 488289, 499915, 511541, 523167, 534793,
     546419, 558045, 569671, 581297, 592923, 604549, 616175, 627801, 639427,
     651053, 662679, 674305, 685931, 697557].getD i.val 0
  have htable : ∀ i : Fin 61, 0 < i.val →
      (lo i) ^ 2 < 135162744 * i.val ^ 2 + 1 ∧
      135162744 * i.val ^ 2 + 1 < (lo i + 1) ^ 2 := by decide
  obtain ⟨hlo, hhi⟩ := htable ⟨l, hL⟩ hl0
  change (lo ⟨l, hL⟩) ^ 2 < 135162744 * l ^ 2 + 1 at hlo
  change 135162744 * l ^ 2 + 1 < (lo ⟨l, hL⟩ + 1) ^ 2 at hhi
  have hh : 135162744 * l ^ 2 + 1 = k ^ 2 := hk'.symm
  rw [hh] at hlo hhi
  by_cases hle : k ≤ lo ⟨l, hL⟩
  · exact (not_le_of_gt hlo) (Nat.pow_le_pow_left hle 2)
  · exact (not_le_of_gt hhi) (Nat.pow_le_pow_left (show lo ⟨l, hL⟩ + 1 ≤ k by omega) 2)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem adaptivePellEight_on_23_pell_miss :
    (5876641 : ℕ).Prime ∧ 5876641 % 840 = 1 ∧
      RemainingAfterMod17And19And23 5876641 ∧
      Modulator23Obstruction ((23 * 5876641 + 1) / 24) ∧
      ¬ WeightedPellModulator23Witness 5876641 ∧
      AdaptivePellEightWitness 5876641 ∧ ES 5876641 := by
  have hp : Nat.Prime 5876641 := by norm_num
  have hw : AdaptivePellEightWitness 5876641 :=
    ⟨4772, 31, 2, 42127, by decide, by decide, by decide, by decide, by decide, by decide,
      by decide, by decide⟩
  have hs : RemainingAfterMod17And19And23 5876641 := by
    unfold RemainingAfterMod17And19And23 RemainingAfterMod17And19 RemainingAfterMod17Lift
    decide
  refine ⟨hp, by decide, hs, ?_, no_weightedPellModulator23_5876641, hw,
    ES_of_adaptivePellEightWitness hp (by decide) hw⟩
  apply Or.inl
  intro d hd
  change d ∣ 5631781 at hd
  rcases (show Nat.Prime 5631781 by norm_num).eq_one_or_self_of_dvd d hd with rfl | rfl <;> decide

private theorem prime_37346401 : Nat.Prime 37346401 := by
  apply lucas_primality _ (59 : ZMod 37346401)
  · reduce_mod_char
  · intro q hq hd
    change q ∣ ([2, 2, 2, 2, 2, 3, 3, 3, 5, 5, 7, 13, 19] : List ℕ).prod at hd
    obtain ⟨a, ha, hqa⟩ := ((Nat.prime_iff.mp hq).dvd_prod_iff).mp hd
    have haP : a.Prime := by
      simp at ha
      rcases ha with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
    have he : q = a := (haP.eq_one_or_self_of_dvd q hqa).resolve_left hq.ne_one
    subst q
    simp at ha
    rcases ha with rfl | rfl | rfl | rfl | rfl | rfl <;> reduce_mod_char <;> decide

private theorem prime_35790301 : Nat.Prime 35790301 := by
  apply lucas_primality _ (2 : ZMod 35790301)
  · reduce_mod_char
  · intro q hq hd
    change q ∣ ([2, 2, 3, 3, 5, 5, 7, 13, 19, 23] : List ℕ).prod at hd
    obtain ⟨a, ha, hqa⟩ := ((Nat.prime_iff.mp hq).dvd_prod_iff).mp hd
    have haP : a.Prime := by
      simp at ha
      rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
    have he : q = a := (haP.eq_one_or_self_of_dvd q hqa).resolve_left hq.ne_one
    subst q
    simp at ha
    rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> reduce_mod_char <;> decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private theorem no_weightedPellModulator23_37346401 :
    ¬ WeightedPellModulator23Witness 37346401 := by
  rintro ⟨d, b, k, l, u, t, hm, hk, hl0, hl, hu, ht, hD, hS⟩
  rw [mul_assoc] at hm
  have hm' : d * b ^ 2 = 35790301 := by omega
  have hb : b = 1 := Nat.isUnit_iff.mp (prime_35790301.squarefree b
    ⟨d, by rw [← hm', pow_two]; ring⟩)
  subst b
  simp only [one_pow, mul_one] at hm' hl hD
  subst d
  have hdiv : 4 * (u * t) ∣ (23 * (37346401 : ℕ) + 1) * ((k - l) * (k + l)) := by
    convert Nat.mul_dvd_mul_left 4 hD using 1
    ring
  have hk' : k ^ 2 = (23 * (37346401 : ℕ) + 1) * l ^ 2 + 1 := hk
  have hcap := direct_pell_modulator23_search_bound (by decide) hk' hl hu ht hdiv hS
  have hL : l < 154 := by
    by_contra hn
    have hle := Nat.pow_le_pow_left (Nat.le_of_not_gt hn) 2
    change (23716 : ℕ) ≤ l ^ 2 at hle
    omega
  let lo (i : Fin 154) : ℕ := 29308142622 * i.val / 1000000
  have htable : ∀ i : Fin 154, 0 < i.val →
      (lo i) ^ 2 < 858967224 * i.val ^ 2 + 1 ∧
      858967224 * i.val ^ 2 + 1 < (lo i + 1) ^ 2 := by decide
  obtain ⟨hlo, hhi⟩ := htable ⟨l, hL⟩ hl0
  change (lo ⟨l, hL⟩) ^ 2 < 858967224 * l ^ 2 + 1 at hlo
  change 858967224 * l ^ 2 + 1 < (lo ⟨l, hL⟩ + 1) ^ 2 at hhi
  have hh : 858967224 * l ^ 2 + 1 = k ^ 2 := hk'.symm
  rw [hh] at hlo hhi
  by_cases hle : k ≤ lo ⟨l, hL⟩
  · exact (not_le_of_gt hlo) (Nat.pow_le_pow_left hle 2)
  · exact (not_le_of_gt hhi) (Nat.pow_le_pow_left (show lo ⟨l, hL⟩ + 1 ≤ k by omega) 2)

private def increasingResidues : List ℕ → Bool
  | x :: y :: xs => decide (x < y) && increasingResidues (y :: xs)
  | _ => true

private theorem increasingResidues_sound : ∀ xs : List ℕ,
    increasingResidues xs = true → xs.Chain' (· < ·)
  | [] => fun _ => by simp
  | [_] => fun _ => by simp
  | x :: y :: xs => by
    intro h
    simp only [increasingResidues, Bool.and_eq_true, decide_eq_true_eq] at h
    exact List.Chain'.cons h.1 (increasingResidues_sound (y :: xs) h.2)

private def noOppositeSubproductResidues (qs : List ℕ) (s : ℕ) : Bool :=
  let ds := (primeSubproducts qs).dedup
  let pos := ds.map (· % s)
  let neg := ds.map (fun x => (s - x % s) % s)
  increasingResidues (List.insertionSort (· ≤ ·) (pos ++ neg))

private theorem no_factor_pair_of_subproduct_residues {s u t : ℕ} {qs : List ℕ}
    (hpr : ∀ q ∈ qs, q.Prime) (hu : u ∣ qs.prod) (ht : t ∣ qs.prod)
    (hs : 0 < s) (h : noOppositeSubproductResidues qs s = true) :
    ¬ s ∣ u + t := by
  let ds := (primeSubproducts qs).dedup
  let pos := ds.map (· % s)
  let neg := ds.map (fun x => (s - x % s) % s)
  have hU : u ∈ ds := List.mem_dedup.mpr (mem_primeSubproducts_of_dvd_prod hpr hu)
  have hT : t ∈ ds := List.mem_dedup.mpr (mem_primeSubproducts_of_dvd_prod hpr ht)
  have hsorted : (List.insertionSort (· ≤ ·) (pos ++ neg)).Nodup :=
    (List.chain'_iff_pairwise.mp (increasingResidues_sound _ h)).imp (fun hlt => ne_of_lt hlt)
  have hnd : (pos ++ neg).Nodup := (List.perm_insertionSort (· ≤ ·) _).nodup_iff.mp hsorted
  have hdis := List.disjoint_left.mp (List.disjoint_of_nodup_append hnd)
  intro hd
  have htlt := Nat.mod_lt t hs
  have hult := Nat.mod_lt u hs
  have hmod : (u % s + t % s) % s = 0 := by
    rw [← Nat.add_mod]
    exact Nat.mod_eq_zero_of_dvd hd
  obtain ⟨q, heq⟩ := Nat.dvd_of_mod_eq_zero hmod
  have hq : q ≤ 1 := by
    by_contra hn
    have hh := Nat.mul_le_mul_left s (show 2 ≤ q by omega)
    rw [← heq] at hh
    omega
  have he : u % s = (s - t % s) % s := by
    interval_cases q
    · simp only [mul_zero] at heq
      have hZ : t % s = 0 := by omega
      rw [hZ, Nat.sub_zero, Nat.mod_self]
      omega
    · rw [mul_one] at heq
      have hh : s - t % s = u % s := by omega
      rw [hh, Nat.mod_mod]
  exact hdis (List.mem_map.mpr ⟨u, hU, rfl⟩) (List.mem_map.mpr ⟨t, hT, he.symm⟩)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem subproduct_cert_2097 :
    noOppositeSubproductResidues [2, 2, 2, 2, 2, 11, 17, 163, 3391, 1430603] 2097 = true := by
  decide

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem subproduct_cert_2799 :
    noOppositeSubproductResidues [2, 7, 7, 13, 571, 99527, 111031] 2799 = true := by
  decide

private theorem subproduct_primes_root1 :
    ∀ q ∈ ([2, 2, 2, 2, 2, 11, 17, 163, 3391, 1430603] : List ℕ), q.Prime := by
  intro q hq
  simp at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num

private theorem subproduct_primes_root2 :
    ∀ q ∈ ([2, 7, 7, 13, 571, 99527, 111031] : List ℕ), q.Prime := by
  intro q hq
  simp at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num

private theorem no_adaptivePellEight_root1 {u t : ℕ}
    (hd : u * t ∣ 2 * ((3 * 16213501 - 1) * (3 * 16213501 + 1))) :
    ¬ 9 * 56311207 ∣ u + t := by
  have hv : 2 * ((3 * 16213501 - 1) * (3 * 16213501 + 1)) =
      ([2, 2, 2, 2, 2, 11, 17, 163, 3391, 1430603] : List ℕ).prod := by
    norm_num [List.prod_cons]
  rw [hv] at hd
  intro hs
  exact no_factor_pair_of_subproduct_residues subproduct_primes_root1
    ((Nat.dvd_mul_right u t).trans hd) ((Nat.dvd_mul_left t u).trans hd)
    (by decide) subproduct_cert_2097 ((by decide : 2097 ∣ 9 * 56311207).trans hs)

private theorem no_adaptivePellEight_root2 {u t : ℕ}
    (hd : u * t ∣ 2 * ((3 * 21132900 - 1) * (3 * 21132900 + 1))) :
    ¬ 9 * 95666399 ∣ u + t := by
  have hv : 2 * ((3 * 21132900 - 1) * (3 * 21132900 + 1)) =
      ([2, 7, 7, 13, 571, 99527, 111031] : List ℕ).prod := by
    norm_num [List.prod_cons]
  rw [hv] at hd
  intro hs
  exact no_factor_pair_of_subproduct_residues subproduct_primes_root2
    ((Nat.dvd_mul_right u t).trans hd) ((Nat.dvd_mul_left t u).trans hd)
    (by decide) subproduct_cert_2799 ((by decide : 2799 ∣ 9 * 95666399).trans hs)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem no_adaptivePellEightWitness_37346401 : ¬ AdaptivePellEightWitness 37346401 := by
  rintro ⟨b, s, u, t, _, hb, _, hm, hu, ht, hd, hs⟩
  have hroot := adaptive_modulator_seed_roots (D := 2) (c := 16213501) (t := 56311207)
    prime_37346401 hb
    (by decide : (16213501 : ℕ) < 37346401) hm
    (by norm_num : 8 * (16213501 : ℕ) ^ 2 = 56311207 * 37346401 + 1)
  rcases hroot with rfl | hroot
  · have hS : s = 56311207 := by omega
    subst s
    exact no_adaptivePellEight_root1 hd hs
  · have hb' : b = 21132900 := by omega
    subst b
    have hS : s = 95666399 := by omega
    subst s
    exact no_adaptivePellEight_root2 hd hs

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
theorem adaptivePell_on_two_pell_misses :
    (37346401 : ℕ).Prime ∧ 37346401 % 840 = 1 ∧
      RemainingAfterMod17And19And23 37346401 ∧
      Modulator23Obstruction ((23 * 37346401 + 1) / 24) ∧
      ¬ WeightedPellModulator23Witness 37346401 ∧ ¬ AdaptivePellEightWitness 37346401 ∧
      AdaptivePellWitness 37346401 ∧ ES 37346401 := by
  have hw : AdaptivePellWitness 37346401 :=
    ⟨3, 5851, 11, 7, 2, 5, 40959, by decide, by decide, by decide, by decide,
      by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩
  have hs : RemainingAfterMod17And19And23 37346401 := by
    unfold RemainingAfterMod17And19And23 RemainingAfterMod17And19 RemainingAfterMod17Lift
    decide
  refine ⟨prime_37346401, by decide, hs, ?_, no_weightedPellModulator23_37346401,
    no_adaptivePellEightWitness_37346401, hw, ES_of_adaptivePellWitness prime_37346401 (by decide) hw⟩
  apply Or.inl
  intro d hd
  change d ∣ 35790301 at hd
  rcases prime_35790301.eq_one_or_self_of_dvd d hd with rfl | rfl <;> decide
/-- In the hard classes, an old factor pair from `23*p+1` cannot be
reused at a different modulator. -/
theorem modulator23_reused_pair_forces_modulator {p u t s : ℕ}
    (hp : p.Prime) (hp5 : p % 5 ≠ 3) (hu : 0 < u) (ht : 0 < t)
    (hs : s % 4 = 3) (hD : 4 * (u * t) ∣ 23 * p + 1)
    (hsD : 4 * (u * t) ∣ s * p + 1) (hS : s ∣ u + t) : s = 23 := by
  let D := 4 * (u * t)
  have hcop : D.Coprime p := by
    apply Nat.Coprime.symm
    apply hp.coprime_iff_not_dvd.mpr
    intro hd
    exact hp.not_dvd_one ((Nat.dvd_add_iff_right (Nat.dvd_mul_left p 23)).mpr (hd.trans hD))
  have hmod : s ≡ 23 [MOD D] := by
    apply Nat.ModEq.cancel_right_of_coprime hcop.gcd_eq_one
    exact Nat.ModEq.add_right_cancel' 1 (hsD.modEq_zero_nat.trans hD.zero_modEq_nat)
  have hsum : u + t ≤ u * t + 1 := by
    have hz : (u : ℤ) + t ≤ (u : ℤ) * t + 1 := by
      nlinarith [mul_nonneg (show (0 : ℤ) ≤ (u : ℤ) - 1 by omega)
        (show (0 : ℤ) ≤ (t : ℤ) - 1 by omega)]
    exact_mod_cast hz
  have hsle := Nat.le_of_dvd (show 0 < u + t by omega) hS
  have hslt : s < D := by
    dsimp [D]
    have hpos := Nat.mul_pos hu ht
    omega
  by_cases h23 : 23 < D
  · change s % D = 23 % D at hmod
    exact (Nat.mod_eq_of_lt hslt).symm.trans (hmod.trans (Nat.mod_eq_of_lt h23))
  · have hs3 : s = 3 := by
      dsimp [D] at h23
      omega
    have hd20 : 4 * (u * t) ∣ 20 := (Nat.modEq_iff_dvd' (by decide : 3 ≤ 23)).mp
      (hs3 ▸ hmod)
    have hut5 : u * t ∣ 5 := Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 4) hd20
    rcases (show Nat.Prime 5 by decide).eq_one_or_self_of_dvd _ hut5 with h | h
    · omega
    · have hh : 5 ∣ 23 * p + 1 := by
        rw [h] at hD
        exact (by decide : 5 ∣ 4 * 5).trans hD
      have hh' := Nat.mod_eq_zero_of_dvd hh
      rw [Nat.add_mod, Nat.mul_mod 23 p 5] at hh'
      omega

theorem modulator23_obstruction_blocks_reused_pairs {p m u t s : ℕ}
    (hp : p.Prime) (hp5 : p % 5 ≠ 3) (hm : 24 * m = 23 * p + 1)
    (h : Modulator23Obstruction m) (hs : s % 4 = 3)
    (hu : 0 < u) (ht : 0 < t) (hd : u * t ∣ 6 * m)
    (hsD : 4 * (u * t) ∣ s * p + 1) : ¬ s ∣ u + t := by
  intro hS
  have hD : 4 * (u * t) ∣ 23 * p + 1 := by
    rw [← hm, show 24 * m = 4 * (6 * m) by ring]
    exact Nat.mul_dvd_mul_left _ hd
  have he := modulator23_reused_pair_forces_modulator hp hp5 hu ht hs hD hsD hS
  rw [he] at hS
  exact modulator23_obstruction_no_pair h
    ((Nat.dvd_mul_right u t).trans hd) ((Nat.dvd_mul_left t u).trans hd) hS

/-- The combination of the forced factors can work without any unit
factor witness at modulator 23. -/
theorem baseSignedFactors23_without_unit_at_23 :
    (400681 : ℕ).Prime ∧ 400681 % 840 = 1 ∧ BaseSignedFactors23 400681 ∧
      ¬ ∃ d : ℕ, d ∣ (23 * 400681 + 1) / 4 ∧ d % 23 = 22 := by
  refine ⟨by norm_num, by decide,
    ⟨37, 5, by decide, by decide, Or.inr ⟨2, 1, by decide, by decide, by decide, by decide⟩⟩, ?_⟩
  rintro ⟨d, hd, h23⟩
  have hd' : d ∣ ([2, 2, 3, 37, 5189] : List ℕ).prod := hd
  have hm := mem_primeSubproducts_of_dvd_prod (qs := [2, 2, 3, 37, 5189])
    (by intro q hq; simp at hq; rcases hq with rfl | rfl | rfl | rfl <;> norm_num) hd'
  have hc : (primeSubproducts [2, 2, 3, 37, 5189]).all (fun d => d % 23 != 22) = true := by decide
  have hbad := List.all_eq_true.mp hc d hm
  simp [h23] at hbad

/-- The signed construction can succeed even when the single-divisor
modulator-23 construction has no candidate. -/
theorem signedFactors23_without_23_divisor :
    (466201 : ℕ).Prime ∧ 466201 % 840 = 1 ∧ SignedFactors23 466201 ∧
      ¬ ∃ t : ℕ, 20 < t ∧ t % 23 = 20 ∧ 12 * t ∣ 23 * 466201 + 1 := by
  refine ⟨by norm_num, by decide,
    ⟨11, 10, [(2, 1), (2, 1), (2, 1), (2, 1), (3, 8)], by decide, by decide,
      by decide, ?_, by decide⟩, ?_⟩
  · intro w hw
    simp at hw
    rcases hw with rfl | rfl <;> decide
  · rintro ⟨t, _, ht23, hd⟩
    have hd' : t ∣ ([2, 2, 2, 2, 11, 5077] : List ℕ).prod := by
      apply Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 12)
      exact hd
    have hmem := mem_primeSubproducts_of_dvd_prod (qs := [2, 2, 2, 2, 11, 5077])
      (by intro q hq; simp at hq; rcases hq with rfl | rfl | rfl <;> norm_num) hd'
    have hall : (primeSubproducts [2, 2, 2, 2, 11, 5077]).all (fun w => w % 23 != 20) = true := by
      decide
    have ht := List.all_eq_true.mp hall t hmem
    simp [ht23] at ht

/-- In the modulator-23 construction, a large offset admits no primitive
unweighted pair unless the recovered cofactor is a multiple of 12. -/
theorem no_23_unweighted_at_offset {r x v : ℕ} (hv : 0 < v)
    (hr : 100 * v ^ 2 < r) (hx : 12 * x + v = 23 * v * r) (hv12 : ¬ 12 ∣ v) :
    ¬ ∃ e f : ℕ, 0 < e ∧ 0 < f ∧ e.Coprime f ∧ e * f ∣ x ∧ r ∣ e + f := by
  have hx0 : 0 < x := by
    by_contra h
    have h' : x = 0 := by omega
    have hle := Nat.mul_le_mul_left (23 * v) (show 1 ≤ r by omega)
    simp [h', mul_one] at hx hle
    omega
  suffices h : ∀ e f : ℕ, 0 < e → e ≤ f → e.Coprime f → e * f ∣ x → r ∣ e + f → False by
    rintro ⟨e, f, he, hf, hc, hd, hs⟩
    rcases le_total e f with hel | hfl
    · exact h e f he hel hc hd hs
    · exact h f e hf hfl hc.symm (by rwa [mul_comm f e]) (by rwa [add_comm f e])
  intro e f he hef hc hd hs
  obtain ⟨k, hk⟩ := hs
  have hk0 : 0 < k := Nat.pos_of_ne_zero (fun z => by simp [z] at hk; omega)
  have hefX : e * f ≤ x := Nat.le_of_dvd hx0 hd
  have hE : e < 4 * v := by
    apply Nat.lt_of_mul_lt_mul_right (a := r)
    nlinarith only [hx, hefX, Nat.mul_le_mul_left e hef,
      Nat.mul_le_mul_left r (show 1 ≤ k by omega), hk,
      Nat.mul_le_mul_left e (show r ≤ e + f by
        rw [hk]; simpa using Nat.mul_le_mul_left r (show 1 ≤ k by omega)),
      Nat.mul_pos hv (show 0 < r by omega)]
  have hfB : v * (k + 23 * e) < f := by
    have h1 : 99 * v ^ 2 < r - v := by
      have hvv : v ≤ v ^ 2 := by
        simpa [pow_two] using Nat.mul_le_mul_left v (show 1 ≤ v by omega)
      omega
    have h2 := Nat.mul_le_mul_right (r - v) (show 1 ≤ k by omega)
    have h3 : v * (23 * e) + e ≤ 96 * v ^ 2 := by
      have hvv : v ≤ v ^ 2 := by
        simpa [pow_two] using Nat.mul_le_mul_left v (show 1 ≤ v by omega)
      nlinarith only [hvv, hE, Nat.mul_le_mul_left (23 * v) hE.le]
    have h4 : k * (r - v) + k * v = r * k := by
      rw [← Nat.mul_add, Nat.sub_add_cancel (by omega : v ≤ r), Nat.mul_comm]
    rw [Nat.mul_add, Nat.mul_comm v k]
    simp only [one_mul] at h2
    omega
  have hfD : f ∣ x := (Nat.dvd_mul_left f e).trans hd
  have hrel : 12 * k * x + v * k = 23 * v * f + v * (23 * e) := by
    calc
      _ = k * (12 * x + v) := by ring
      _ = 23 * v * (e + f) := by rw [hx, hk]; ring
      _ = _ := by ring
  have hmod : (v * k) % f = (v * (23 * e)) % f := by
    have hm := congrArg (fun n : ℕ => n % f) hrel
    have hA : (12 * k * x) % f = 0 := Nat.mod_eq_zero_of_dvd (Dvd.dvd.mul_left hfD _)
    have hB : (23 * v * f) % f = 0 := Nat.mod_eq_zero_of_dvd (Nat.dvd_mul_left f _)
    change (12 * k * x + v * k) % f = (23 * v * f + v * (23 * e)) % f at hm
    rw [Nat.add_mod, Nat.add_mod (23 * v * f), hA, hB] at hm
    simpa using hm
  rw [Nat.mod_eq_of_lt (by nlinarith only [hfB] : v * k < f),
    Nat.mod_eq_of_lt (by nlinarith only [hfB] : v * (23 * e) < f)] at hmod
  have hkE := Nat.eq_of_mul_eq_mul_left hv hmod
  have hfe : f = e * (23 * r - 1) := by
    rw [hkE] at hk
    have heq : e * (23 * r - 1) + e = r * (23 * e) := by
      calc
        _ = e * (23 * r - 1 + 1) := by ring
        _ = _ := by rw [Nat.sub_add_cancel (by omega : 1 ≤ 23 * r)]; ring
    omega
  have he1 : e = 1 := Nat.dvd_one.mp (hc.dvd_of_dvd_mul_left
    (show e ∣ f * 1 by rw [mul_one, hfe]; exact Nat.dvd_mul_right _ _))
  rw [he1, one_mul] at hfe
  obtain ⟨n, hn⟩ := hfD
  have heq : 12 * n * f = v * f := by
    have hfx : f + 1 = 23 * r := by omega
    have hh : 12 * x + v = v * f + v := calc
      _ = v * (23 * r) := by rw [hx]; ring
      _ = _ := by rw [← hfx]; ring
    rw [hn] at hh
    linear_combination hh
  have hf0 : 0 < f := he.trans_le hef
  exact hv12 ⟨n, Nat.eq_of_mul_eq_mul_right hf0 heq.symm⟩

/-- The same offset cannot give a one-divisor ED1 witness when `v` is
even. The `p`-divisible case uses `v*e = r*k+3`. -/
theorem no_23_ED1_at_offset {p r x v t : ℕ} (hp : p.Prime)
    (hv : 0 < v) (hve : Even v) (hr : 100 * v ^ 2 < r)
    (hx : 12 * x + v = 23 * v * r) (hv12 : ¬ 12 ∣ v)
    (htr : t * r = 3 * p + v) : ¬ ∃ d : ℕ, d ∣ p * x ∧ r ∣ d + 1 := by
  rintro ⟨d, hd, hsum⟩
  obtain ⟨c, e, hcp, hex, hce⟩ := exists_dvd_and_dvd_of_dvd_mul hd
  have hx0 : 0 < x := by
    by_contra h
    have h' : x = 0 := by omega
    have hle := Nat.mul_le_mul_left (23 * v) (show 1 ≤ r by omega)
    simp [h', mul_one] at hx hle
    omega
  have he0 : 0 < e := by
    by_contra hn
    have he : e = 0 := by omega
    simp [he, hx0.ne'] at hex
  rcases hp.eq_one_or_self_of_dvd c hcp with h | h
  · rw [h, one_mul] at hce
    exact no_23_unweighted_at_offset hv hr hx hv12 ⟨1, e, by decide, he0,
      Nat.coprime_one_left e, by simpa using hex, by simpa [← hce, add_comm] using hsum⟩
  · rw [h] at hce
    obtain ⟨l, hl⟩ := hsum
    have heq : (t * e) * r + 3 = (3 * l) * r + v * e := by
      have h1 : (t * e) * r = 3 * (p * e) + v * e := by
        calc
          _ = (t * r) * e := by ring
          _ = _ := by rw [htr]; ring
      rw [hce] at hl
      nlinarith only [h1, congrArg (3 * ·) hl]
    have hrem : (v * e) % r = 3 := by
      have hm := congrArg (fun n : ℕ => n % r) heq
      change ((t * e) * r + 3) % r = ((3 * l) * r + v * e) % r at hm
      rw [Nat.add_mod, Nat.add_mod ((3 * l) * r)] at hm
      simpa only [Nat.mul_mod_left, zero_add, Nat.mod_mod, Nat.mod_eq_of_lt (show 3 < r by
        nlinarith only [hr, Nat.mul_le_mul hv hv])] using hm.symm
    let k := v * e / r
    have hk : v * e = k * r + 3 := by
      have hdiv := Nat.mod_add_div (v * e) r
      rw [hrem, Nat.mul_comm r (v * e / r), Nat.add_comm] at hdiv
      exact hdiv.symm
    have hk0 : 0 < k := by
      by_contra hn
      have hz : k = 0 := Nat.eq_zero_of_not_pos hn
      have hv2 : 2 ∣ v := even_iff_two_dvd.mp hve
      have he2 := Nat.mod_eq_zero_of_dvd (Dvd.dvd.mul_right hv2 e)
      rw [hz, zero_mul, zero_add] at hk
      omega
    have hrel : (23 * v ^ 2) * e = 12 * k * x + v * (k + 69) := by
      calc
        _ = (23 * v) * (v * e) := by ring
        _ = k * (23 * v * r) + 69 * v := by rw [hk]; ring
        _ = _ := by rw [← hx]; ring
    have hed : e ∣ v * (k + 69) :=
      (Nat.dvd_add_iff_right (Dvd.dvd.mul_left hex _)).mpr
        (hrel ▸ Nat.dvd_mul_left e (23 * v ^ 2))
    have hle := Nat.mul_le_mul_left v (Nat.le_of_dvd (by positivity) hed)
    have hbig : v ^ 2 * (k + 69) < k * r := by
      have h1 := Nat.mul_lt_mul_of_pos_left hr hk0
      have h2 := Nat.mul_le_mul_left (v ^ 2) (show k + 69 ≤ 100 * k by omega)
      have h3 : v ^ 2 * (100 * k) = k * (100 * v ^ 2) := by ring
      exact (h2.trans_eq h3).trans_lt h1
    have hV : v * (v * (k + 69)) = v ^ 2 * (k + 69) := by ring
    omega

/-- The divisor can be forced above any bound while the constructed
offset admits neither an unweighted pair nor an ED1 witness. -/
theorem arbitrarily_large_primes_with_23_weighted_only (B N : ℕ) :
    ∃ p t r x v : ℕ, p.Prime ∧ N < p ∧ p % 2677114440 = 1 ∧
      20 < t ∧ t % 23 = 20 ∧ 12 * t ∣ 23 * p + 1 ∧
      (∀ w : ℕ, 20 < w → w ≤ B → w % 23 = 20 → ¬ 12 * w ∣ 23 * p + 1) ∧
      0 < r ∧ r < p ∧ 4 * x = p + r ∧ t + 3 = 23 * v ∧ t * r = 3 * p + v ∧
      (¬ ∃ e f : ℕ, 0 < e ∧ 0 < f ∧ e.Coprime f ∧ e * f ∣ x ∧ r ∣ e + f) ∧
      (¬ ∃ d : ℕ, d ∣ p * x ∧ r ∣ d + 1) ∧ ES p := by
  let M := 2677114440
  let K := M * B.factorial
  have hK : 0 < K := Nat.mul_pos (by decide) (Nat.factorial_pos B)
  have hqUnit : IsUnit (43 : ZMod 276) :=
    (ZMod.isUnit_iff_coprime 43 276).mpr (by decide)
  obtain ⟨t, hlarge, ht, htMod⟩ := Nat.forall_exists_prime_gt_and_eq_mod hqUnit (max K 43)
  have htK : K < t := (le_max_left _ _).trans_lt hlarge
  have ht43 : 43 < t := (le_max_right _ _).trans_lt hlarge
  have ht276 : t % 276 = 43 := (ZMod.natCast_eq_natCast_iff t 43 276).mp htMod
  have ht23 : t % 23 = 20 := by omega
  have hKt : K.Coprime t := (Nat.coprime_of_lt_prime hK htK ht).symm
  let c := (15 * t - 1) / 23
  have hc : 23 * c + 1 = 15 * t := by dsimp [c]; omega
  have hct : c.Coprime t := (Nat.coprime_of_lt_prime (by omega) (by omega) ht).symm
  let b := Nat.chineseRemainder hKt 1 c
  have hbK : b.val.Coprime K := by
    change b.val.gcd K = 1
    rw [b.prop.1.gcd_eq, Nat.gcd_one_left]
  have hbt : b.val.Coprime t := by
    change b.val.gcd t = 1
    rw [b.prop.2.gcd_eq]
    exact hct.gcd_eq_one
  letI : NeZero (K * t) := ⟨(Nat.mul_pos hK ht.pos).ne'⟩
  have hbUnit : IsUnit (b.val : ZMod (K * t)) :=
    (ZMod.isUnit_iff_coprime _ _).mpr (hbK.mul_right hbt)
  let V := (t + 3) / 23
  obtain ⟨p, hpN, hp, hpMod⟩ :=
    Nat.forall_exists_prime_gt_and_eq_mod hbUnit (max N (t * (100 * V ^ 2)))
  have hpm := (ZMod.natCast_eq_natCast_iff p b.val (K * t)).mp hpMod
  have hpK : p ≡ 1 [MOD K] :=
    (hpm.of_dvd (Nat.dvd_mul_right K t)).trans b.prop.1
  have hpt : p ≡ c [MOD t] :=
    (hpm.of_dvd (Nat.dvd_mul_left t K)).trans b.prop.2
  have hpM : p % M = 1 := hpK.of_dvd (Nat.dvd_mul_right M B.factorial)
  have h12K : 12 ∣ K := (show 12 ∣ M by decide).trans (Nat.dvd_mul_right M B.factorial)
  have h12 : 12 ∣ 23 * p + 1 :=
    (((hpK.of_dvd h12K).mul_left 23).add_right 1).dvd_iff (by decide) |>.mpr (by decide)
  have htD : t ∣ 23 * p + 1 := by
    rw [((hpt.mul_left 23).add_right 1).dvd_iff (dvd_refl t), hc]
    exact Nat.dvd_mul_left _ _
  have hd : 12 * t ∣ 23 * p + 1 := (hKt.of_dvd_left h12K).mul_dvd_of_dvd_of_dvd h12 htD
  obtain ⟨r, a, v, hr, hrp, _, hv, htv, hsum, htr, hr23⟩ :=
    short_weighted_of_23_divisor hp.one_lt (by omega) ht23 hd
  let x := 3 * a * v
  have hx : 4 * x = p + r := by dsimp [x]; rw [← hsum]; ring
  have hvV : v = V := by dsimp [V]; omega
  have hvr : 100 * v ^ 2 < r := by
    apply Nat.lt_of_mul_lt_mul_left (a := t)
    rw [htr, hvV]
    have := (le_max_right N (t * (100 * V ^ 2))).trans_lt hpN
    omega
  have hxa : 12 * x + v = 23 * v * r := by
    calc
      _ = v * (36 * a + 1) := by dsimp [x]; ring
      _ = v * (23 * r) := by rw [hr23]
      _ = _ := by ring
  have hvMod : v % 12 = 2 := by omega
  have hve : Even v := ⟨v / 2, by omega⟩
  refine ⟨p, t, r, x, v, hp, (le_max_left _ _).trans_lt hpN, hpM, by omega, ht23, hd, ?_,
    hr, hrp, hx, htv, htr, no_23_unweighted_at_offset (by omega) hvr hxa (by omega),
    no_23_ED1_at_offset hp (by omega) hve hvr hxa (by omega) htr,
    ES_of_23_divisor hp.one_lt (by omega) ht23 hd⟩
  intro w hw hwB hw23 hwD
  have hwK : w ∣ K := (Nat.dvd_factorial (by omega) hwB).trans (Nat.dvd_mul_left _ _)
  have hw1 : w ∣ 23 * (1 : ℕ) + 1 :=
    (((hpK.of_dvd hwK).mul_left 23).add_right 1).dvd_iff (dvd_refl w) |>.mp
      ((Nat.dvd_mul_left w 12).trans hwD)
  have hwle := Nat.le_of_dvd (by decide : 0 < 23 * (1 : ℕ) + 1) hw1
  omega

/-- Arbitrarily far out in the sieve's class `1`, the least usable divisor
can exceed any prescribed bound. -/
theorem arbitrarily_large_primes_with_23_divisor_above (B N : ℕ) :
    ∃ p t : ℕ, p.Prime ∧ N < p ∧ p % 2677114440 = 1 ∧
      20 < t ∧ t % 23 = 20 ∧ 12 * t ∣ 23 * p + 1 ∧
      (∀ w : ℕ, 20 < w → w ≤ B → w % 23 = 20 → ¬ 12 * w ∣ 23 * p + 1) ∧ ES p := by
  obtain ⟨p, t, r, x, v, hp, hpN, hpM, ht, ht23, hd, hb, _, _, _, _, _, _, _, hes⟩ :=
    arbitrarily_large_primes_with_23_weighted_only B N
  exact ⟨p, t, hp, hpN, hpM, ht, ht23, hd, hb, hes⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem remaining_after_mod23_of_one_mod_full_period {p : ℕ}
    (h : p % 2677114440 = 1) : RemainingAfterMod17And19And23 p := by
  have hm (m : ℕ) (hm : m ∣ 2677114440) : p % m = 1 % m := by
    rw [← Nat.mod_mod_of_dvd p hm, h]
  refine ⟨⟨⟨?_, ?_, ?_⟩, ?_, ?_⟩, ?_, ?_⟩
  · rw [hm 360360 (by decide)]
    decide
  · rw [hm 17 (by decide)]
    decide
  · rw [hm 6126120 (by decide)]
    decide
  · rw [hm 19 (by decide)]
    decide
  · rw [hm 6846840 (by decide)]
    decide
  · rw [hm 23 (by decide)]
    decide
  · rw [hm 8288280 (by decide)]
    decide

/-- The constant-term-one special case of simultaneous prime values of
admissible linear forms. This is a hypothesis, not an axiom of the file. -/
def PrimeOneLinearForms : Prop :=
  ∀ slopes : List ℕ, (∀ a ∈ slopes, 0 < a) → ∀ N : ℕ,
    ∃ n : ℕ, N < n ∧ ∀ a ∈ slopes, Nat.Prime (a * n + 1)

private theorem no_fixed_modulator_pair_of_prime_cofactor {s Q : ℕ}
    (hs : s % 4 = 3) (hQ : Q.Prime) (hQ1 : Q % s = 1) {u t : ℕ}
    (hu : u ∣ ((s + 1) / 4) * Q) (ht : t ∣ ((s + 1) / 4) * Q) : ¬ s ∣ u + t := by
  let k := (s + 1) / 4
  have hk : 0 < k := by dsimp [k]; omega
  have hmodel {d : ℕ} (hd : d ∣ k * Q) : ∃ e : ℕ, 0 < e ∧ e ≤ k ∧ d ≡ e [MOD s] := by
    obtain ⟨a, b, ha, hb, rfl⟩ := exists_dvd_and_dvd_of_dvd_mul hd
    have ha0 := Nat.pos_of_dvd_of_pos ha hk
    have hal := Nat.le_of_dvd hk ha
    have he : b ≡ 1 [MOD s] := by
      rcases hQ.eq_one_or_self_of_dvd b hb with h | h
      · rw [h]
      · rw [h]
        exact hQ1.trans (Nat.mod_eq_of_lt (by omega : 1 < s)).symm
    exact ⟨a, ha0, hal, by simpa only [mul_one] using he.mul_left a⟩
  obtain ⟨e, he0, hek, he⟩ := hmodel hu
  obtain ⟨f, hf0, hfk, hf⟩ := hmodel ht
  intro hd
  have hdiv : s ∣ e + f := Nat.modEq_zero_iff_dvd.mp
    ((he.add hf).symm.trans hd.modEq_zero_nat)
  have hle := Nat.le_of_dvd (show 0 < e + f by omega) hdiv
  dsimp [k] at *
  omega

/-- Conditional barrier to using any prescribed finite set of modulators,
even with an unrestricted search through all divisors at those modulators. -/
theorem finite_modulator_evasion_of_primeOneLinearForms
    (hprime : PrimeOneLinearForms) (ss : List ℕ) (hs : ∀ s ∈ ss, s % 4 = 3) (N : ℕ) :
    ∃ p : ℕ, p.Prime ∧ N < p ∧ p % 2677114440 = 1 ∧ RemainingAfterMod17And19And23 p ∧
      ∀ s ∈ ss, ¬ ∃ u t : ℕ, u * t ∣ (s * p + 1) / 4 ∧ s ∣ u + t := by
  let L := (ss.map (· + 1)).prod
  let M := 2677114440 * L
  have hL : 0 < L := by
    dsimp [L]
    clear hs
    induction ss with
    | nil => decide
    | cons s ss ih =>
      change 0 < (s + 1) * (ss.map (· + 1)).prod
      exact Nat.mul_pos (Nat.succ_pos _) ih
  have hM : 0 < M := by dsimp [M]; positivity
  let A (s : ℕ) := (M / (s + 1)) * s
  have hdiv {s : ℕ} (h : s ∈ ss) : s + 1 ∣ M :=
    (List.dvd_prod (List.mem_map.mpr ⟨s, h, rfl⟩)).trans (Nat.dvd_mul_left L _)
  have hcoef {s : ℕ} (h : s ∈ ss) : (s + 1) * A s = s * M := by
    dsimp [A]
    rw [← mul_assoc, Nat.mul_div_cancel' (hdiv h), mul_comm]
  have hA {s : ℕ} (h : s ∈ ss) : 0 < A s := by
    have he := hcoef h
    have hpos := Nat.mul_pos (show 0 < s from by have := hs s h; omega) hM
    apply Nat.pos_of_ne_zero
    intro hz
    rw [hz, mul_zero] at he
    exact hpos.ne' he.symm
  obtain ⟨n, hn, hpn⟩ := hprime (M :: ss.map A) (by
    intro k hk
    rcases List.mem_cons.mp hk with rfl | hk
    · exact hM
    · obtain ⟨s, hs', rfl⟩ := List.mem_map.mp hk
      exact hA hs') N
  let p := M * n + 1
  have hp : p.Prime := hpn M List.mem_cons_self
  have hpN : N < p := hn.trans_le (by
    have hle := Nat.mul_le_mul_right n (show 1 ≤ M from hM)
    dsimp [p]
    omega)
  have hpM : p % 2677114440 = 1 := by
    have hd : 2677114440 ∣ M * n := ⟨L * n, by dsimp [M]; ring⟩
    dsimp only [p]
    rw [Nat.add_mod, Nat.mod_eq_zero_of_dvd hd]
  refine ⟨p, hp, hpN, hpM, remaining_after_mod23_of_one_mod_full_period hpM, ?_⟩
  intro s hs' ⟨u, t, hud, hsum⟩
  let Q := A s * n + 1
  have hQ : Q.Prime := hpn (A s) (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨s, hs', rfl⟩))
  have hQ1 : Q % s = 1 := by
    have hs1 : 1 < s := by have := hs s hs'; omega
    have hd : s ∣ A s * n := ⟨(M / (s + 1)) * n, by dsimp [A]; ring⟩
    dsimp only [Q]
    rw [Nat.add_mod, Nat.mod_eq_zero_of_dvd hd, Nat.mod_eq_of_lt hs1, zero_add,
      Nat.mod_eq_of_lt hs1]
  have hfac : s * p + 1 = (s + 1) * Q := by
    have he := hcoef hs'
    dsimp only [p, Q]
    calc
      _ = (s * M) * n + (s + 1) := by ring
      _ = _ := by rw [← he]; ring
  have h4 : 4 * ((s + 1) / 4) = s + 1 := by have := hs s hs'; omega
  have he : (s * p + 1) / 4 = ((s + 1) / 4) * Q := by
    have he' : s * p + 1 = 4 * (((s + 1) / 4) * Q) := by
      rw [hfac, ← mul_assoc, h4]
    rw [he', Nat.mul_div_cancel_left _ (by decide : 0 < 4)]
  rw [he] at hud
  exact no_fixed_modulator_pair_of_prime_cofactor (hs s hs') hQ hQ1
    ((Nat.dvd_mul_right u t).trans hud) ((Nat.dvd_mul_left t u).trans hud) hsum

/-- Factor a shifted input, then test a single square for each factorization. -/
def ShiftedSquareWitness (p : ℕ) : Prop :=
  ∃ j a v s b : ℕ, 0 < j ∧ 0 < a ∧ Squarefree a ∧ 1 < v ∧ s % 4 = 3 ∧
    0 < b ∧ p + j = a * v ^ 2 * s ∧ j * s = a * b ^ 2 + 1

private theorem shifted_square_parity_grid :
    ∀ a x b : Fin 4, a.val ≠ 0 →
      (a.val * x.val ^ 2) % 4 = (a.val * b.val ^ 2) % 4 →
      x.val % 2 = b.val % 2 := by decide

private theorem shifted_square_pair {p j a v s b : ℕ}
    (hp4 : p % 4 = 1) (hsf : Squarefree a) (hs : s % 4 = 3)
    (hb : 0 < b) (hfac : p + j = a * v ^ 2 * s) (hsq : j * s = a * b ^ 2 + 1) :
    ∃ u t : ℕ, 0 < u ∧ u < t ∧ s * v = u + t ∧ 4 * a * u * t = p * s + 1 := by
  let x := s * v
  have he : a * x ^ 2 = (p * s + 1) + a * b ^ 2 := calc
    _ = (a * v ^ 2 * s) * s := by dsimp [x]; ring
    _ = p * s + j * s := by rw [← hfac, Nat.add_mul]
    _ = _ := by rw [hsq]; ring
  have hlt : b < x := by
    by_contra hn
    have hle := Nat.mul_le_mul_left a (Nat.pow_le_pow_left (Nat.le_of_not_gt hn) 2)
    omega
  have ha4 : a % 4 ≠ 0 := by
    intro haz
    have hu := hsf 2 (show 2 * 2 ∣ a from Nat.dvd_of_mod_eq_zero haz)
    exact (by decide : ¬ IsUnit (2 : ℕ)) hu
  have hps : (p * s + 1) % 4 = 0 := by
    rw [Nat.add_mod, Nat.mul_mod p s 4, hp4, hs]
  have hm : a * x ^ 2 ≡ a * b ^ 2 [MOD 4] := by
    rw [he]
    simpa only [zero_add] using
      (show p * s + 1 ≡ 0 [MOD 4] from hps).add_right (a * b ^ 2)
  have hxm := (Nat.mod_modEq a 4).mul ((Nat.mod_modEq x 4).pow 2)
  have hbm := (Nat.mod_modEq a 4).mul ((Nat.mod_modEq b 4).pow 2)
  have hpar := shifted_square_parity_grid
    ⟨a % 4, Nat.mod_lt _ (by decide)⟩ ⟨x % 4, Nat.mod_lt _ (by decide)⟩
    ⟨b % 4, Nat.mod_lt _ (by decide)⟩ ha4 (hxm.trans (hm.trans hbm.symm))
  change (x % 4) % 2 = (b % 4) % 2 at hpar
  rw [Nat.mod_mod_of_dvd _ (by decide : 2 ∣ 4), Nat.mod_mod_of_dvd _ (by decide : 2 ∣ 4)] at hpar
  let u := (x - b) / 2
  let t := u + b
  have hsum : x = u + t := by dsimp [u, t]; omega
  have hprod : a * x ^ 2 = 4 * a * u * t + a * b ^ 2 := by
    rw [hsum]
    dsimp only [t]
    ring
  exact ⟨u, t, by dsimp [u]; omega, by dsimp [t]; omega, hsum, by omega⟩

theorem ES_of_shiftedSquareWitness {p : ℕ} (hp : p.Prime) (hp4 : p % 4 = 1)
    (h : ShiftedSquareWitness p) : ES p := by
  obtain ⟨j, a, v, s, b, _, ha, hsf, hv, hs, hb, hfac, hsq⟩ := h
  obtain ⟨u, t, hu, hut, hsum, hprod⟩ := shifted_square_pair hp4 hsf hs hb hfac hsq
  refine (ES_iff_factor_template hp hp4).mpr
    ⟨a, u, v, t, ha, hu, by omega, by omega, Or.inr ?_⟩
  rw [hprod, Nat.add_sub_cancel]
  calc
    p * s * v = p * (s * v) := by ring
    _ = p * (t + u) := by rw [hsum, add_comm u t]

private theorem shiftedSquareWitness_of_modulator {p a u t v s : ℕ}
    (ha : 0 < a) (hut : u < t) (hv : 1 < v) (hs : s % 4 = 3)
    (hsum : s * v = u + t) (hprod : 4 * a * u * t = p * s + 1) :
    ShiftedSquareWitness p := by
  let b := t - u
  have hb : 0 < b := by dsimp [b]; omega
  have ht : t = u + b := by dsimp [b]; omega
  have he : (a * v ^ 2 * s) * s = p * s + (a * b ^ 2 + 1) := calc
    _ = a * (s * v) ^ 2 := by ring
    _ = 4 * a * u * t + a * b ^ 2 := by rw [hsum, ht]; ring
    _ = _ := by rw [hprod]; ring
  have hlt : p < a * v ^ 2 * s := Nat.lt_of_mul_lt_mul_right (a := s) (by omega)
  let j := a * v ^ 2 * s - p
  have hj : 0 < j := Nat.sub_pos_of_lt hlt
  have hfac : p + j = a * v ^ 2 * s := by dsimp [j]; omega
  have hsq : j * s = a * b ^ 2 + 1 := by rw [← hfac, Nat.add_mul] at he; omega
  obtain ⟨c, k, hc, hk, hak, hsf⟩ := Nat.sq_mul_squarefree_of_pos ha
  have hkv : 1 < k * v := hv.trans_le (by
    simpa only [one_mul] using Nat.mul_le_mul_right v (show 1 ≤ k from hk))
  refine ⟨j, c, k * v, s, k * b, hj, hc, hsf, hkv, hs, Nat.mul_pos hk hb, ?_, ?_⟩
  · rw [hfac, ← hak]
    ring
  · rw [hsq, ← hak]
    ring

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private theorem shifted_square_even_small_grid :
    ∀ a v s b : Fin 8, s.val % 4 = 3 →
      (((a.val * v.val ^ 2 * s.val) % 8 = 3 ∧
        (2 * s.val) % 8 = (a.val * b.val ^ 2 + 1) % 8) ∨
       ((a.val * v.val ^ 2 * s.val) % 8 = 7 ∧
        (6 * s.val) % 8 = (a.val * b.val ^ 2 + 1) % 8)) →
      s.val = 7 := by decide

private theorem shifted_square_mod_three_grid :
    ∀ a v s b : Fin 3,
      (a.val * v.val ^ 2 * s.val) % 3 = 1 →
      (a.val * b.val ^ 2 + 1) % 3 = 0 → s.val = 2 := by decide

/-- For these shifts the square test forces an exact pair at `k = j`. -/
theorem rigidPrime_excludes_small_shifted_squares {p j a v s b : ℕ}
    (hp : RigidPrime p) (hj : j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 6)
    (hs : s % 4 = 3) (hfac : p + j = a * v ^ 2 * s) (hsq : j * s = a * b ^ 2 + 1) :
    False := by
  have hp24 : p % 24 = 1 := by rcases hp.2.2.1 with h | h | h | h | h | h <;> omega
  have hf (m : ℕ) :
      a % m * (v % m) ^ 2 * (s % m) ≡ p + j [MOD m] := by
    rw [hfac]
    exact ((Nat.mod_modEq a m).mul ((Nat.mod_modEq v m).pow 2)).mul (Nat.mod_modEq s m)
  have hb (m : ℕ) : j * (s % m) ≡ a % m * (b % m) ^ 2 + 1 [MOD m] := calc
    _ ≡ j * s [MOD m] := (Nat.mod_modEq s m).mul_left j
    _ = _ := hsq
    _ ≡ _ [MOD m] := (((Nat.mod_modEq a m).mul ((Nat.mod_modEq b m).pow 2)).add_right 1).symm
  have hs8 (h : j = 2 ∨ j = 6) : s % 8 = 7 := by
    have hm4 : (s % 8) % 4 = 3 := by rwa [Nat.mod_mod_of_dvd _ (by decide : 4 ∣ 8)]
    refine shifted_square_even_small_grid
      ⟨a % 8, Nat.mod_lt _ (by decide)⟩ ⟨v % 8, Nat.mod_lt _ (by decide)⟩
      ⟨s % 8, Nat.mod_lt _ (by decide)⟩ ⟨b % 8, Nat.mod_lt _ (by decide)⟩ hm4 ?_
    rcases h with h | h
    · have hpj : p + j ≡ 3 [MOD 8] := by change (p + j) % 8 = 3; omega
      exact Or.inl ⟨(hf 8).trans hpj, by simpa only [h] using hb 8⟩
    · have hpj : p + j ≡ 7 [MOD 8] := by change (p + j) % 8 = 7; omega
      exact Or.inr ⟨(hf 8).trans hpj, by simpa only [h] using hb 8⟩
  have hs3 (h : j = 3 ∨ j = 6) : s % 3 = 2 := by
    have hpj : p + j ≡ 1 [MOD 3] := by change (p + j) % 3 = 1; omega
    have hjs : j * (s % 3) ≡ 0 [MOD 3] := by
      change (j * (s % 3)) % 3 = 0
      rcases h with rfl | rfl <;> omega
    refine shifted_square_mod_three_grid
      ⟨a % 3, Nat.mod_lt _ (by decide)⟩ ⟨v % 3, Nat.mod_lt _ (by decide)⟩
      ⟨s % 3, Nat.mod_lt _ (by decide)⟩ ⟨b % 3, Nat.mod_lt _ (by decide)⟩
      ((hf 3).trans hpj) ((hb 3).symm.trans hjs)
  have hdiv : 4 * j ∣ s + 1 := by
    rcases hj with rfl | h | h | h
    · omega
    · have := hs8 (Or.inl h)
      rw [h]
      omega
    · have := hs3 (Or.inl h)
      rw [h]
      omega
    · have := hs8 (Or.inr h)
      have := hs3 (Or.inr h)
      rw [h]
      omega
  let e := a * v ^ 2
  have he : 0 < e := by
    apply Nat.pos_of_ne_zero
    intro he
    change p + j = e * s at hfac
    simp [he, hp.1.ne_zero] at hfac
  have heD : e ∣ p + j := ⟨s, hfac⟩
  have hquot : (p + j) / e = s := by
    change p + j = e * s at hfac
    rw [hfac, Nat.mul_div_cancel_left _ he]
  have her : e % 4 = (3 + 4 - j % 4) % 4 := by
    change p + j = e * s at hfac
    have hem := congrArg (fun n : ℕ => n % 4) hfac
    change (p + j) % 4 = (e * s) % 4 at hem
    rw [Nat.add_mod, Nat.mul_mod e s 4, show p % 4 = 1 by omega, hs] at hem
    omega
  refine hp.2.2.2.2.2 j e (by omega) he heD her (by simpa [hquot]) ?_
  rw [hquot]
  exact Nat.mod_eq_zero_of_dvd (Dvd.dvd.mul_left hdiv e)

/-- One side of a short weighted witness is bounded by a quadratic in `p`.
If the cofactor is not already small, compare `u` with `v` in `r*s`. -/
theorem weighted_short_side {p a u v r s : ℕ} (ha : 0 < a) (hu : 0 < u)
    (hs : 0 < s) (hrp : r < p)
    (hx : 4 * a * u * v = p + r) (hrs : r * s = 4 * a * u ^ 2 + 1) :
    2 * a * v ^ 2 < p ∨ r * (r - 1) < p ∨ s * (s - 1) < p := by
  by_cases hvu : v ≤ u
  · left
    have hle : 2 * a * v ^ 2 ≤ 2 * a * u * v := by
      calc
        _ = 2 * a * (v * v) := by ring
        _ ≤ 2 * a * (u * v) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_right v hvu)
        _ = _ := by ring
    have hdd : 2 * (2 * a * u * v) = p + r := by
      calc
        _ = 4 * a * u * v := by ring
        _ = _ := hx
    omega
  · have hle := Nat.mul_le_mul_left (4 * a * u) (show u + 1 ≤ v by omega)
    have hrew : (4 * a * u) * (u + 1) = 4 * a * u ^ 2 + 4 * a * u := by ring
    rw [hrew, hx] at hle
    have hpos : 1 ≤ a * u := Nat.mul_pos ha hu
    have hgap : 4 ≤ 4 * a * u := by
      simpa only [mul_assoc, mul_one] using Nat.mul_le_mul_left 4 hpos
    have hpred : r * (s - 1) + r = r * s := by
      calc
        _ = r * (s - 1 + 1) := by rw [Nat.mul_add, mul_one]
        _ = _ := by rw [Nat.sub_add_cancel (show 1 ≤ s from hs)]
    have hshort : r * (s - 1) < p := by omega
    by_cases hr : r ≤ s
    · exact Or.inr (Or.inl ((Nat.mul_le_mul_left r (by omega : r - 1 ≤ s - 1)).trans_lt hshort))
    · exact Or.inr (Or.inr ((Nat.mul_le_mul_right (s - 1) (by omega : s ≤ r)).trans_lt hshort))

/-- A prime with character `-1` in the coefficient of a short weighted
witness is forced even when the modulator is not a short offset. -/
theorem weighted_short_coefficient_prime {p a u v r s : ℕ}
    (hp : p.Prime) (hp8 : p % 8 = 1) (ha : 0 < a) (hv : 0 < v)
    (hr : 0 < r) (hrp : r < p)
    (hx : 4 * a * u * v = p + r) (hrs : r * s = 4 * a * u ^ 2 + 1) :
    ∃ q : ℕ, q.Prime ∧ q ∣ a ∧ jacobiSym (p : ℤ) q = -1 := by
  have hm : 4 * a * v ∣ p + r := ⟨u, by rw [← hx]; ring⟩
  have hprod : (p + r) ^ 2 + 4 * a * v ^ 2 = (4 * a * v ^ 2) * (r * s) := by
    rw [← hx, hrs]
    ring
  have hh : r ∣ (p + r) ^ 2 + 4 * a * v ^ 2 :=
    hprod ▸ ⟨(4 * a * v ^ 2) * s, by ring⟩
  have hq : r ∣ p ^ 2 + 4 * a * v ^ 2 :=
    Nat.modEq_zero_iff_dvd.mp ((quadratic_shift_modEq p r _).symm.trans hh.modEq_zero_nat)
  obtain ⟨q, hqp, hqa, hqc, _⟩ := weighted_quadratic_nonresidue_bound hp hp8 ha hv hr hrp hq hm
  exact ⟨q, hqp, hqa, hqc⟩

private theorem rigid_nonresidue_prime_ge_eleven {p q : ℕ} (hp : RigidPrime p)
    (hq : q.Prime) (hqc : jacobiSym (p : ℤ) q = -1) : 11 ≤ q := by
  by_contra h
  have hq' : q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 := by
    have hb : q < 11 := Nat.lt_of_not_ge h
    interval_cases q <;> norm_num at hq ⊢
  have h2 : (p : ℤ) % 2 = 1 := by
    rcases hp.2.2.1 with h | h | h | h | h | h <;> omega
  have h3 : (p : ℤ) % 3 = 1 := by
    rcases hp.2.2.1 with h | h | h | h | h | h <;> omega
  have h5 : (p : ℤ) % 5 = 1 ∨ (p : ℤ) % 5 = 4 := by
    rcases hp.2.2.1 with h | h | h | h | h | h <;> omega
  have h7 : (p : ℤ) % 7 = 1 ∨ (p : ℤ) % 7 = 2 ∨ (p : ℤ) % 7 = 4 := by
    rcases hp.2.2.1 with h | h | h | h | h | h <;> omega
  rcases hq' with rfl | rfl | rfl | rfl
  · rw [jacobiSym.mod_left' (show (p : ℤ) % 2 = 1 % 2 by omega), jacobiSym.one_left] at hqc
    norm_num at hqc
  · rw [jacobiSym.mod_left' (show (p : ℤ) % 3 = 1 % 3 by omega), jacobiSym.one_left] at hqc
    norm_num at hqc
  · rcases h5 with h | h
    · rw [jacobiSym.mod_left' (show (p : ℤ) % 5 = 1 % 5 by omega), jacobiSym.one_left] at hqc
      norm_num at hqc
    · rw [jacobiSym.mod_left' (show (p : ℤ) % 5 = 4 % 5 by omega)] at hqc
      norm_num at hqc
  · rcases h7 with h | h | h
    · rw [jacobiSym.mod_left' (show (p : ℤ) % 7 = 1 % 7 by omega), jacobiSym.one_left] at hqc
      norm_num at hqc
    · rw [jacobiSym.mod_left' (show (p : ℤ) % 7 = 2 % 7 by omega)] at hqc
      norm_num at hqc
    · rw [jacobiSym.mod_left' (show (p : ℤ) % 7 = 4 % 7 by omega)] at hqc
      norm_num at hqc

/-- ED1 failure and the character restriction jointly improve the
modulator bound by a factor of 44. -/
theorem rigid_weighted_modulator_cap {p a u t v s : ℕ} (hp : RigidPrime p)
    (ha : 0 < a) (hv : 0 < v) (hut : u ≤ t) (hs : 1 < s)
    (hA : 4 * a * u * t = p * s + 1) (hS : s * v = u + t) :
    132 * s ≤ p ^ 2 + 44 := by
  have hp8 : p % 8 = 1 := by rcases hp.2.2.1 with h | h | h | h | h | h <;> omega
  have hp4 : p % 4 = 1 := by omega
  obtain ⟨r, hr4, hrp, hR, hrs, hcap⟩ :=
    weighted_modulator_coordinates_and_cap hp4 hut hs hA hS
  have hv2 : 2 ≤ v := by
    by_contra h
    have hv1 : v = 1 := by omega
    have hx : (p + r) / 4 = a * u := by
      have hRe : p + r = 4 * (a * u) := by rw [← hR, hv1]; ring
      rw [hRe, Nat.mul_div_cancel_left _ (by decide : 0 < 4)]
    have he : p * u + 1 + r * u = r * s := by
      calc
        _ = (p + r) * u + 1 := by ring
        _ = 4 * a * u ^ 2 + 1 := by rw [← hR, hv1, mul_one]; ring
        _ = _ := hrs.symm
    apply hp.2.2.2.2.1 r (p * u) hr4
    · rw [hx]
      exact Nat.mul_dvd_mul_left p (Nat.dvd_mul_left u a)
    · exact (Nat.dvd_add_iff_left (Nat.dvd_mul_right r u)).mpr ⟨s, he⟩
  obtain ⟨q, hq, hqa, hqc⟩ :=
    weighted_short_coefficient_prime hp.1 hp8 ha hv (by omega) hrp hR hrs
  have ha11 := (rigid_nonresidue_prime_ge_eleven hp hq hqc).trans (Nat.le_of_dvd ha hqa)
  have hv4 := Nat.pow_le_pow_left hv2 2
  have h44 : 44 ≤ a * v ^ 2 := Nat.mul_le_mul ha11 hv4
  have hh := (Nat.mul_le_mul_right (3 * s - 1) h44).trans hcap
  omega

theorem rigid_adaptivePellWitness_iff_tight_modulator_window {p : ℕ} (hp : RigidPrime p) :
    AdaptivePellWitness p ↔
      ∃ s k : ℕ, AdaptivePellGcdCandidate p s k ∧ 132 * (s * k ^ 2) ≤ p ^ 2 + 44 := by
  have hp4 : p % 4 = 1 := by rcases hp.2.2.1 with h | h | h | h | h | h <;> omega
  rw [adaptivePellWitness_iff_gcdCandidate hp4]
  constructor
  · rintro ⟨s, k, h⟩
    refine ⟨s, k, h, ?_⟩
    obtain ⟨hs4, hk1, hkodd, _, _, _, _, _, _, _, u, t, hu, _, hd, hsum⟩ := h
    let S := s * k ^ 2
    have hS0 : 1 < S := by
      have hle := Nat.mul_le_mul_left s (show 1 ≤ k ^ 2 from
        Nat.succ_le_of_lt (Nat.pow_pos (by omega)))
      dsimp [S]
      rw [mul_one] at hle
      omega
    have hS4 : S % 4 = 3 := by
      have ho : k % 2 = 1 := Nat.odd_iff.mp hkodd
      have hk4 : k ^ 2 % 4 = 1 := by
        have hmod := Nat.mod_mod_of_dvd k (by decide : 2 ∣ 4)
        have hlt := Nat.mod_lt k (by decide : 0 < 4)
        have hk' : k % 4 = 1 ∨ k % 4 = 3 := by omega
        rw [pow_two, Nat.mul_mod k k 4]
        rcases hk' with he | he <;> rw [he]
      dsimp [S]
      rw [Nat.mul_mod s (k ^ 2) 4, hs4, hk4]
    have hn : 4 * ((p * S + 1) / 4) = p * S + 1 := by
      have hm : (p * S + 1) % 4 = 0 := by rw [Nat.add_mod, Nat.mul_mod p S 4, hp4, hS4]
      omega
    obtain ⟨a, ha⟩ := hd
    obtain ⟨v, hv⟩ := hsum
    have hA : 4 * a * u * t = p * S + 1 := by rw [← hn, ha]; ring
    have ha0 : 0 < a := Nat.pos_of_ne_zero (fun e => by simp [e] at hA)
    have hv0 : 0 < v := Nat.pos_of_ne_zero (fun e => by simp [e, hu.ne'] at hv)
    rcases le_total u t with he | he
    · exact rigid_weighted_modulator_cap hp ha0 hv0 he hS0 hA hv.symm
    · exact rigid_weighted_modulator_cap hp ha0 hv0 he hS0
        (by simpa only [mul_assoc, mul_comm t u] using hA)
        (by simpa only [add_comm u t] using hv.symm)
  · rintro ⟨s, k, h, _⟩
    exact ⟨s, k, h⟩

/-- Near the upper endpoint `r=p`, the gap controls the product of the
coefficient and cofactor. The new parameter is the positive difference
between the quotient `(p*u+v)/r` and `u`. -/
theorem weighted_upper_offset_gap {p r a u v : ℕ}
    (ha : 0 < a) (hu : 2 ≤ u) (hv : 0 < v) (hr : 0 < r) (hrp : r < p)
    (hx : 4 * a * u * v = p + r) (hd : r ∣ p * u + v) :
    3 * a * v ≤ 5 * ((p - r) / 2) := by
  obtain ⟨t, ht⟩ := hd
  have hut : u < t := by
    apply Nat.lt_of_mul_lt_mul_left (a := r)
    rw [← ht]
    have hlt := Nat.mul_lt_mul_of_pos_right hrp (show 0 < u by omega)
    omega
  let k := (p - r) / 2
  let w := t - u
  have hw : 0 < w := by dsimp [w]; omega
  have h2 : (p + r) % 2 = 0 := Nat.mod_eq_zero_of_dvd ⟨2 * a * u * v, by rw [← hx]; ring⟩
  have hp : p = r + 2 * k := by dsimp [k]; omega
  have hrt : r * (u + w) = p * u + v := by
    have he : u + w = t := by dsimp [w]; omega
    rw [he, ht]
  have hrw : r * w = 2 * k * u + v := by
    rw [Nat.mul_add, hp, Nat.add_mul] at hrt
    omega
  have hrk : r + k = 2 * a * u * v := by
    apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2)
    calc
      _ = p + r := by rw [hp]; ring
      _ = _ := by rw [← hx]; ring
  let D := 2 * a * u * w - 1
  have hbig : 1 < 2 * a * u * w := by
    have hpos : 1 ≤ a * u * w := Nat.succ_le_of_lt (by positivity)
    have hle := Nat.mul_le_mul_left 2 hpos
    rw [mul_one] at hle
    calc 1 < 2 := by decide
         _ ≤ 2 * (a * u * w) := hle
         _ = _ := by ring
  have hD : 0 < D := by dsimp [D]; omega
  have he : D * v = k * (2 * u + w) := by
    have hsum : (2 * a * u * w) * v = k * (2 * u + w) + v := by
      calc
        _ = (r + k) * w := by rw [hrk]; ring
        _ = _ := by rw [Nat.add_mul, hrw]; ring
    have h' : (D + 1) * v = (2 * a * u * w) * v := by
      dsimp only [D]
      rw [Nat.sub_add_cancel (by omega : 1 ≤ 2 * a * u * w)]
    rw [Nat.add_mul, one_mul] at h'
    omega
  have hle : 3 * a * (2 * u + w) ≤ 5 * D := by
    dsimp only [D]
    zify [show 1 ≤ 2 * a * u * w by omega]
    have haZ : (1 : ℤ) ≤ a := by exact_mod_cast (show 1 ≤ a from ha)
    have huZ : (2 : ℤ) ≤ u := by exact_mod_cast hu
    have hwZ : (1 : ℤ) ≤ w := by exact_mod_cast (show 1 ≤ w from hw)
    have h1 := mul_nonneg (show (0 : ℤ) ≤ (a : ℤ) * (10 * u - 3) from
        mul_nonneg (by omega) (by omega))
      (show (0 : ℤ) ≤ (w : ℤ) - 1 by omega)
    have h2 : (5 : ℤ) ≤ (a : ℤ) * (4 * u - 3) := by
      nlinarith [mul_nonneg (show (0 : ℤ) ≤ (a : ℤ) - 1 by omega)
        (show (0 : ℤ) ≤ (4 * u : ℤ) - 3 by omega)]
    nlinarith only [h1, h2]
  refine Nat.le_of_mul_le_mul_left ?_ hD
  calc
    D * (3 * a * v) = (3 * a) * (D * v) := by ring
    _ = k * (3 * a * (2 * u + w)) := by rw [he]; ring
    _ ≤ k * (5 * D) := Nat.mul_le_mul_left k hle
    _ = D * (5 * k) := by ring

/-- Writing `k = (p-r)/2`, the short offset divides `k^2+a*v^2`. The
linear gap bound then gives a square-root separation from `p`. -/
theorem weighted_upper_offset_quadratic_gap {p r a u v : ℕ}
    (ha : 0 < a) (hu : 2 ≤ u) (hv : 0 < v) (hr : 0 < r) (hrp : r < p)
    (hx : 4 * a * u * v = p + r) (hd : r ∣ p * u + v) :
    r ≤ 4 * ((p - r) / 2) ^ 2 ∧
      9 * a * r ≤ (9 * a + 25) * ((p - r) / 2) ^ 2 := by
  let k := (p - r) / 2
  have h2 : (p + r) % 2 = 0 :=
    Nat.mod_eq_zero_of_dvd ⟨2 * a * u * v, by rw [← hx]; ring⟩
  have hp : p = r + 2 * k := by dsimp [k]; omega
  have hrk : r + k = 2 * a * u * v := by
    apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2)
    calc
      _ = p + r := by rw [hp]; ring
      _ = _ := by rw [← hx]; ring
  have hdk : r ∣ 2 * k * u + v := by
    rw [hp, Nat.add_mul, Nat.add_assoc] at hd
    exact (Nat.dvd_add_iff_right (Nat.dvd_mul_right r u)).mpr hd
  have hmul : a * v * (2 * k * u + v) = r * k + (k ^ 2 + a * v ^ 2) := by
    calc
      _ = k * (2 * a * u * v) + a * v ^ 2 := by ring
      _ = _ := by rw [← hrk]; ring
  have hd' : r ∣ k ^ 2 + a * v ^ 2 :=
    (Nat.dvd_add_iff_right (Nat.dvd_mul_right r k)).mpr (hmul ▸ Dvd.dvd.mul_left hdk _)
  have hle : r ≤ k ^ 2 + a * v ^ 2 := Nat.le_of_dvd (by positivity) hd'
  have hg : 3 * a * v ≤ 5 * k := weighted_upper_offset_gap ha hu hv hr hrp hx hd
  have hsq : (3 * a * v) ^ 2 ≤ (5 * k) ^ 2 := by
    rw [pow_two, pow_two]
    exact Nat.mul_le_mul hg hg
  have hcoef : 9 * a * r ≤ (9 * a + 25) * k ^ 2 := by
    calc
      _ ≤ (9 * a) * (k ^ 2 + a * v ^ 2) := Nat.mul_le_mul_left _ hle
      _ = (9 * a) * k ^ 2 + (3 * a * v) ^ 2 := by ring
      _ ≤ (9 * a) * k ^ 2 + (5 * k) ^ 2 := Nat.add_le_add_left hsq _
      _ = _ := by ring
  refine ⟨?_, hcoef⟩
  refine Nat.le_of_mul_le_mul_left ?_ (show 0 < 9 * a by positivity)
  calc
    (9 * a) * r ≤ (9 * a + 25) * k ^ 2 := hcoef
    _ ≤ (9 * a * 4) * k ^ 2 := Nat.mul_le_mul_right _ (by omega)
    _ = (9 * a) * (4 * k ^ 2) := by ring

/-- Any fixed terminal interval of offsets misses the proper weighted
branch for arbitrarily large primes in the hard class `1 mod 840`. -/
theorem hard_primes_exclude_weighted_upper_offsets (B N : ℕ) :
    ∃ p : ℕ, p.Prime ∧ N < p ∧ p % 840 = 1 ∧
      ∀ a u v r s : ℕ, 0 < a → 2 ≤ u → 0 < v → 0 < r → r < p →
        p - r ≤ 2 * B → 4 * a * u * v = p + r →
        r * s = 4 * a * u ^ 2 + 1 → False := by
  let M := 840 * Nat.factorial (2 * B)
  have hM : M ≠ 0 := (Nat.mul_pos (by decide) (Nat.factorial_pos _)).ne'
  obtain ⟨p, hp, hpn, hmod⟩ := Nat.exists_prime_gt_modEq_one N hM
  have hp840 : p % 840 = 1 := hmod.of_dvd (show 840 ∣ M from Nat.dvd_mul_right _ _)
  refine ⟨p, hp, hpn, hp840, ?_⟩
  intro a u v r s ha hu hv hr hrp hgap hx hrs
  have he : (r * s) * v = (p * u + v) + r * u := by
    calc
      _ = (4 * a * u * v) * u + v := by rw [hrs]; ring
      _ = _ := by rw [hx]; ring
  have hd : r ∣ p * u + v := (Nat.dvd_add_iff_left (Nat.dvd_mul_right r u)).mpr
    ⟨s * v, by rw [← he]; ring⟩
  have h := weighted_upper_offset_gap ha hu hv hr hrp hx hd
  have hAv : 3 * a ≤ 3 * a * v := by
    simpa only [mul_one] using Nat.mul_le_mul_left (3 * a) (show 1 ≤ v from hv)
  have haB : a ≤ 2 * B := by omega
  obtain ⟨q, hqp, hqa, hqc⟩ := weighted_short_coefficient_prime hp (by omega) ha hv hr hrp hx hrs
  have hqB := (Nat.le_of_dvd ha hqa).trans haB
  have hqM : q ∣ M := (Nat.dvd_factorial hqp.pos hqB).trans (Nat.dvd_mul_left _ _)
  have hqmod : (p : ℤ) ≡ 1 [ZMOD (q : ℤ)] := Int.natCast_modEq_iff.mpr (hmod.of_dvd hqM)
  rw [jacobiSym.mod_left' hqmod, jacobiSym.one_left] at hqc
  norm_num at hqc

/-- If a modulator is chosen by `p = k*(s+1)+1`, a nonresidue coefficient
prime cannot come from `s+1`. It must divide `k*s+1` and see the same
quadratic character on `k` as on `p`. -/
theorem weighted_coefficient_prime_of_predecessor_modulator {p a u t s k q : ℕ}
    (hqp : q.Prime) (hqa : q ∣ a) (hqc : jacobiSym (p : ℤ) q = -1)
    (hprod : 4 * a * u * t = p * s + 1) (hp : p = k * (s + 1) + 1) :
    q ∣ k * s + 1 ∧ jacobiSym (k : ℤ) q = -1 := by
  have hfac : p * s + 1 = (s + 1) * (k * s + 1) := by rw [hp]; ring
  have hdiv : q ∣ p * s + 1 := ⟨4 * (a / q) * u * t, by
    rw [← hprod]
    have h := Nat.mul_div_cancel' hqa
    calc
      _ = 4 * (q * (a / q)) * u * t := by rw [h]
      _ = _ := by ring⟩
  rw [hfac] at hdiv
  have hleft : ¬ q ∣ s + 1 := by
    intro h
    have hm : p ≡ 1 [MOD q] := by
      rw [hp]
      simpa only [zero_add] using (Dvd.dvd.mul_left h k).modEq_zero_nat.add_right 1
    have hm' : (p : ℤ) ≡ 1 [ZMOD (q : ℤ)] := Int.natCast_modEq_iff.mpr hm
    rw [jacobiSym.mod_left' hm', jacobiSym.one_left] at hqc
    norm_num at hqc
  have hright := (hqp.dvd_mul.mp hdiv).resolve_left hleft
  have hpk : p = (k * s + 1) + k := by rw [hp]; ring
  have hm : p ≡ k [MOD q] := by
    rw [hpk]
    simpa only [zero_add] using hright.modEq_zero_nat.add_right k
  have hm' : (p : ℤ) ≡ (k : ℤ) [ZMOD (q : ℤ)] := Int.natCast_modEq_iff.mpr hm
  exact ⟨hright, (jacobiSym.mod_left' hm').symm.trans hqc⟩

/-- A square quotient of `p-1` cannot generate the modulator of a short
weighted witness. In particular this excludes `s = p-2`. -/
theorem weighted_short_no_square_predecessor {p a u t v r s b : ℕ}
    (hp : p.Prime) (hp8 : p % 8 = 1) (ha : 0 < a) (hv : 0 < v)
    (hr : 0 < r) (hrp : r < p) (hx : 4 * a * u * v = p + r)
    (hrs : r * s = 4 * a * u ^ 2 + 1) (hprod : 4 * a * u * t = p * s + 1) :
    p ≠ b ^ 2 * (s + 1) + 1 := by
  intro h
  obtain ⟨q, hqp, hqa, hqc⟩ := weighted_short_coefficient_prime hp hp8 ha hv hr hrp hx hrs
  have he := (weighted_coefficient_prime_of_predecessor_modulator hqp hqa hqc hprod h).2
  rw [Nat.cast_pow, jacobiSym.pow_left] at he
  nlinarith only [he, sq_nonneg (jacobiSym (b : ℤ) q)]

/-- The predecessor obstruction depends on the rational square class
of `s+1`, not on which of `p-1` and `s+1` divides the other. -/
theorem weighted_coefficient_prime_no_predecessor_square_product {p a u t s q : ℕ}
    (hp : 0 < p) (hq : q.Prime) (hqa : q ∣ a) (hqc : jacobiSym (p : ℤ) q = -1)
    (hprod : 4 * a * u * t = p * s + 1) :
    ¬ IsSquare ((p - 1) * (s + 1)) := by
  letI : Fact q.Prime := ⟨hq⟩
  have hn : ¬ IsSquare (p : ZMod q) := (legendreSym.eq_neg_one_iff' q).mp
    ((jacobiSym.legendreSym.to_jacobiSym q p).trans hqc)
  have hd : q ∣ p * s + 1 := by
    rw [← hprod]
    exact Dvd.dvd.mul_right (Dvd.dvd.mul_right (Dvd.dvd.mul_left hqa 4) u) t
  have hmod := (ZMod.natCast_zmod_eq_zero_iff_dvd (p * s + 1) q).mpr hd
  push_cast at hmod
  have hs0 : (s : ZMod q) + 1 ≠ 0 := by
    intro h
    have hh : (p : ZMod q) = 1 := by linear_combination (p : ZMod q) * h - hmod
    exact hn ⟨1, by rw [hh, one_mul]⟩
  rintro ⟨b, hb⟩
  have he := congrArg (fun n : ℕ => (n : ZMod q)) hb
  push_cast [show 1 ≤ p from hp] at he
  have hnorm : (p : ZMod q) * ((s : ZMod q) + 1) ^ 2 = (b : ZMod q) ^ 2 := by
    linear_combination ((s : ZMod q) + 1) * hmod + he
  apply hn
  refine ⟨(b : ZMod q) / ((s : ZMod q) + 1), ?_⟩
  rw [← pow_two, div_pow, eq_div_iff (pow_ne_zero 2 hs0)]
  exact hnorm

theorem weighted_modulator_no_predecessor_square_product {p a u t v s : ℕ}
    (hp : p.Prime) (hp8 : p % 8 = 1) (ha : 0 < a) (hv : 0 < v)
    (hut : u ≤ t) (hs : 1 < s)
    (hA : 4 * a * u * t = p * s + 1) (hS : s * v = u + t) :
    ¬ IsSquare ((p - 1) * (s + 1)) := by
  obtain ⟨r, hr4, hrp, hx, hrs, _⟩ :=
    weighted_modulator_coordinates_and_cap (by omega) hut hs hA hS
  obtain ⟨q, hq, hqa, hqc⟩ :=
    weighted_short_coefficient_prime hp hp8 ha hv (by omega) hrp hx hrs
  exact weighted_coefficient_prime_no_predecessor_square_product hp.pos hq hqa hqc hA

theorem adaptivePellWitness_iff_gcdCandidate_off_predecessor_square {p : ℕ}
    (hp : p.Prime) (hp8 : p % 8 = 1) :
    AdaptivePellWitness p ↔ ∃ s k : ℕ, AdaptivePellGcdCandidate p s k ∧
      ¬ IsSquare ((p - 1) * (s * k ^ 2 + 1)) := by
  have hp4 : p % 4 = 1 := by omega
  rw [adaptivePellWitness_iff_gcdCandidate hp4]
  constructor
  · rintro ⟨s, k, h⟩
    refine ⟨s, k, h, ?_⟩
    obtain ⟨hs4, hk1, hkodd, _, _, _, _, _, _, _, u, t, hu, ht, hd, hsum⟩ := h
    let S := s * k ^ 2
    have hs0 : 1 < S := by
      have hk0 : (1 : ℕ) ≤ k ^ 2 := Nat.succ_le_of_lt (Nat.pow_pos (by omega))
      have he := Nat.mul_le_mul_left s hk0
      dsimp [S]
      rw [mul_one] at he
      omega
    have hS4 : S % 4 = 3 := by
      have ho : k % 2 = 1 := Nat.odd_iff.mp hkodd
      have hk4 : k ^ 2 % 4 = 1 := by
        have hm := Nat.mod_mod_of_dvd k (by decide : 2 ∣ 4)
        have hlt := Nat.mod_lt k (by decide : 0 < 4)
        have he : k % 4 = 1 ∨ k % 4 = 3 := by omega
        rw [pow_two, Nat.mul_mod k k 4]
        rcases he with he | he <;> rw [he]
      dsimp [S]
      rw [Nat.mul_mod s (k ^ 2) 4, hs4, hk4]
    have hn : 4 * ((p * S + 1) / 4) = p * S + 1 := by
      have hm : (p * S + 1) % 4 = 0 := by rw [Nat.add_mod, Nat.mul_mod p S 4, hp4, hS4]
      omega
    obtain ⟨a, ha⟩ := hd
    obtain ⟨v, hv⟩ := hsum
    have hA : 4 * a * u * t = p * S + 1 := by rw [← hn, ha]; ring
    have ha0 : 0 < a := Nat.pos_of_ne_zero (fun e => by simp [e] at hA)
    have hv0 : 0 < v := Nat.pos_of_ne_zero (fun e => by simp [e, hu.ne'] at hv)
    rcases le_total u t with he | he
    · exact weighted_modulator_no_predecessor_square_product hp hp8 ha0 hv0 he hs0 hA hv.symm
    · exact weighted_modulator_no_predecessor_square_product hp hp8 ha0 hv0 he hs0
        (by simpa only [mul_assoc, mul_comm t u] using hA)
        (by simpa only [add_comm u t] using hv.symm)
  · rintro ⟨s, k, h, _⟩
    exact ⟨s, k, h⟩

/-- The proper weighted witness with a short-side bound and a gap from
the endpoint `r=p`. -/
def ShortSideWeightedModulator (p : ℕ) : Prop :=
  ∃ a u t v s r : ℕ, 0 < a ∧ 1 < u ∧ u < t ∧ 1 < v ∧ 11 ≤ s ∧ s % 4 = 3 ∧
    s ≠ 15 ∧ 0 < r ∧ r < p ∧ 4 * a * u * t = p * s + 1 ∧ s * v = u + t ∧
    4 * a * u * v = p + r ∧ r * s = 4 * a * u ^ 2 + 1 ∧ Nat.Coprime u v ∧
    (2 * a * v ^ 2 < p ∨ r * (r - 1) < p ∨ s * (s - 1) < p) ∧
    r ≤ 4 * ((p - r) / 2) ^ 2 ∧
    9 * a * r ≤ (9 * a + 25) * ((p - r) / 2) ^ 2 ∧
    (∀ d : ℕ, d ∣ p * u + v → ¬ 4 * u * v ∣ d + 1)

theorem shortSideWeightedModulator_of_rigid_ES {p : ℕ} (hp : RigidPrime p)
    (hED : ¬ ED2Witness p) (hUO : ¬ WeightedUOne p) (hES : ES p) :
    ShortSideWeightedModulator p := by
  have hp4 : p % 4 = 1 := by rcases hp.2.2.1 with h | h | h | h | h | h <;> omega
  obtain ⟨r, x, d, hr, hrp, hx, hd, hdx, hrd⟩ :=
    (ES_iff_weighted_short_offset_of_not_ED2 hp.1 hp4 hED).mp hES
  have hx0 : 0 < x := by omega
  obtain ⟨u, v, a, hu, hv, ha, huv, hxf, hdf⟩ := square_divisor_normal_form hx0 hd hdx
  have hu1 : 1 < u := by
    apply Classical.byContradiction
    intro h
    have e : u = 1 := by omega
    apply hUO
    exact ⟨a, r, v, ha, hr, hv, by simpa [hxf, e, mul_assoc] using hx,
      by simpa [hdf, e] using hrd⟩
  have hv1 : 1 < v := by
    apply Classical.byContradiction
    intro h
    have e : v = 1 := by omega
    have hx' : (p + r) / 4 = x := by omega
    have huX : u ∣ x := ⟨a * v, by rw [hxf]; ring⟩
    have he : p * u + 1 + r * u = 4 * d + 1 := by
      have hh : 4 * (a * u) = p + r := by simpa [hxf, e] using hx
      calc
        _ = (p + r) * u + 1 := by ring
        _ = _ := by rw [← hh, hdf]; ring
    apply hp.2.2.2.2.1 r (p * u) (by omega) (by
      rw [hx']; exact Nat.mul_dvd_mul (dvd_refl p) huX)
    exact (Nat.dvd_add_iff_left (Nat.dvd_mul_right r u)).mpr (he ▸ hrd)
  obtain ⟨s, hs⟩ := hrd
  have hm : 4 * a * u * (s * v) = p * s + (4 * a * u ^ 2 + 1) := by
    calc
      _ = (4 * x) * s := by rw [hxf]; ring
      _ = p * s + r * s := by rw [hx, Nat.add_mul]
      _ = _ := by rw [← hs, hdf]; ring
  have hlt : u < s * v := by
    apply Nat.lt_of_mul_lt_mul_left (a := 4 * a * u)
    have he : (4 * a * u) * u = 4 * a * u ^ 2 := by ring
    omega
  let t := s * v - u
  have ht : 0 < t := by dsimp [t]; omega
  have hS : s * v = u + t := by dsimp [t]; omega
  have hA : 4 * a * u * t = p * s + 1 := by
    rw [hS, Nat.mul_add] at hm
    have he : (4 * a * u) * u = 4 * a * u ^ 2 := by ring
    omega
  have hs4 : s % 4 = 3 := by
    have h4 : (p * s + 1) % 4 = 0 := Nat.mod_eq_zero_of_dvd ⟨a * u * t, by rw [← hA]; ring⟩
    have hm' : (p * s) % 4 = s % 4 := by rw [Nat.mul_mod, hp4, one_mul, Nat.mod_mod]
    omega
  have hsmall : ¬ (s = 3 ∨ s = 7 ∨ s = 15) := fun h =>
    hUO (weightedUOne_of_small_modulator hp4 h hA ⟨v, hS.symm⟩)
  have hs0 : 0 < s := by omega
  have hxa : 4 * a * u * v = p + r := by rw [← hx, hxf]; ring
  have hrs : r * s = 4 * a * u ^ 2 + 1 := by rw [← hs, hdf]; ring
  have hut : u < t := by
    apply Nat.lt_of_mul_lt_mul_left (a := 4 * a * u)
    have hlt' := Nat.mul_lt_mul_of_pos_right hrp hs0
    have he : (4 * a * u) * u = 4 * a * u ^ 2 := by ring
    omega
  have he : p * u + v + r * u = r * (s * v) := by
    calc
      _ = (4 * a * u * v) * u + v := by rw [hxa]; ring
      _ = (4 * a * u ^ 2 + 1) * v := by ring
      _ = _ := by rw [← hrs]; ring
  have hdiv : r ∣ p * u + v :=
    (Nat.dvd_add_iff_left (Nat.dvd_mul_right r u)).mpr ⟨s * v, he⟩
  obtain ⟨hgap, hquad⟩ := weighted_upper_offset_quadratic_gap ha hu1 hv hr hrp hxa hdiv
  exact ⟨a, u, t, v, s, r, ha, hu1, hut, hv1, by omega, hs4, by omega,
    hr, hrp, hA, hS, hxa, hrs, huv, weighted_short_side ha hu hs0 hrp hxa hrs,
    hgap, hquad,
    fun d hd hm => hED (ED2Witness_of_dual_factors hv hu
      (by simpa only [mul_assoc, mul_comm v u] using hm) hd)⟩

theorem properWeightedModulator_of_shortSide {p : ℕ} (h : ShortSideWeightedModulator p) :
    ProperWeightedModulator p := by
  obtain ⟨a, u, t, v, s, r, ha, hu, hut, hv, hs, hs4, hs15, _, _, hA, hS, _⟩ := h
  exact ⟨a, u, t, v, s, ha, hu, by omega, hv, hs, hs4, hs15, hA, hS⟩

theorem properWeightedModulator_of_rigid_ES {p : ℕ} (hp : RigidPrime p)
    (hED : ¬ ED2Witness p) (hUO : ¬ WeightedUOne p) (hES : ES p) :
    ProperWeightedModulator p :=
  properWeightedModulator_of_shortSide (shortSideWeightedModulator_of_rigid_ES hp hED hUO hES)

/-- After the weighted one-factor family, the three small modulator slices
cannot be part of the remaining existence obligation. -/
theorem erdos_242_iff_rigid_remaining_proper_weighted_modulator :
    (∀ n : ℕ, 2 < n → ∃ x y z : ℕ, 1 ≤ x ∧ x < y ∧ y < z ∧
      (4 / n : ℚ) = 1 / x + 1 / y + 1 / z) ↔
      (∀ p : ℕ, RigidPrime p → p % 360360 ∈ remaining360360Merged →
        120120 ≤ p → ¬ ED2Witness p → ¬ WeightedUOne p → ProperWeightedModulator p) := by
  rw [erdos_242_iff_rigid_remaining360360_merged_after_block]
  constructor
  · intro h p hp hm hge hED hUO
    exact properWeightedModulator_of_rigid_ES hp hED hUO (h p hp hm hge)
  · intro h p hp hm hge
    have hp4 : p % 4 = 1 := by rcases hp.2.2.1 with h | h | h | h | h | h <;> omega
    by_cases hED : ED2Witness p
    · exact ES_of_ED2Witness hp.1.pos hED
    by_cases hUO : WeightedUOne p
    · exact ES_of_weightedUOne hp.1 hp4 hUO
    exact ES_of_properWeightedModulator hp.1 hp4 (h p hp hm hge hED hUO)

theorem erdos_242_iff_rigid_remaining_mod17_proper_weighted_modulator :
    (∀ n : ℕ, 2 < n → ∃ x y z : ℕ, 1 ≤ x ∧ x < y ∧ y < z ∧
      (4 / n : ℚ) = 1 / x + 1 / y + 1 / z) ↔
      (∀ p : ℕ, RigidPrime p → RemainingAfterMod17Lift p →
        120120 ≤ p → ¬ ED2Witness p → ¬ WeightedUOne p → ProperWeightedModulator p) := by
  rw [erdos_242_iff_rigid_remaining_mod17_lift]
  constructor
  · intro h p hp hm hge hED hUO
    exact properWeightedModulator_of_rigid_ES hp hED hUO (h p hp hm hge)
  · intro h p hp hm hge
    have hp4 : p % 4 = 1 := by rcases hp.2.2.1 with h | h | h | h | h | h <;> omega
    by_cases hED : ED2Witness p
    · exact ES_of_ED2Witness hp.1.pos hED
    by_cases hUO : WeightedUOne p
    · exact ES_of_weightedUOne hp.1 hp4 hUO
    exact ES_of_properWeightedModulator hp.1 hp4 (h p hp hm hge hED hUO)

theorem erdos_242_iff_rigid_remaining_mod17_and19_proper_weighted_modulator :
    (∀ n : ℕ, 2 < n → ∃ x y z : ℕ, 1 ≤ x ∧ x < y ∧ y < z ∧
      (4 / n : ℚ) = 1 / x + 1 / y + 1 / z) ↔
      (∀ p : ℕ, RigidPrime p → RemainingAfterMod17And19 p →
        120120 ≤ p → ¬ ED2Witness p → ¬ WeightedUOne p → ProperWeightedModulator p) := by
  rw [erdos_242_iff_rigid_remaining_mod17_and19]
  constructor
  · intro h p hp hm hge hED hUO
    exact properWeightedModulator_of_rigid_ES hp hED hUO (h p hp hm hge)
  · intro h p hp hm hge
    have hp4 : p % 4 = 1 := by rcases hp.2.2.1 with h | h | h | h | h | h <;> omega
    by_cases hED : ED2Witness p
    · exact ES_of_ED2Witness hp.1.pos hED
    by_cases hUO : WeightedUOne p
    · exact ES_of_weightedUOne hp.1 hp4 hUO
    exact ES_of_properWeightedModulator hp.1 hp4 (h p hp hm hge hED hUO)

/-- Preserve the full post-sieve obligation, with a short-side bound in
the weighted branch. -/
theorem erdos_242_iff_rigid_remaining_mod17_and19_short_side :
    (∀ n : ℕ, 2 < n → ∃ x y z : ℕ, 1 ≤ x ∧ x < y ∧ y < z ∧
      (4 / n : ℚ) = 1 / x + 1 / y + 1 / z) ↔
      (∀ p : ℕ, RigidPrime p → RemainingAfterMod17And19 p →
        120120 ≤ p → ¬ ED2Witness p → ¬ WeightedUOne p → ShortSideWeightedModulator p) := by
  rw [erdos_242_iff_rigid_remaining_mod17_and19_proper_weighted_modulator]
  constructor
  · intro h p hp hm hge hED hUO
    have hp4 : p % 4 = 1 := by rcases hp.2.2.1 with h | h | h | h | h | h <;> omega
    exact shortSideWeightedModulator_of_rigid_ES hp hED hUO
      (ES_of_properWeightedModulator hp.1 hp4 (h p hp hm hge hED hUO))
  · intro h p hp hm hge hED hUO
    exact properWeightedModulator_of_shortSide (h p hp hm hge hED hUO)

/-- The exact remaining obligation with both the ED2 exclusion and the
weighted witness stated in short-side coordinates. -/
theorem erdos_242_iff_rigid_remaining_mod17_and19_two_short_sides :
    (∀ n : ℕ, 2 < n → ∃ x y z : ℕ, 1 ≤ x ∧ x < y ∧ y < z ∧
      (4 / n : ℚ) = 1 / x + 1 / y + 1 / z) ↔
      (∀ p : ℕ, RigidPrime p → RemainingAfterMod17And19 p → 120120 ≤ p →
        ¬ (SmallOffsetED2 p ∨ SmallDualED2 p) → ¬ WeightedUOne p →
        ShortSideWeightedModulator p) := by
  rw [erdos_242_iff_rigid_remaining_mod17_and19_short_side]
  have hp4 {p : ℕ} (hp : RigidPrime p) : p % 4 = 1 := by
    rcases hp.2.2.1 with h | h | h | h | h | h <;> omega
  constructor
  · intro h p hp hm hge he hu
    exact h p hp hm hge (fun hd => he ((ed2_iff_small_side hp.1 (hp4 hp)).mp hd)) hu
  · intro h p hp hm hge he hu
    exact h p hp hm hge (fun hd => he ((ed2_iff_small_side hp.1 (hp4 hp)).mpr hd)) hu

theorem erdos_242_iff_rigid_remaining_mod17_and19_and23_two_short_sides :
    (∀ n : ℕ, 2 < n → ∃ x y z : ℕ, 1 ≤ x ∧ x < y ∧ y < z ∧
      (4 / n : ℚ) = 1 / x + 1 / y + 1 / z) ↔
      (∀ p : ℕ, RigidPrime p → RemainingAfterMod17And19And23 p → 120120 ≤ p →
        ¬ (SmallOffsetED2 p ∨ SmallDualED2 p) → ¬ WeightedUOne p →
        ShortSideWeightedModulator p) := by
  rw [erdos_242_iff_rigid_remaining_mod17_and19_and23]
  have hp4 {p : ℕ} (hp : RigidPrime p) : p % 4 = 1 := by
    rcases hp.2.2.1 with h | h | h | h | h | h <;> omega
  constructor
  · intro h p hp hm hge he hu
    exact shortSideWeightedModulator_of_rigid_ES hp
      (fun hd => he ((ed2_iff_small_side hp.1 (hp4 hp)).mp hd)) hu (h p hp hm hge)
  · intro h p hp hm hge
    by_cases he : SmallOffsetED2 p ∨ SmallDualED2 p
    · exact ES_of_ED2Witness hp.1.pos ((ed2_iff_small_side hp.1 (hp4 hp)).mpr he)
    by_cases hu : WeightedUOne p
    · exact ES_of_weightedUOne hp.1 (hp4 hp) hu
    exact ES_of_properWeightedModulator hp.1 (hp4 hp)
      (properWeightedModulator_of_shortSide (h p hp hm hge he hu))

/-- The post-sieve obligation using the reduced, rather than unrestricted,
unit-factor weighted test. -/
theorem erdos_242_iff_rigid_remaining_restricted_unit_side :
    (∀ n : ℕ, 2 < n → ∃ x y z : ℕ, 1 ≤ x ∧ x < y ∧ y < z ∧
      (4 / n : ℚ) = 1 / x + 1 / y + 1 / z) ↔
      (∀ p : ℕ, RigidPrime p → RemainingAfterMod17And19And23 p → 120120 ≤ p →
        ¬ (SmallOffsetED2 p ∨ SmallDualED2 p) → ¬ RestrictedWeightedUOne p →
        ShortSideWeightedModulator p) := by
  rw [erdos_242_iff_rigid_remaining_mod17_and19_and23_two_short_sides]
  have hunit {p : ℕ} (hp : RigidPrime p) (he : ¬ (SmallOffsetED2 p ∨ SmallDualED2 p)) :
      WeightedUOne p ↔ RestrictedWeightedUOne p := by
    have hp4 : p % 4 = 1 := by rcases hp.2.2.1 with h | h | h | h | h | h <;> omega
    exact weightedUOne_iff_restricted_of_not_ED2 hp.1 hp4
      (fun h => he ((ed2_iff_small_side hp.1 hp4).mp h))
  constructor
  · intro h p hp hm hge he hu
    exact h p hp hm hge he (fun hw => hu ((hunit hp he).mp hw))
  · intro h p hp hm hge he hu
    exact h p hp hm hge he (fun hw => hu ((hunit hp he).mpr hw))

/-- The same post-sieve obligation in canonical quadratic coordinates. -/
theorem erdos_242_iff_rigid_remaining_canonical_quadratic :
    (∀ n : ℕ, 2 < n → ∃ x y z : ℕ, 1 ≤ x ∧ x < y ∧ y < z ∧
      (4 / n : ℚ) = 1 / x + 1 / y + 1 / z) ↔
      (∀ p : ℕ, RigidPrime p → RemainingAfterMod17And19And23 p → 120120 ≤ p →
        ¬ (SmallOffsetED2 p ∨ SmallDualED2 p) → ¬ RestrictedWeightedUOne p →
        CanonicalWeightedQuadraticWitness p) := by
  rw [erdos_242_iff_rigid_remaining_restricted_unit_side]
  have hp8 {p : ℕ} (hp : RigidPrime p) : p % 8 = 1 := by
    rcases hp.2.2.1 with h | h | h | h | h | h <;> omega
  constructor
  · intro h p hp hm hge he hu
    have hp4 : p % 4 = 1 := by have := hp8 hp; omega
    have hed : ¬ ED2Witness p := fun e => he ((ed2_iff_small_side hp.1 hp4).mp e)
    have hES := ES_of_properWeightedModulator hp.1 hp4
      (properWeightedModulator_of_shortSide (h p hp hm hge he hu))
    exact (weighted_quadratic_iff_canonical hp.1 (hp8 hp)).mp
      ((rigid_weighted_short_iff_quadratic hp).mp
        ((ES_iff_weighted_short_offset_of_not_ED2 hp.1 hp4 hed).mp hES))
  · intro h p hp hm hge he hu
    have hp4 : p % 4 = 1 := by have := hp8 hp; omega
    have hed : ¬ ED2Witness p := fun e => he ((ed2_iff_small_side hp.1 hp4).mp e)
    have hUO : ¬ WeightedUOne p :=
      fun e => hu ((weightedUOne_iff_restricted_of_not_ED2 hp.1 hp4 hed).mp e)
    have hw := (weighted_quadratic_iff_canonical hp.1 (hp8 hp)).mpr (h p hp hm hge he hu)
    exact shortSideWeightedModulator_of_rigid_ES hp hed hUO
      ((ES_iff_weighted_short_offset_of_not_ED2 hp.1 hp4 hed).mpr
        ((rigid_weighted_short_iff_quadratic hp).mpr hw))

theorem erdos_242_iff_rigid_remaining_irredundant_quadratic :
    (∀ n : ℕ, 2 < n → ∃ x y z : ℕ, 1 ≤ x ∧ x < y ∧ y < z ∧
      (4 / n : ℚ) = 1 / x + 1 / y + 1 / z) ↔
      (∀ p : ℕ, RigidPrime p → RemainingAfterMod17And19And23 p → 120120 ≤ p →
        ¬ (SmallOffsetED2 p ∨ SmallDualED2 p) → ¬ RestrictedWeightedUOne p →
        IrredundantWeightedQuadraticWitness p) := by
  rw [erdos_242_iff_rigid_remaining_canonical_quadratic]
  exact ⟨fun h p hp hm hge he hu =>
    (canonical_weighted_iff_irredundant hp.1).mp (h p hp hm hge he hu),
    fun h p hp hm hge he hu =>
      (canonical_weighted_iff_irredundant hp.1).mpr (h p hp hm hge he hu)⟩

theorem erdos_242_iff_rigid_remaining_shifted_square :
    (∀ n : ℕ, 2 < n → ∃ x y z : ℕ, 1 ≤ x ∧ x < y ∧ y < z ∧
      (4 / n : ℚ) = 1 / x + 1 / y + 1 / z) ↔
      (∀ p : ℕ, RigidPrime p → RemainingAfterMod17And19And23 p → 120120 ≤ p →
        ¬ (SmallOffsetED2 p ∨ SmallDualED2 p) → ¬ RestrictedWeightedUOne p →
        ShiftedSquareWitness p) := by
  rw [erdos_242_iff_rigid_remaining_restricted_unit_side]
  constructor
  · intro h p hp hm hge he hu
    obtain ⟨a, u, t, v, s, r, ha, _, hut, hv, _, hs, _, _, _, hprod, hsum, _⟩ :=
      h p hp hm hge he hu
    exact shiftedSquareWitness_of_modulator ha hut hv hs hsum hprod
  · intro h p hp hm hge he hu
    have hp4 : p % 4 = 1 := by rcases hp.2.2.1 with h | h | h | h | h | h <;> omega
    have hED : ¬ ED2Witness p := fun hd => he ((ed2_iff_small_side hp.1 hp4).mp hd)
    have hUO : ¬ WeightedUOne p :=
      fun hw => hu ((weightedUOne_iff_restricted_of_not_ED2 hp.1 hp4 hED).mp hw)
    exact shortSideWeightedModulator_of_rigid_ES hp hED hUO
      (ES_of_shiftedSquareWitness hp.1 hp4 (h p hp hm hge he hu))

/-- The verified modulator-23 constructions can be discharged before
asking for a shifted-square witness on the remaining primes. -/
theorem erdos_242_iff_rigid_remaining_after_23_factors :
    (∀ n : ℕ, 2 < n → ∃ x y z : ℕ, 1 ≤ x ∧ x < y ∧ y < z ∧
      (4 / n : ℚ) = 1 / x + 1 / y + 1 / z) ↔
      (∀ p : ℕ, RigidPrime p → RemainingAfterMod17And19And23 p → 120120 ≤ p →
        ¬ (SmallOffsetED2 p ∨ SmallDualED2 p) → ¬ RestrictedWeightedUOne p →
        ¬ (∃ t : ℕ, 20 < t ∧ t % 23 = 20 ∧ 12 * t ∣ 23 * p + 1) →
        ¬ SignedFactors23 p → ¬ BaseSignedFactors23 p → ES p) := by
  rw [erdos_242_iff_rigid_remaining_mod17_and19_and23]
  constructor
  · intro h p hp hm hge _ _ _ _ _
    exact h p hp hm hge
  · intro h p hp hm hge
    have hp4 : p % 4 = 1 := by rcases hp.2.2.1 with h | h | h | h | h | h <;> omega
    by_cases hED : SmallOffsetED2 p ∨ SmallDualED2 p
    · exact ES_of_ED2Witness hp.1.pos ((ed2_iff_small_side hp.1 hp4).mpr hED)
    have he : ¬ ED2Witness p := fun h => hED ((ed2_iff_small_side hp.1 hp4).mp h)
    by_cases hU : RestrictedWeightedUOne p
    · exact ES_of_weightedUOne hp.1 hp4
        ((weightedUOne_iff_restricted_of_not_ED2 hp.1 hp4 he).mpr hU)
    by_cases hd : ∃ t : ℕ, 20 < t ∧ t % 23 = 20 ∧ 12 * t ∣ 23 * p + 1
    · obtain ⟨t, h20, h23, ht⟩ := hd
      exact ES_of_23_divisor hp.1.one_lt h20 h23 ht
    by_cases hs : SignedFactors23 p
    · exact ES_of_signedFactors23 hp.1 hp4 hs
    by_cases hb : BaseSignedFactors23 p
    · exact ES_of_baseSignedFactors23 hp.1 hp4 hb
    exact h p hp hm hge hED hU hd hs hb

/-- Replace the modulator-23 tests by the exact obstruction on their
shared quotient. The universal residual existence statement remains open. -/
theorem erdos_242_iff_rigid_remaining_modulator23_obstruction :
    (∀ n : ℕ, 2 < n → ∃ x y z : ℕ, 1 ≤ x ∧ x < y ∧ y < z ∧
      (4 / n : ℚ) = 1 / x + 1 / y + 1 / z) ↔
      (∀ p : ℕ, RigidPrime p → RemainingAfterMod17And19And23 p → 120120 ≤ p →
        ¬ (SmallOffsetED2 p ∨ SmallDualED2 p) → ¬ RestrictedWeightedUOne p →
        Modulator23Obstruction ((23 * p + 1) / 24) → ES p) := by
  rw [erdos_242_iff_rigid_remaining_after_23_factors]
  constructor
  · intro h p hp hs hge he hu ho
    have hp4 : p % 4 = 1 := by rcases hp.2.2.1 with h | h | h | h | h | h <;> omega
    by_cases hd : ∃ t : ℕ, 20 < t ∧ t % 23 = 20 ∧ 12 * t ∣ 23 * p + 1
    · obtain ⟨t, h20, h23, ht⟩ := hd
      exact ES_of_23_divisor hp.1.one_lt h20 h23 ht
    by_cases hS : SignedFactors23 p
    · exact ES_of_signedFactors23 hp.1 hp4 hS
    by_cases hb : BaseSignedFactors23 p
    · exact ES_of_baseSignedFactors23 hp.1 hp4 hb
    exact h p hp hs hge he hu hd hS hb
  · intro h p hp hs hge he hu _ _ hb
    have hp24 : p % 24 = 1 := by rcases hp.2.2.1 with h | h | h | h | h | h <;> omega
    have hq : 24 * ((23 * p + 1) / 24) = 23 * p + 1 := by omega
    exact h p hp hs hge he hu (modulator23_obstruction_of_no_base hq hb)

/-- The Pell transfers discharge some of the exact modulator-23
obstructions before the residual existence step. -/
theorem erdos_242_iff_rigid_remaining_after_pell_transfer :
    (∀ n : ℕ, 2 < n → ∃ x y z : ℕ, 1 ≤ x ∧ x < y ∧ y < z ∧
      (4 / n : ℚ) = 1 / x + 1 / y + 1 / z) ↔
      (∀ p : ℕ, RigidPrime p → RemainingAfterMod17And19And23 p → 120120 ≤ p →
        ¬ (SmallOffsetED2 p ∨ SmallDualED2 p) → ¬ RestrictedWeightedUOne p →
        Modulator23Obstruction ((23 * p + 1) / 24) → ¬ PellModulator23Witness p → ES p) := by
  rw [erdos_242_iff_rigid_remaining_modulator23_obstruction]
  constructor
  · intro h p hp hs hge he hu ho _
    exact h p hp hs hge he hu ho
  · intro h p hp hs hge he hu ho
    by_cases hw : PellModulator23Witness p
    · have hp4 : p % 4 = 1 := by rcases hp.2.2.1 with h | h | h | h | h | h <;> omega
      exact ES_of_pellModulator23Witness hp.1 hp4 hw
    · exact h p hp hs hge he hu ho hw

theorem erdos_242_iff_rigid_remaining_after_weighted_pell_transfer :
    (∀ n : ℕ, 2 < n → ∃ x y z : ℕ, 1 ≤ x ∧ x < y ∧ y < z ∧
      (4 / n : ℚ) = 1 / x + 1 / y + 1 / z) ↔
      (∀ p : ℕ, RigidPrime p → RemainingAfterMod17And19And23 p → 120120 ≤ p →
        ¬ (SmallOffsetED2 p ∨ SmallDualED2 p) → ¬ RestrictedWeightedUOne p →
        Modulator23Obstruction ((23 * p + 1) / 24) → ¬ WeightedPellModulator23Witness p → ES p) := by
  rw [erdos_242_iff_rigid_remaining_modulator23_obstruction]
  constructor
  · intro h p hp hs hge he hu ho _
    exact h p hp hs hge he hu ho
  · intro h p hp hs hge he hu ho
    by_cases hw : WeightedPellModulator23Witness p
    · have hp4 : p % 4 = 1 := by rcases hp.2.2.1 with h | h | h | h | h | h <;> omega
      exact ES_of_weightedPellModulator23Witness hp.1 hp4 hw
    · exact h p hp hs hge he hu ho hw

theorem erdos_242_iff_rigid_remaining_after_adaptive_pell :
    (∀ n : ℕ, 2 < n → ∃ x y z : ℕ, 1 ≤ x ∧ x < y ∧ y < z ∧
      (4 / n : ℚ) = 1 / x + 1 / y + 1 / z) ↔
      (∀ p : ℕ, RigidPrime p → RemainingAfterMod17And19And23 p → 120120 ≤ p →
        ¬ (SmallOffsetED2 p ∨ SmallDualED2 p) → ¬ RestrictedWeightedUOne p →
        Modulator23Obstruction ((23 * p + 1) / 24) → ¬ WeightedPellModulator23Witness p →
        ¬ AdaptivePellEightWitness p → ES p) := by
  rw [erdos_242_iff_rigid_remaining_after_weighted_pell_transfer]
  constructor
  · intro h p hp hs hge he hu ho hw _
    exact h p hp hs hge he hu ho hw
  · intro h p hp hs hge he hu ho hw
    by_cases hn : AdaptivePellEightWitness p
    · have hp4 : p % 4 = 1 := by rcases hp.2.2.1 with h | h | h | h | h | h <;> omega
      exact ES_of_adaptivePellEightWitness hp.1 hp4 hn
    · exact h p hp hs hge he hu ho hw hn

theorem erdos_242_iff_rigid_remaining_after_variable_coefficient_pell :
    (∀ n : ℕ, 2 < n → ∃ x y z : ℕ, 1 ≤ x ∧ x < y ∧ y < z ∧
      (4 / n : ℚ) = 1 / x + 1 / y + 1 / z) ↔
      (∀ p : ℕ, RigidPrime p → RemainingAfterMod17And19And23 p → 120120 ≤ p →
        ¬ (SmallOffsetED2 p ∨ SmallDualED2 p) → ¬ RestrictedWeightedUOne p →
        Modulator23Obstruction ((23 * p + 1) / 24) → ¬ WeightedPellModulator23Witness p →
        ¬ AdaptivePellWitness p → ES p) := by
  rw [erdos_242_iff_rigid_remaining_after_adaptive_pell]
  constructor
  · intro h p hp hs hge he hu ho hw ha
    exact h p hp hs hge he hu ho hw (fun h8 => ha (adaptivePellWitness_of_eight h8))
  · intro h p hp hs hge he hu ho hw _
    by_cases ha : AdaptivePellWitness p
    · have hp4 : p % 4 = 1 := by rcases hp.2.2.1 with h | h | h | h | h | h <;> omega
      exact ES_of_adaptivePellWitness hp.1 hp4 ha
    · exact h p hp hs hge he hu ho hw ha

theorem erdos_242_iff_rigid_remaining_after_signed_factor_modulator :
    (∀ n : ℕ, 2 < n → ∃ x y z : ℕ, 1 ≤ x ∧ x < y ∧ y < z ∧
      (4 / n : ℚ) = 1 / x + 1 / y + 1 / z) ↔
      (∀ p : ℕ, RigidPrime p → RemainingAfterMod17And19And23 p → 120120 ≤ p →
        ¬ (SmallOffsetED2 p ∨ SmallDualED2 p) → ¬ RestrictedWeightedUOne p →
        Modulator23Obstruction ((23 * p + 1) / 24) → ¬ WeightedPellModulator23Witness p →
        ¬ AdaptivePellWitness p → ¬ SignedFactorModulatorWitness p → ES p) := by
  rw [erdos_242_iff_rigid_remaining_after_variable_coefficient_pell]
  constructor
  · intro h p hp hs hge he hu ho hw ha _
    exact h p hp hs hge he hu ho hw ha
  · intro h p hp hs hge he hu ho hw ha
    by_cases hf : SignedFactorModulatorWitness p
    · have hp4 : p % 4 = 1 := by rcases hp.2.2.1 with h | h | h | h | h | h <;> omega
      exact ES_of_signedFactorModulatorWitness hp.1 hp4 hf
    · exact h p hp hs hge he hu ho hw ha hf

/-- The unrestricted signed test, together with ED2, is exhaustive.
The unresolved step is proving this disjunction for every residual prime. -/
theorem erdos_242_iff_rigid_remaining_ed2_or_signed :
    (∀ n : ℕ, 2 < n → ∃ x y z : ℕ, 1 ≤ x ∧ x < y ∧ y < z ∧
      (4 / n : ℚ) = 1 / x + 1 / y + 1 / z) ↔
      (∀ p : ℕ, RigidPrime p → RemainingAfterMod17And19And23 p → 120120 ≤ p →
        ED2Witness p ∨ SignedFactorModulatorWitness p) := by
  rw [erdos_242_iff_rigid_remaining_mod17_and19_and23]
  constructor
  · intro h p hp hs hge
    have hp4 : p % 4 = 1 := by rcases hp.2.2.1 with hh | hh | hh | hh | hh | hh <;> omega
    exact (ES_iff_ED2_or_signedFactorModulatorWitness hp.1 hp4).mp (h p hp hs hge)
  · intro h p hp hs hge
    have hp4 : p % 4 = 1 := by rcases hp.2.2.1 with hh | hh | hh | hh | hh | hh <;> omega
    exact (ES_iff_ED2_or_signedFactorModulatorWitness hp.1 hp4).mpr (h p hp hs hge)

private def extra47Rules : List ResidueRule :=
  [.unweighted 17 9 611 287, .unweighted 4 3 47 11, .unweighted 3 2 47 15,
   .unweighted 9 17 611 66, .unweighted 2 3 47 22, .unweighted 2 1 47 23,
   .unweighted 3 4 47 30, .unweighted 3 1 47 31, .unweighted 1 12 47 35,
   .unweighted 6 1 47 39, .unweighted 1 6 47 41, .unweighted 1 4 47 43,
   .unweighted 1 3 47 44, .unweighted 1 2 47 45, .unweighted 1 1 47 46,
   .weighted 47 1 27 161, .weighted 47 1 7 181]

private theorem extra47Rules_checked :
    extra47Rules.all (fun w => w.valid && decide (w.period ∣ 2444)) = true := by decide

def mod47LiftMatches (p : ℕ) : Bool := extra47Rules.any (ResidueRule.matches (p % 2444))

def RemainingAfterMod17And19And23And47 (p : ℕ) : Prop :=
  RemainingAfterMod17And19And23 p ∧ p % 47 ≠ 0 ∧ mod47LiftMatches p = false

/-- The modulo-47 rules are checked constructors, not a further existence hypothesis. -/
theorem erdos_242_iff_rigid_remaining_through47 :
    (∀ n : ℕ, 2 < n → ∃ x y z : ℕ, 1 ≤ x ∧ x < y ∧ y < z ∧
      (4 / n : ℚ) = 1 / x + 1 / y + 1 / z) ↔
      (∀ p : ℕ, RigidPrime p → RemainingAfterMod17And19And23And47 p → 120120 ≤ p →
        ED2Witness p ∨ SignedFactorModulatorWitness p) := by
  rw [erdos_242_iff_rigid_remaining_ed2_or_signed]
  constructor
  · intro h p hp hs hn
    exact h p hp hs.1 hn
  · intro h p hp hs hn
    by_cases hm : mod47LiftMatches p = true
    · have hp4 : p % 4 = 1 := by rcases hp.2.2.1 with hh | hh | hh | hh | hh | hh <;> omega
      exact (ES_iff_ED2_or_signedFactorModulatorWitness hp.1 hp4).mp
        (es_of_checked_rule hp.1 hp4 extra47Rules_checked hm)
    · exact h p hp ⟨hs, prime_mod_ne_zero_of_lt hp.1 (q := 47) (by decide) (by omega),
        by simp [hm]⟩ hn

/-- After the modulo-47 sieve and the two proved alternatives, the proper
weighted witness must in particular escape the dual class on its entire line. -/
theorem erdos_242_iff_rigid_remaining_through47_shortSide :
    (∀ n : ℕ, 2 < n → ∃ x y z : ℕ, 1 ≤ x ∧ x < y ∧ y < z ∧
      (4 / n : ℚ) = 1 / x + 1 / y + 1 / z) ↔
      (∀ p : ℕ, RigidPrime p → RemainingAfterMod17And19And23And47 p → 120120 ≤ p →
        ¬ ED2Witness p → ¬ WeightedUOne p → ShortSideWeightedModulator p) := by
  rw [erdos_242_iff_rigid_remaining_through47]
  have hp4 {p : ℕ} (hp : RigidPrime p) : p % 4 = 1 := by
    rcases hp.2.2.1 with h | h | h | h | h | h <;> omega
  constructor
  · intro h p hp hs hn hED hUO
    exact shortSideWeightedModulator_of_rigid_ES hp hED hUO
      ((ES_iff_ED2_or_signedFactorModulatorWitness hp.1 (hp4 hp)).mpr (h p hp hs hn))
  · intro h p hp hs hn
    by_cases hED : ED2Witness p
    · exact Or.inl hED
    apply (ES_iff_ED2_or_signedFactorModulatorWitness hp.1 (hp4 hp)).mp
    by_cases hUO : WeightedUOne p
    · exact ES_of_weightedUOne hp.1 (hp4 hp) hUO
    exact ES_of_properWeightedModulator hp.1 (hp4 hp)
      (properWeightedModulator_of_shortSide (h p hp hs hn hED hUO))

/-- After the two standard alternatives, the exact modulator tests further
restrict the proper weighted problem. -/
theorem erdos_242_iff_rigid_remaining_through47_modulators11_23 :
    (∀ n : ℕ, 2 < n → ∃ x y z : ℕ, 1 ≤ x ∧ x < y ∧ y < z ∧
      (4 / n : ℚ) = 1 / x + 1 / y + 1 / z) ↔
      (∀ p : ℕ, RigidPrime p → RemainingAfterMod17And19And23And47 p → 120120 ≤ p →
        ¬ ED2Witness p → ¬ WeightedUOne p → Modulator11Obstruction ((11*p+1)/12) →
        Modulator23Obstruction ((23*p+1)/24) → ShortSideWeightedModulator p) := by
  rw [erdos_242_iff_rigid_remaining_through47_shortSide]
  constructor
  · intro h p hp hs hn he hu _ _
    exact h p hp hs hn he hu
  · intro h p hp hs hn he hu
    have hp24 : p % 24 = 1 := by rcases hp.2.2.1 with hh | hh | hh | hh | hh | hh <;> omega
    have hp4 : p % 4 = 1 := by omega
    have hm11 : 12*((11*p+1)/12) = 11*p+1 := by omega
    have hm23 : 24*((23*p+1)/24) = 23*p+1 := by omega
    by_cases h11 : BaseSignedFactors11 ((11*p+1)/12)
    · exact shortSideWeightedModulator_of_rigid_ES hp he hu
        (ES_of_baseSignedFactors11 hp.1 hp4 hm11 h11)
    by_cases h23 : BaseSignedFactors23 p
    · exact shortSideWeightedModulator_of_rigid_ES hp he hu (ES_of_baseSignedFactors23 hp.1 hp4 h23)
    exact h p hp hs hn he hu (modulator11_obstruction_of_no_base hm11 h11)
      (modulator23_obstruction_of_no_base hm23 h23)

private theorem prime_78771881 : Nat.Prime 78771881 := by
  apply lucas_primality _ (6 : ZMod 78771881)
  · reduce_mod_char
  · intro q hq hd
    change q ∣ ([2, 2, 2, 5, 11, 17, 10531] : List ℕ).prod at hd
    obtain ⟨a, ha, hqa⟩ := ((Nat.prime_iff.mp hq).dvd_prod_iff).mp hd
    have haP : a.Prime := by
      simp at ha
      rcases ha with rfl | rfl | rfl | rfl | rfl <;> norm_num
    have he : q = a := (haP.eq_one_or_self_of_dvd q hqa).resolve_left hq.ne_one
    subst q
    simp at ha
    rcases ha with rfl | rfl | rfl | rfl | rfl <;> reduce_mod_char <;> decide

private theorem prime_7332874402291 : Nat.Prime 7332874402291 := by
  apply lucas_primality _ (2 : ZMod 7332874402291)
  · reduce_mod_char
  · intro q hq hd
    change q ∣ ([2, 3, 5, 29, 107, 78771881] : List ℕ).prod at hd
    obtain ⟨a, ha, hqa⟩ := ((Nat.prime_iff.mp hq).dvd_prod_iff).mp hd
    have haP : a.Prime := by
      simp at ha
      rcases ha with rfl | rfl | rfl | rfl | rfl | rfl
      · norm_num
      · norm_num
      · norm_num
      · norm_num
      · norm_num
      · exact prime_78771881
    have he : q = a := (haP.eq_one_or_self_of_dvd q hqa).resolve_left hq.ne_one
    subst q
    simp at ha
    rcases ha with rfl | rfl | rfl | rfl | rfl | rfl <;> reduce_mod_char <;> decide

private theorem prime_122427120455641 : Nat.Prime 122427120455641 := by
  apply lucas_primality _ (62 : ZMod 122427120455641)
  · reduce_mod_char
  · intro q hq hd
    change q ∣ ([2, 2, 2, 3, 3, 5, 7, 7, 11, 13, 17, 19, 23, 47, 139] : List ℕ).prod at hd
    obtain ⟨a, ha, hqa⟩ := ((Nat.prime_iff.mp hq).dvd_prod_iff).mp hd
    have haP : a.Prime := by
      simp at ha
      rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
    have he : q = a := (haP.eq_one_or_self_of_dvd q hqa).resolve_left hq.ne_one
    subst q
    simp at ha
    rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> reduce_mod_char <;> decide

private theorem modulator11_example_remaining : RemainingAfterMod17And19And23And47 122427120455641 := by
  refine ⟨remaining_after_mod23_of_one_mod_full_period (by norm_num), by norm_num, ?_⟩
  have hh : 122427120455641 % 2444 = 1 := by norm_num
  unfold mod47LiftMatches
  rw [hh]
  decide

private theorem modulator11_example_factors : BaseSignedFactors11 112224860417671 := by
  refine ⟨1861, 2, by decide, ?_, Or.inr ⟨5591, 1, by decide, by decide, ?_, ?_⟩⟩
  · change ((1861 : ℕ) : ZMod 11) = -pow11 2
    rw [(ZMod.natCast_eq_natCast_iff _ _ _).mpr (show 1861 ≡ 2 [MOD 11] by decide)]
    decide
  · change ((5591 : ℕ) : ZMod 11) = pow11 1
    rw [(ZMod.natCast_eq_natCast_iff _ _ _).mpr (show 5591 ≡ 3 [MOD 11] by decide)]
    decide
  · exact ⟨89*121189, by norm_num⟩

private theorem modulator11_example_obstruction23 : Modulator23Obstruction ((23*122427120455641+1)/24) := by
  left
  intro d hd
  have hh : (23*122427120455641+1)/24 = 2^4*7332874402291 := by norm_num
  rw [hh] at hd
  obtain ⟨e, f, he, hf, rfl⟩ := exists_dvd_and_dvd_of_dvd_mul hd
  obtain ⟨i, hi, rfl⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp he
  have he' : SquareResidue23 ((2^i : ℕ) : ZMod 23) := by
    rw [Nat.cast_pow, Nat.cast_ofNat]
    let z : ZMod 11 := i
    have hzi : z.val = i := by
      dsimp [z]
      rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
    exact ⟨z, by rw [hzi]⟩
  have hf' : SquareResidue23 (f : ZMod 23) := by
    rcases prime_7332874402291.eq_one_or_self_of_dvd f hf with rfl | rfl
    · exact ⟨0, by decide⟩
    · refine ⟨7, ?_⟩
      calc
        ((7332874402291 : ℕ) : ZMod 23) = ((13 : ℕ) : ZMod 23) :=
          (ZMod.natCast_eq_natCast_iff _ _ _).mpr (by norm_num [Nat.ModEq])
        _ = _ := by decide
  rw [Nat.cast_mul]
  exact square23_mul he' hf'

private def modulator11ExampleFactors : List ℕ := [3, 89, 1861, 5591, 121189]

-- Check the largest prime certificate separately to keep the divisor proof shallow.
set_option maxRecDepth 16000 in
private theorem prime_121189 : Nat.Prime 121189 := by norm_num

private theorem modulator11ExampleFactors_prime : ∀ q ∈ modulator11ExampleFactors, Nat.Prime q := by
  intro q hq
  simp only [modulator11ExampleFactors, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · exact prime_121189

private theorem modulator11ExampleFactors_checked :
    (primeSubproducts modulator11ExampleFactors).all (fun x => x%11 != 10) = true := by decide

private theorem modulator11_example_no_single_divisor :
    ¬ ∃ d : ℕ, d ∣ (11*122427120455641+1)/4 ∧ d%11 = 10 := by
  rintro ⟨d, hd, hm⟩
  have hP : modulator11ExampleFactors.prod = (11*122427120455641+1)/4 := by
    norm_num [modulator11ExampleFactors, List.prod_cons]
  have hmem := mem_primeSubproducts_of_dvd_prod modulator11ExampleFactors_prime (hP.symm ▸ hd)
  have hh := List.all_eq_true.mp modulator11ExampleFactors_checked d hmem
  simp [hm] at hh

/-- This prime survives the fixed sieve. Modulator 11 succeeds with two
factors, although its single-divisor test and the full modulator 23 fail. -/
theorem modulator11_separates_from_modulator23 :
    let p : ℕ := 122427120455641
    p.Prime ∧ RemainingAfterMod17And19And23And47 p ∧
      Modulator23Obstruction ((23*p+1)/24) ∧
      (¬ ∃ d : ℕ, d ∣ (11*p+1)/4 ∧ d%11 = 10) ∧
      BaseSignedFactors11 ((11*p+1)/12) ∧ ES p := by
  dsimp only
  have hp := prime_122427120455641
  have hm11 : 12*(112224860417671 : ℕ) = 11*122427120455641+1 := by norm_num
  have hquot : (11*122427120455641+1)/12 = (112224860417671 : ℕ) := by norm_num
  rw [hquot]
  exact ⟨hp, modulator11_example_remaining, modulator11_example_obstruction23,
    modulator11_example_no_single_divisor, modulator11_example_factors,
    ES_of_baseSignedFactors11 hp (by norm_num) hm11 modulator11_example_factors⟩

/-- In these two classes the quotient `v = (p+r)/188` varies with `p`.
The norm divisor and the required alignment hold at the same `r`. -/
theorem mod47_weighted_quadratic {p : ℕ} (hp4 : p % 4 = 1) (hp : 188 < p)
    (h : p % 47 = 20 ∨ p % 47 = 40) :
    ∃ v r : ℕ, 1 < v ∧ 0 < r ∧ r < p ∧ (r = 27 ∨ r = 7) ∧
      p + r = 188 * v ∧ r ∣ p ^ 2 + 4 * 47 * v ^ 2 ∧ 4 * 47 * v ∣ p + r := by
  have hR : ∃ r : ℕ, (r = 27 ∨ r = 7) ∧ 188 ∣ p + r := by
    rcases h with h | h
    · exact ⟨27, Or.inl rfl, (by omega : 188 ∣ p + 27)⟩
    · exact ⟨7, Or.inr rfl, (by omega : 188 ∣ p + 7)⟩
  obtain ⟨r, hr, v, hv⟩ := hR
  have hN : r ∣ 189 := by rcases hr with rfl | rfl <;> decide
  have hshift : r ∣ (p+r)^2 + 4*47*v^2 := by
    rw [hv, show (188*v)^2 + 4*47*v^2 = (188*v^2)*189 by ring]
    exact Dvd.dvd.mul_left hN _
  have hdiv : r ∣ p^2 + 4*47*v^2 := Nat.modEq_zero_iff_dvd.mp
    ((quadratic_shift_modEq p r _).symm.trans hshift.modEq_zero_nat)
  exact ⟨v, r, by omega, by omega, by omega, hr, hv, hdiv, by rw [hv]⟩

/-- These 17 disjoint modulo-47 classes are covered on the `1` fibre of
old period `2677114440`. They need not be rigid primes. -/
def mod47CoveredOnOldOne : List ℕ := [5, 11, 15, 19, 20, 22, 23, 30, 31,
  35, 39, 40, 41, 43, 44, 45, 46]

private theorem mod47_oldOne_table : ∀ k : Fin 47,
    (1+52*k.val) % 47 ∈ mod47CoveredOnOldOne → mod47LiftMatches (1+52*k.val) = true := by
  decide

theorem mod47LiftMatches_of_oldOne {p : ℕ} (h : p % 2677114440 = 1)
    (hc : p % 47 ∈ mod47CoveredOnOldOne) : mod47LiftMatches p = true := by
  have h52 : p % 52 = 1 := by rw [← Nat.mod_mod_of_dvd p (by decide : 52 ∣ 2677114440), h]
  let j := p % 2444
  have hj : j < 2444 := Nat.mod_lt _ (by decide)
  have hj52 : j % 52 = 1 := (Nat.mod_mod_of_dvd p (by decide : 52 ∣ 2444)).trans h52
  have hj47 : j % 47 = p % 47 := Nat.mod_mod_of_dvd p (by decide : 47 ∣ 2444)
  let k : Fin 47 := ⟨j/52, by omega⟩
  have hk : 1 + 52*k.val = j := by dsimp [k]; omega
  have hmatch := mod47_oldOne_table k (by rw [hk, hj47]; exact hc)
  rw [hk] at hmatch
  simpa only [mod47LiftMatches, j, Nat.mod_mod] using hmatch

private def lift47OldOne (j : ℕ) : ℕ := 1 + 2677114440 * ((10*(j+46)) % 47)

private theorem lift47OldOne_table : ∀ j : Fin 47, j.val ∈ mod47CoveredOnOldOne →
    (lift47OldOne j.val).Coprime 125824378680 ∧
      lift47OldOne j.val % 2677114440 = 1 ∧ lift47OldOne j.val % 47 = j.val := by
  decide

/-- Each new class contains arbitrarily large primes missed by the old
modular sieve. This is not a claim that they defeat all ED1 or exact-pair tests. -/
theorem arbitrarily_large_old_survivors_covered_by_mod47 {j : ℕ}
    (hj : j ∈ mod47CoveredOnOldOne) (N : ℕ) :
    ∃ p : ℕ, p.Prime ∧ N < p ∧ p % 2677114440 = 1 ∧ p % 47 = j ∧
      RemainingAfterMod17And19And23 p ∧ mod47LiftMatches p = true ∧ ES p := by
  have hj47 : j < 47 := by
    simp only [mod47CoveredOnOldOne, List.mem_cons, List.not_mem_nil, or_false] at hj
    omega
  obtain ⟨hcop, hcM, hc47⟩ := lift47OldOne_table ⟨j, hj47⟩ hj
  have hunit : IsUnit (lift47OldOne j : ZMod 125824378680) :=
    (ZMod.isUnit_iff_coprime _ _).mpr hcop
  obtain ⟨p, hpN, hp, hmod⟩ := Nat.forall_exists_prime_gt_and_eq_mod hunit N
  have hm : p % 125824378680 = lift47OldOne j % 125824378680 :=
    (ZMod.natCast_eq_natCast_iff _ _ _).mp hmod
  have hM : p % 2677114440 = 1 := by
    rw [← Nat.mod_mod_of_dvd p (by decide : 2677114440 ∣ 125824378680), hm,
      Nat.mod_mod_of_dvd _ (by decide : 2677114440 ∣ 125824378680), hcM]
  have h47 : p % 47 = j := by
    rw [← Nat.mod_mod_of_dvd p (by decide : 47 ∣ 125824378680), hm,
      Nat.mod_mod_of_dvd _ (by decide : 47 ∣ 125824378680), hc47]
  have he : mod47LiftMatches p = true := mod47LiftMatches_of_oldOne hM (h47.symm ▸ hj)
  exact ⟨p, hp, hpN, hM, h47, remaining_after_mod23_of_one_mod_full_period hM, he,
    es_of_checked_rule hp (by omega) extra47Rules_checked he⟩

private theorem moving_four_three_no_unweighted {s r x : ℕ}
    (hs0 : 0 < s) (hx0 : 0 < x)
    (hr : 12 + 36 * s + 24 * s ^ 2 < r) (hx : 16 * x + 3 = 3 * s * r) :
    ¬ ∃ e f : ℕ, 0 < e ∧ 0 < f ∧ e.Coprime f ∧ e * f ∣ x ∧ r ∣ e + f := by
  suffices h : ∀ e f : ℕ, 0 < e → e ≤ f → e.Coprime f → e * f ∣ x → r ∣ e + f → False by
    rintro ⟨e, f, he, hf, hc, hd, hs⟩
    rcases le_total e f with hel | hfl
    · exact h e f he hel hc hd hs
    · exact h f e hf hfl hc.symm (by rwa [mul_comm f e]) (by rwa [add_comm f e])
  intro e f he hef hc hd hs
  obtain ⟨k, hk⟩ := hs
  have hf : 0 < f := he.trans_le hef
  have hk0 : 0 < k := Nat.pos_of_ne_zero fun z => by simp [z] at hk; omega
  have hre : r ≤ e+f := by
    rw [hk]
    exact Nat.le_mul_of_pos_right _ hk0
  have hrf : r ≤ 2*f := by omega
  have hefX := Nat.le_of_dvd hx0 hd
  have heS : e < s := by
    apply Nat.lt_of_mul_lt_mul_right (a := r)
    have h1 := Nat.mul_le_mul_left e hre
    have h2 := Nat.mul_le_mul_left e hef
    calc
      e*r ≤ 2*x := by nlinarith only [h1, h2, hefX]
      _ < s*r := by nlinarith only [hx, Nat.zero_le x]
  have hbound : 3 * (k+s*e) < f := by
    have h1 := Nat.mul_lt_mul_of_pos_right (show 12 < r by omega) hk0
    have h2 := Nat.mul_le_mul_left 2 hrf
    have h3 := Nat.mul_le_mul_left s heS.le
    have h4 : 24*s^2 < 2*f := (by omega : 24*s^2 < r).trans_le hrf
    have h5 : r*k ≤ 2*f := by omega
    nlinarith only [h1, h3, h4, h5]
  have hfD : f ∣ x := (Nat.dvd_mul_left f e).trans hd
  have hrel : 16*k*x + 3*k = 3*s*e + 3*s*f := by
    calc
      _ = k*(16*x+3) := by ring
      _ = 3*s*(e+f) := by rw [hx, hk]; ring
      _ = _ := by ring
  have hmod : (3*k) % f = (3*s*e) % f := by
    have hm := congrArg (fun n : ℕ => n % f) hrel
    have hA : (16*k*x) % f = 0 := Nat.mod_eq_zero_of_dvd (Dvd.dvd.mul_left hfD _)
    change (16*k*x+3*k)%f = (3*s*e+3*s*f)%f at hm
    rw [Nat.add_mod (16*k*x), Nat.add_mod (3*s*e), hA] at hm
    simpa only [Nat.mul_mod_left, zero_add, add_zero, Nat.mod_mod] using hm
  rw [Nat.mod_eq_of_lt (by nlinarith only [hbound] : 3*k < f),
    Nat.mod_eq_of_lt (by nlinarith only [hbound] : 3*s*e < f)] at hmod
  have hkE : k = s*e := Nat.eq_of_mul_eq_mul_left (by decide : 0 < 3) (by simpa only [mul_assoc] using hmod)
  have hpos : 1 ≤ r*s := Nat.mul_pos (by omega) hs0
  have hfe : f = (r*s-1)*e := by
    have h : (r*s-1)*e + e = (r*s)*e := by
      calc
        _ = (r*s-1+1)*e := by ring
        _ = _ := by rw [Nat.sub_add_cancel hpos]
    rw [hkE, ← Nat.mul_assoc, ← h] at hk
    omega
  have he1 : e = 1 := Nat.dvd_one.mp (hc.dvd_of_dvd_mul_left
    (show e ∣ f*1 by rw [mul_one, hfe]; exact Nat.dvd_mul_left _ _))
  rw [he1, mul_one] at hfe
  obtain ⟨n, hn⟩ := hfD
  have hrse : r*s = f+1 := by omega
  have hn' : 16*x = (16*n)*f := by rw [hn]; ring
  have hz : (16*n)*f = 3*f := by nlinarith only [hx, hn', hrse, show r*s = s*r by ring]
  have hf' : 16*n = 3 := Nat.eq_of_mul_eq_mul_right hf hz
  omega

private theorem moving_four_three_no_ed1 {p s t r x : ℕ} (hp : p.Prime)
    (hs0 : 0 < s) (hx0 : 0 < x)
    (hr : 12 + 36 * s + 24 * s ^ 2 < r) (hx : 16 * x + 3 = 3 * s * r)
    (ht : t * r = 4 * p + 3) : ¬ ∃ d : ℕ, d ∣ p * x ∧ r ∣ d + 1 := by
  rintro ⟨d, hd, hsum⟩
  obtain ⟨c, e, hcp, hex, hce⟩ := exists_dvd_and_dvd_of_dvd_mul hd
  have he0 : 0 < e := by
    by_contra hn
    have he : e = 0 := Nat.eq_zero_of_not_pos hn
    exact hx0.ne' (zero_dvd_iff.mp (he ▸ hex))
  rcases hp.eq_one_or_self_of_dvd c hcp with h | h
  · rw [h, one_mul] at hce
    exact moving_four_three_no_unweighted hs0 hx0 hr hx ⟨1, e, by decide, he0,
      Nat.coprime_one_left e, by simpa using hex, by simpa [← hce, add_comm] using hsum⟩
  · rw [h] at hce
    obtain ⟨l, hl⟩ := hsum
    have hrel : (t*e)*r + 4 = (4*l)*r + 3*e := by
      have h1 : (t*e)*r = 4*(p*e)+3*e := by
        calc
          _ = (t*r)*e := by ring
          _ = _ := by rw [ht]; ring
      rw [hce] at hl
      nlinarith only [h1, congrArg (4 * ·) hl]
    have hrem : (3*e) % r = 4 := by
      have hm := congrArg (fun n : ℕ => n % r) hrel.symm
      change ((4*l)*r+3*e)%r = ((t*e)*r+4)%r at hm
      rw [Nat.add_mod, Nat.add_mod ((t*e)*r)] at hm
      simpa only [Nat.mul_mod_left, zero_add, Nat.mod_mod, Nat.mod_eq_of_lt (show 4 < r by omega)] using hm
    let k := 3*e/r
    have hk : 3*e = k*r+4 := by
      have hh := Nat.mod_add_div (3*e) r
      rw [hrem, Nat.mul_comm r (3*e/r), Nat.add_comm] at hh
      exact hh.symm
    have hk0 : 0 < k := by
      by_contra hn
      have he : k = 0 := Nat.eq_zero_of_not_pos hn
      simp only [he, zero_mul, zero_add] at hk
      omega
    have hE : (9*s)*e = 16*k*x+3*(k+4*s) := by
      calc
        _ = (3*s)*(3*e) := by ring
        _ = k*(3*s*r)+12*s := by rw [hk]; ring
        _ = _ := by rw [← hx]; ring
    have hed : e ∣ 3*(k+4*s) :=
      (Nat.dvd_add_iff_right (Dvd.dvd.mul_left hex _)).mpr
        (hE ▸ Nat.dvd_mul_left e (9*s))
    have hle := Nat.mul_le_mul_left 3 (Nat.le_of_dvd (by positivity : 0 < 3*(k+4*s)) hed)
    have hbig : 9*(k+4*s) < k*r := by
      have h1 := Nat.mul_lt_mul_of_pos_left (show 9+36*s < r by omega) hk0
      have h2 := Nat.mul_le_mul_left (36*s) (show 1 ≤ k by omega)
      nlinarith only [h1, h2]
    omega

set_option maxRecDepth 10000 in
private theorem moving_four_three_from_base {B s b A : ℕ} (hB : 0 < B) (h4B : 4 ∣ B)
    (hs : 3 < s) (hb4 : b % 4 = 1) (hcop : b.Coprime B)
    (hb : s*b+1 = (16*(3*s-4))*A) (N : ℕ) :
    ∃ p a r : ℕ, p.Prime ∧ N < p ∧ p ≡ b [MOD B] ∧ N < a ∧ N < r ∧
      r < p ∧ r % 4 = 3 ∧ 48*a = p+r ∧ (3*s-4)*r = 4*p+3 ∧
      s*r = 64*a+1 ∧ r ∣ p^2+36*a ∧ 4*a*3 ∣ p+r ∧
      (¬ ∃ e f : ℕ, 0 < e ∧ 0 < f ∧ e.Coprime f ∧ e*f ∣ 12*a ∧ r ∣ e+f) ∧
      (¬ ∃ d : ℕ, d ∣ p*(12*a) ∧ r ∣ d+1) := by
  let t := 3*s-4
  let L := B*(16*t)
  let T := max (64*N+1) (12+36*s+24*s^2)
  have hs0 : 0 < s := by omega
  have ht0 : 4 < t := by dsimp [t]; omega
  have hsT : t+4 = 3*s := by dsimp [t]; omega
  change s*b+1 = (16*t)*A at hb
  have hbD : b.Coprime (16*t) := by
    apply Nat.coprime_of_dvd
    intro q hq hqb hqD
    have hqS : q ∣ s*b := hqb.mul_left s
    have he : q ∣ s*b+1 := by rw [hb]; exact hqD.mul_right _
    exact hq.not_dvd_one ((Nat.dvd_add_iff_right hqS).mpr he)
  letI : NeZero L := ⟨(show 0 < L by dsimp [L]; positivity).ne'⟩
  have hunit : IsUnit (b : ZMod L) := (ZMod.isUnit_iff_coprime _ _).mpr (hcop.mul_right hbD)
  obtain ⟨p, hP, hp, hpb⟩ := Nat.forall_exists_prime_gt_and_eq_mod hunit (max (max N 3) (t*T))
  have hpN : N < p := (le_max_left N 3).trans_lt ((le_max_left _ _).trans_lt hP)
  have hp3 : 3 < p := (le_max_right N 3).trans_lt ((le_max_left _ _).trans_lt hP)
  have hPT : t*T < p := (le_max_right _ _).trans_lt hP
  have hm := (ZMod.natCast_eq_natCast_iff p b L).mp hpb
  have hpm : p ≡ b [MOD B] := hm.of_dvd (Nat.dvd_mul_right B (16*t))
  have h4p : p % 4 = 1 := (show p % 4 = b % 4 from hpm.of_dvd h4B).trans hb4
  have hD : 16*t ∣ s*p+1 :=
    (((hm.of_dvd (Nat.dvd_mul_left (16*t) B)).mul_left s).add_right 1).dvd_iff
      (dvd_refl (16*t)) |>.mpr ⟨A, hb⟩
  obtain ⟨a, ha⟩ := hD
  have hpAt : (48*a)*t = (p*t)+(4*p+3) := by
    have h1 := congrArg (3 * ·) ha
    have h2 := congrArg (p * ·) hsT
    nlinarith only [h1, h2]
  have hpa : p < 48*a := Nat.lt_of_mul_lt_mul_right (a := t) (by omega)
  let r := 48*a-p
  have hR : 48*a = p+r := by dsimp [r]; omega
  have htr : t*r = 4*p+3 := by
    rw [hR, Nat.add_mul] at hpAt
    nlinarith only [hpAt]
  have hrp : r < p := by
    by_contra hn
    have h1 := Nat.mul_le_mul (show 5 ≤ t by omega) (Nat.le_of_not_gt hn)
    omega
  have hrT : T < r := by
    by_contra hn
    have h1 := Nat.mul_le_mul_left t (Nat.le_of_not_gt hn)
    omega
  have hrN64 : 64*N+1 < r := lt_of_le_of_lt (le_max_left _ _) hrT
  have hrN : N < r := (show N ≤ 64*N+1 by clear * - N; omega).trans_lt hrN64
  have hr4 : r % 4 = 3 := by omega
  have hrs : s*r = 64*a+1 := by
    apply Nat.eq_of_mul_eq_mul_right (show 0 < t by omega)
    calc
      (s*r)*t = s*(4*p+3) := by rw [← htr]; ring
      _ = 4*(s*p)+3*s := by ring
      _ = 4*(s*p)+(t+4) := by rw [hsT]
      _ = 4*(s*p+1)+t := by ring
      _ = (64*a+1)*t := by rw [ha]; ring
  have hrle : r ≤ s*r := by
    simpa using Nat.mul_le_mul_right r (show 1 ≤ s from hs0)
  have haN : N < a := by clear * - hrN64 hrle hrs; omega
  have hx : 16*(12*a)+3 = 3*s*r := by
    have h := congrArg (3 * ·) hrs
    nlinarith only [h]
  have hx0 : 0 < 12*a := by omega
  have hr0 : 12+36*s+24*s^2 < r := lt_of_le_of_lt (le_max_right _ _) hrT
  have hshift : r ∣ (p+r)^2+36*a := by
    rw [← hR, show (48*a)^2+36*a = (36*a)*(64*a+1) by ring, ← hrs]
    exact (Nat.dvd_mul_left r s).mul_left _
  have hnorm : r ∣ p^2+36*a := Nat.modEq_zero_iff_dvd.mp
    (((Nat.mod_modEq p r).symm.trans (by
      simpa only [Nat.add_mod_right] using (Nat.mod_modEq (p+r) r))).pow 2 |>.add_right (36*a) |>.trans hshift.modEq_zero_nat)
  exact ⟨p, a, r, hp, hpN, hpm, haN, hrN, hrp, hr4, hR, htr, hrs, hnorm,
    ⟨4, by rw [← hR]; ring⟩, moving_four_three_no_unweighted hs0 hx0 hr0 hx,
    moving_four_three_no_ed1 hp hs0 hx0 hr0 hx htr⟩

set_option maxRecDepth 10000 in
/-- For an arbitrary prescribed period, the modulator moves beyond that
period and the coefficient and short offset are unbounded. The local
exclusions are at this offset only. -/
theorem arbitrarily_large_moving_four_three {M : ℕ} (hM : 0 < M) (h4M : 4 ∣ M)
    (N : ℕ) :
    ∃ p a r : ℕ, p.Prime ∧ N < p ∧ p ≡ 1 [MOD M] ∧ N < a ∧ N < r ∧
      r < p ∧ r % 4 = 3 ∧ 48*a = p+r ∧ (96*M-7)*r = 4*p+3 ∧
      (32*M-1)*r = 64*a+1 ∧ r ∣ p^2+36*a ∧ 4*a*3 ∣ p+r ∧
      (¬ ∃ e f : ℕ, 0 < e ∧ 0 < f ∧ e.Coprime f ∧ e*f ∣ 12*a ∧ r ∣ e+f) ∧
      (¬ ∃ d : ℕ, d ∣ p*(12*a) ∧ r ∣ d+1) := by
  let s := 32*M-1
  let t := 96*M-7
  let b := 1+M*(768*M-80)
  -- A reduced CRT class with b = 1 (mod M) and 16t | sb+1.
  have hb : s*b+1 = (16*t)*(M*(16*M-1)) := by
    dsimp only [s, t, b]
    zify [show 1 ≤ 32*M by omega, show 7 ≤ 96*M by omega,
      show 80 ≤ 768*M by omega, show 1 ≤ 16*M by omega]
    ring
  have hbM : b.Coprime M := by
    apply Nat.coprime_of_dvd
    intro q hq hqb hqM
    have hm : q ∣ M*(768*M-80) := hqM.mul_right _
    exact hq.not_dvd_one ((Nat.dvd_add_iff_left hm).mpr hqb)
  have htb : 3*s-4 = t := by dsimp [s,t]; omega
  have hb4 : b % 4 = 1 := by
    have hMd := h4M.mul_right (768*M-80)
    have hz := Nat.mod_eq_zero_of_dvd hMd
    dsimp only [b]; omega
  obtain ⟨p, a, r, hp, hpN, hpb, haN, hrN, hrp, hr4, hR, htr, hrs, hnorm, hdiv, hu, he⟩ :=
    moving_four_three_from_base hM h4M (show 3 < s by dsimp [s]; omega) hb4 hbM
      (show s*b+1 = (16*(3*s-4))*(M*(16*M-1)) by rwa [htb]) N
  have hpb1 : b ≡ 1 [MOD M] := by
    have hd : M ∣ M*(768*M-80) := Nat.dvd_mul_right _ _
    simpa only [b, add_zero] using hd.modEq_zero_nat.add_left 1
  exact ⟨p, a, r, hp, hpN, hpb.trans hpb1, haN, hrN, hrp, hr4, hR,
    (by change t*r = 4*p+3; simpa only [htb] using htr), hrs, hnorm, hdiv, hu, he⟩

/-- The raw weighted `(4,3)` data transfer to ED2 when the first
congruence forces the dual divisor to be `-1 mod 48`. -/
theorem ED2Witness_of_four_three_aligned {p r : ℕ}
    (h : r ∣ 4*p+3) (hr : 48 ∣ r+1) : ED2Witness p := by
  obtain ⟨a, ha⟩ := hr
  have ha0 : 0 < a := Nat.pos_of_ne_zero (fun e => by rw [e, mul_zero] at ha; omega)
  have he : 4*a*3*4 = r+1 := by rw [ha]; ring
  have hD : 4*a*3*4-1 = r := by omega
  have hc : r.Coprime 4 := (Nat.coprime_add_self_right.mpr (Nat.coprime_one_right r)).of_dvd_right
    ⟨12*a, by rw [add_comm, ← he]; ring⟩
  refine ⟨a, 3, 4, ha0, by decide, by decide, ?_⟩
  rw [hD]
  apply hc.dvd_of_dvd_mul_left
  have hE : 4*(p+4*a*3^2) = (4*p+3)+3*r := by
    have hh := congrArg (3 * ·) he
    nlinarith only [hh]
  rw [hE]
  exact h.add (Nat.dvd_mul_left r 3)

/-- The earlier full-period progression is already in ED2, even though
its weighted offset has no local unweighted pair. -/
theorem ED2Witness_of_moving_four_three_on_48 {p a r : ℕ} (hp : p % 48 = 1)
    (hx : 48*a = p+r) (h : r ∣ 4*p+3) : ED2Witness p := by
  exact ED2Witness_of_four_three_aligned h (by omega)

/-- At a fixed divisor of `4p+3`, changing the pair of positive dual
factors cannot evade the `-1 mod 48` requirement. -/
theorem four_three_dual_at_offset_iff {p r : ℕ} (hr : r % 4 = 3) (hr3 : 3 < r)
    (h : r ∣ 4*p+3) :
    (∃ u t : ℕ, 0 < u ∧ 0 < t ∧ 4*u*t ∣ r+1 ∧ r ∣ p*t+u) ↔ 48 ∣ r+1 := by
  refine ⟨?_, fun h48 => ⟨3, 4, by decide, by decide, h48, by simpa only [mul_comm p 4] using h⟩⟩
  rintro ⟨u, t, hu, ht, huv, hd⟩
  have hr0 : 0 < r := by omega
  have hbd := Nat.le_of_dvd (show 0 < r+1 by omega) huv
  have hu4 : 4*u ≤ r+1 := (Nat.le_mul_of_pos_right _ ht).trans hbd
  have ht4 : 4*t ≤ r+1 := by
    have he := Nat.le_mul_of_pos_right (4*t) hu
    rw [show 4*t*u = 4*u*t by ring] at he
    exact he.trans hbd
  have hm : (4*u)%r = (3*t)%r := by
    have hE : 4*(p*t+u)+3*t = (4*p+3)*t+4*u := by ring
    have hzA := Nat.mod_eq_zero_of_dvd (hd.mul_left 4)
    have hzB := Nat.mod_eq_zero_of_dvd (h.mul_right t)
    have he := congrArg (fun n : ℕ => n%r) hE
    change (4*(p*t+u)+3*t)%r = ((4*p+3)*t+4*u)%r at he
    rw [Nat.add_mod (4*(p*t+u)), Nat.add_mod ((4*p+3)*t), hzA, hzB,
      zero_add, zero_add, Nat.mod_mod, Nat.mod_mod] at he
    exact he.symm
  have ht3 : 3*t < r := by omega
  rw [Nat.mod_eq_of_lt ht3] at hm
  have hult : 4*u < r := by
    by_contra hn
    have he : 4*u = r+1 := by omega
    rw [he, Nat.add_mod, Nat.mod_self, zero_add, Nat.mod_mod,
      Nat.mod_eq_of_lt (show 1 < r by omega)] at hm
    omega
  rw [Nat.mod_eq_of_lt hult] at hm
  let k := t/4
  have htK : t = 4*k := by dsimp [k]; omega
  have huK : u = 3*k := by rw [htK] at hm; omega
  have h48 : 48 ∣ 4*u*t := ⟨k*k, by rw [htK, huK]; ring⟩
  exact h48.trans huv

/-- The moving construction also passes the complete current modular
sieve, and its quadratic perturbation has a squarefree representative.
Passing that sieve does not assert `RigidPrime`. -/
theorem arbitrarily_large_moving_four_three_through47 (N : ℕ) :
    ∃ p a r b v : ℕ, p.Prime ∧ N < p ∧ RemainingAfterMod17And19And23And47 p ∧
      N < a ∧ N < r ∧ r < p ∧ 0 < b ∧ Squarefree b ∧ 1 < v ∧ b*v^2 = 9*a ∧
      r ∣ p^2+4*b*v^2 ∧ 4*b*v ∣ p+r ∧
      (¬ ∃ e f : ℕ, 0 < e ∧ 0 < f ∧ e.Coprime f ∧ e*f ∣ 12*a ∧ r ∣ e+f) ∧
      (¬ ∃ d : ℕ, d ∣ p*(12*a) ∧ r ∣ d+1) ∧ ES p := by
  obtain ⟨p, a, r, hp, hpN, hM, haN, hrN, hrp, hr4, hR, htr, _, hnorm, hdiv, hu, he⟩ :=
    arbitrarily_large_moving_four_three (M := 125824378680) (by norm_num)
      ⟨31456094670, by rfl⟩ N
  have hold : p % 2677114440 = 1 :=
    hM.of_dvd (show 2677114440 ∣ 125824378680 from ⟨47, by rfl⟩)
  have h47 : p % 47 = 1 :=
    hM.of_dvd (show 47 ∣ 125824378680 from ⟨2677114440, by rfl⟩)
  have h2444 : p % 2444 = 1 :=
    hM.of_dvd (show 2444 ∣ 125824378680 from ⟨51482970, by rfl⟩)
  have hmf : mod47LiftMatches p = false := by
    unfold mod47LiftMatches
    rw [h2444]
    decide
  have hNorm' : r ∣ p^2+4*a*3^2 := by rw [show 4*a*3^2 = 36*a by ring]; exact hnorm
  obtain ⟨b, v, hb, hbSq, hv, hvE, hNormB, hMB⟩ := weighted_quadratic_squarefree_normalization
    (Nat.zero_lt_of_lt haN) (show 1 < (3 : ℕ) by decide) hNorm' hdiv
  have hsum : r ∣ p*4+3 := ⟨96*125824378680-7, by rw [mul_comm r, htr]; ring⟩
  have hes := es_divisor_pair p r (12*a) (p*4) 3 hp.pos (Nat.zero_lt_of_lt hrN) (by
    calc
      4*(12*a) = 48*a := by ring
      _ = p+r := hR) (Nat.mul_pos hp.pos (by decide)) (by decide)
    (show p*4 ∣ p*(12*a) from ⟨3*a, by ring⟩)
    (show (3 : ℕ) ∣ p*(12*a) from ⟨4*p*a, by ring⟩) hsum
  exact ⟨p, a, r, b, v, hp, hpN,
    ⟨remaining_after_mod23_of_one_mod_full_period hold, by rw [h47]; decide, hmf⟩,
    haN, hrN, hrp, hb, hbSq, hv, by rw [hvE]; ring, hNormB, hMB, hu, he, hes⟩

/-- The odd lift of the full sieve period keeps the weighted construction
but rules out all dual factor pairs at each of its two displayed divisors.
This does not assert failure of ED2 at other divisors. -/
theorem arbitrarily_large_moving_four_three_odd_lift (N : ℕ) :
    ∃ p a r b v : ℕ, p.Prime ∧ N < p ∧ RemainingAfterMod17And19And23And47 p ∧
      p % 48 = 25 ∧ N < a ∧ N < r ∧ r < p ∧ r % 48 = 23 ∧
      0 < b ∧ Squarefree b ∧ 1 < v ∧ b*v^2 = 9*a ∧
      r ∣ p^2+4*b*v^2 ∧ 4*b*v ∣ p+r ∧
      (¬ ∃ e f : ℕ, 0 < e ∧ 0 < f ∧ e.Coprime f ∧ e*f ∣ 12*a ∧ r ∣ e+f) ∧
      (¬ ∃ d : ℕ, d ∣ p*(12*a) ∧ r ∣ d+1) ∧
      113*r = 4*p+3 ∧
      (∀ d : ℕ, (d = r ∨ d = 113) →
        ¬ ∃ u t : ℕ, 0 < u ∧ 0 < t ∧ 4*u*t ∣ d+1 ∧ d ∣ p*t+u) ∧ ES p := by
  -- The base is the lift 1 + M (mod 2M) with the extra denominator conditions.
  obtain ⟨p, a, r, hp, hpN, hM, haN, hrN, hrp, hr4, hR, htr, _, hnorm, hdiv, hu, he⟩ :=
    moving_four_three_from_base (B := 251648757360) (s := 39)
      (b := 22522563783721) (A := 485829639140)
      (by norm_num) ⟨62912189340, by rfl⟩ (by norm_num) (by norm_num)
      (by norm_num [Nat.coprime_iff_gcd_eq_one]) (by norm_num) (max N 3)
  have hold : p % 2677114440 = 1 := (show p % 2677114440 =
    22522563783721 % 2677114440 from hM.of_dvd ⟨94, by rfl⟩).trans (by rfl)
  have h47 : p % 47 = 1 := (show p % 47 = 22522563783721 % 47 from
    hM.of_dvd ⟨5354228880, by rfl⟩).trans (by rfl)
  have h2444 : p % 2444 = 1 := (show p % 2444 = 22522563783721 % 2444 from
    hM.of_dvd ⟨102965940, by rfl⟩).trans (by rfl)
  have h48 : p % 48 = 25 := (show p % 48 = 22522563783721 % 48 from
    hM.of_dvd ⟨5242682445, by rfl⟩).trans (by rfl)
  have hr48 : r % 48 = 23 := by clear * - h48 hR; omega
  have hmf : mod47LiftMatches p = false := by unfold mod47LiftMatches; rw [h2444]; decide
  have ht : 113*r = 4*p+3 := htr
  have hsum : r ∣ p*4+3 := ⟨113, by rw [mul_comm r, ht]; ring⟩
  have hdual : ∀ d : ℕ, (d = r ∨ d = 113) →
      ¬ ∃ u t : ℕ, 0 < u ∧ 0 < t ∧ 4*u*t ∣ d+1 ∧ d ∣ p*t+u := by
    rintro d (rfl | rfl)
    · intro hd
      have hz := (four_three_dual_at_offset_iff hr4 ((le_max_right _ _).trans_lt hrN)
        (by simpa only [mul_comm p 4] using hsum)).mp hd
      have hh := Nat.mod_eq_zero_of_dvd hz
      clear * - hh hr48
      omega
    · rintro ⟨u, t, _, _, hdt, _⟩
      have h4 : 4 ∣ 4*u*t := ⟨u*t, by ring⟩
      exact (by decide : ¬ (4 : ℕ) ∣ 113+1) (h4.trans hdt)
  have hNorm' : r ∣ p^2+4*a*3^2 := by rw [show 4*a*3^2 = 36*a by ring]; exact hnorm
  have ha0 := Nat.zero_lt_of_lt haN
  obtain ⟨b, v, hb, hbSq, hv, hvE, hNormB, hMB⟩ := weighted_quadratic_squarefree_normalization
    ha0 (show 1 < (3 : ℕ) by decide) hNorm' hdiv
  have hes := es_divisor_pair p r (12*a) (p*4) 3 hp.pos (Nat.zero_lt_of_lt hrN) (by
    calc
      4*(12*a) = 48*a := by ring
      _ = p+r := hR) (Nat.mul_pos hp.pos (by decide)) (by decide)
    (show p*4 ∣ p*(12*a) from ⟨3*a, by ring⟩)
    (show (3 : ℕ) ∣ p*(12*a) from ⟨4*p*a, by ring⟩) hsum
  exact ⟨p, a, r, b, v, hp, (le_max_left _ _).trans_lt hpN,
    ⟨remaining_after_mod23_of_one_mod_full_period hold, by rw [h47]; decide, hmf⟩,
    h48, (le_max_left _ _).trans_lt haN, (le_max_left _ _).trans_lt hrN, hrp, hr48,
    hb, hbSq, hv, by rw [hvE]; ring, hNormB, hMB, hu, he, ht, hdual, hes⟩

private theorem prime_77809931 : Nat.Prime 77809931 := by
  apply lucas_primality _ (2 : ZMod 77809931)
  · reduce_mod_char
  · intro q hq hd
    change q ∣ ([2, 5, 11, 337, 2099] : List ℕ).prod at hd
    obtain ⟨a, ha, hqa⟩ := ((Nat.prime_iff.mp hq).dvd_prod_iff).mp hd
    have haP : a.Prime := by
      simp at ha
      rcases ha with rfl | rfl | rfl | rfl | rfl <;> norm_num
    have he : q = a := (haP.eq_one_or_self_of_dvd q hqa).resolve_left hq.ne_one
    subst q
    simp at ha
    rcases ha with rfl | rfl | rfl | rfl | rfl <;> reduce_mod_char <;> decide

private theorem prime_466859587 : Nat.Prime 466859587 := by
  apply lucas_primality _ (3 : ZMod 466859587)
  · reduce_mod_char
  · intro q hq hd
    change q ∣ ([2, 3, 77809931] : List ℕ).prod at hd
    obtain ⟨a, ha, hqa⟩ := ((Nat.prime_iff.mp hq).dvd_prod_iff).mp hd
    have haP : a.Prime := by
      simp at ha
      rcases ha with rfl | rfl | rfl
      · decide
      · decide
      · exact prime_77809931
    have he : q = a := (haP.eq_one_or_self_of_dvd q hqa).resolve_left hq.ne_one
    subst q
    simp at ha
    rcases ha with rfl | rfl | rfl <;> reduce_mod_char <;> decide

private theorem prime_545291997617 : Nat.Prime 545291997617 := by
  apply lucas_primality _ (3 : ZMod 545291997617)
  · reduce_mod_char
  · intro q hq hd
    change q ∣ ([2, 2, 2, 2, 73, 466859587] : List ℕ).prod at hd
    obtain ⟨a, ha, hqa⟩ := ((Nat.prime_iff.mp hq).dvd_prod_iff).mp hd
    have haP : a.Prime := by
      simp at ha
      rcases ha with rfl | rfl | rfl
      · decide
      · decide
      · exact prime_466859587
    have he : q = a := (haP.eq_one_or_self_of_dvd q hqa).resolve_left hq.ne_one
    subst q
    simp at ha
    rcases ha with rfl | rfl | rfl <;> reduce_mod_char <;> decide

private theorem prime_107831492528761 : Nat.Prime 107831492528761 := by
  apply lucas_primality _ (59 : ZMod 107831492528761)
  · reduce_mod_char
  · intro q hq hd
    change q ∣ ([2, 2, 2, 3, 3, 5, 7, 11, 13, 17, 19, 23, 47, 857] : List ℕ).prod at hd
    obtain ⟨a, ha, hqa⟩ := ((Nat.prime_iff.mp hq).dvd_prod_iff).mp hd
    have haP : a.Prime := by
      simp at ha
      rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
    have he : q = a := (haP.eq_one_or_self_of_dvd q hqa).resolve_left hq.ne_one
    subst q
    simp at ha
    rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      reduce_mod_char <;> decide

set_option maxRecDepth 12000 in
/-- The prime sample is missed by the complete dual search restricted to
all divisors of `4*p+3`, not just by the two displayed divisors. -/
theorem four_three_all_dual_divisors_miss_example :
    let p : ℕ := 107831492528761
    p.Prime ∧ WeightedQuadraticWitness p ∧
      ¬ ∃ d u t : ℕ, d ∣ 4*p+3 ∧ 0 < u ∧ 0 < t ∧ 4*u*t ∣ d+1 ∧ d ∣ p*t+u := by
  dsimp only
  refine ⟨prime_107831492528761, ⟨2326011177335, 3, 3817043983319, by decide,
    by decide, by decide, by decide, ?_, ?_⟩, ?_⟩
  · exact ⟨(107831492528761^2+4*2326011177335*3^2)/3817043983319, by rfl⟩
  · exact ⟨4, by rfl⟩
  rintro ⟨d, u, t, hd, hu, ht, hA, hB⟩
  have hres : d % 48 = 1 ∨ d % 48 = 7 ∨ d % 48 = 17 ∨ d % 48 = 23 := by
    have hn : 4*107831492528761+3 = 7*(113*545291997617) := by norm_num
    rw [hn] at hd
    obtain ⟨a, b, ha, hb, rfl⟩ := exists_dvd_and_dvd_of_dvd_mul hd
    obtain ⟨c, e, hc, he, rfl⟩ := exists_dvd_and_dvd_of_dvd_mul hb
    rcases (show Nat.Prime 7 by decide).eq_one_or_self_of_dvd a ha with rfl | rfl <;>
      rcases (show Nat.Prime 113 by norm_num).eq_one_or_self_of_dvd c hc with rfl | rfl <;>
      rcases prime_545291997617.eq_one_or_self_of_dvd e he with rfl | rfl <;> decide
  have h4 : 4 ∣ d+1 := (show 4 ∣ 4*u*t from ⟨u*t, by ring⟩).trans hA
  have hmod := Nat.mod_eq_zero_of_dvd h4
  have hd4 : d%4 = 3 := by omega
  have hd3 : 3 < d := by omega
  have h48 := (four_three_dual_at_offset_iff hd4 hd3 hd).mp ⟨u, t, hu, ht, hA, hB⟩
  have hh := Nat.mod_eq_zero_of_dvd h48
  clear * - hh hres
  omega

theorem ES_of_smallRSide {p r : ℕ} (hp : p.Prime) (hp4 : p % 4 = 1)
    (h : SmallRSide p r) : ES p :=
  ES_of_weightedUOne hp hp4 (weightedUOne_of_smallRSide h)

theorem ES_of_smallVSide {p r v : ℕ} (hp : p.Prime) (hp4 : p % 4 = 1)
    (h : SmallVSide p r v) : ES p :=
  ES_of_weightedUOne hp hp4 (weightedUOne_of_smallVSide hp hp4 h)

/-- Conditional split-route composition toward the original `erdos_242`
statement. The hypothesis is the unproved coverage of the remaining rigid
primes; this is **not** an unconditional proof. -/
theorem erdos_242_of_small_side_cover
    (h : ∀ p : ℕ, RigidPrime p → p % 120120 ∈ remaining120120 → 120120 ≤ p →
      (∃ r : ℕ, SmallRSide p r ∧ (3 * r - 1) ^ 2 ≤ 3 * p + 1) ∨
        (∃ r v : ℕ, SmallVSide p r v ∧ (3 * v - 1) ^ 2 ≤ 3 * p + 1)) :
    (∀ n : ℕ, 2 < n → ∃ x y z : ℕ, 1 ≤ x ∧ x < y ∧ y < z ∧
      (4 / n : ℚ) = 1 / x + 1 / y + 1 / z) := by
  rw [erdos_242_iff_rigid_remaining_after_block]
  intro p hp hpmod hge
  have hp4 : p % 4 = 1 := by
    rcases hp.2.2.1 with h1 | h1 | h1 | h1 | h1 | h1 <;> omega
  rcases h p hp hpmod hge with ⟨r, hr, _⟩ | ⟨r, v, hv, _⟩
  · exact ES_of_smallRSide hp.1 hp4 hr
  · exact ES_of_smallVSide hp.1 hp4 hv

#print axioms ES_all_iff_rigid
#print axioms ES_ordered
#print axioms erdos_242_of_rigid
#print axioms erdos_242_iff_rigid
#print axioms erdos_242_iff_rigid_boundedFactors
#print axioms ES_iff_singleFactor
#print axioms ES_factor_residue_one_progression
#print axioms not_ED1_20161_offset11
#print axioms rigidPrime_iff_bounded
#print axioms ed1_split_iff
#print axioms rigidPrime_not_ed1_split
#print axioms exact_pair_iff_factorized
#print axioms ES_iff_primitive_pair
#print axioms erdos_242_iff_rigidDivisorExistence
#print axioms ES_iff_primitive_pair_on_x
#print axioms no_ED1_2521
#print axioms offset7_square_test_iff_ED1
#print axioms ES_offset11_of_nine_and_nonresidue
#print axioms ES_offset11_progression
#print axioms not_ED1_316681_offset11
#print axioms first_denominator_lt_half_prime
#print axioms ES_iff_short_factor
#print axioms erdos_242_iff_rigid_short_factor
#print axioms ES_iff_factor_template
#print axioms weighted_template_prime_dvd
#print axioms hard_primes_evade_bounded_templates
#print axioms erdos_242_iff_rigid_template
#print axioms jacobi_cofactor_transport
#print axioms exists_small_prime_nonresidue
#print axioms three_adaptive_nonresidue_coefficients
#print axioms exists_dyadic_nonresidue_offset
#print axioms dyadic_nonresidue_weighted_iff
#print axioms rigidPrime_no_dyadic_nonresidue_weighted
#print axioms odd_square_no_primitive_pair
#print axioms odd_square_coprime_offset_obstruction
#print axioms square_obstructions_in_one_mod
#print axioms ES_iff_dual_divisor
#print axioms modulator_two_needed_for_409
#print axioms erdos_242_iff_rigid_dual_divisor
#print axioms offset_branches_iff_square_divisors
#print axioms offset_branches_iff_x_divisors
#print axioms offset55_only_unweighted_2521
#print axioms offset87_only_weighted_2521
#print axioms erdos_242_iff_rigid_short_offset_branches
#print axioms checked_residue_counts
#print axioms erdos_242_iff_rigid_remaining120120
#print axioms arbitrarily_large_primes_with_both_branches
#print axioms arbitrarily_large_primes_with_moving_weighted_only
#print axioms arbitrarily_large_primes_with_moving_weighted_no_local_ED1
#print axioms moving_weighted_parameters_not_rigid
#print axioms remaining120120_has_arbitrarily_large_solutions
#print axioms simultaneous_offset_iff
#print axioms no_simultaneous_witness_5569
#print axioms prime_power_offset_product_iff
#print axioms ES_of_short_prime_power_product
#print axioms product_false_positive_5569_offset55
#print axioms erdos_242_lt_120120
#print axioms erdos_242_iff_rigid_remaining_after_block
#print axioms erdos_242_iff_rigid_remaining_after_block_divisors
#print axioms remaining120120Refined_count
#print axioms es_or_remaining120120Refined
#print axioms erdos_242_iff_rigid_remaining_refined_after_block
#print axioms remaining120120Offset_count
#print axioms es_or_remaining120120Offset
#print axioms erdos_242_iff_rigid_remaining_offset_after_block
#print axioms ES_of_offset11_power_pair
#print axioms remaining360360_count
#print axioms erdos_242_iff_rigid_remaining360360_after_block
#print axioms remaining360360Refined_count
#print axioms erdos_242_iff_rigid_remaining360360_refined_after_block
#print axioms es_of_merged_lift_classes
#print axioms remaining360360Merged_count
#print axioms square_divisor_orbit_iff
#print axioms mersenne_offset_branches_iff
#print axioms ES_of_mersenne_offset
#print axioms ES_5174401_via_mersenne_offset
#print axioms mersenne_offset31_misses_131041
#print axioms card_bound_of_disjoint_odd_translate
#print axioms not_disjoint_translate_of_half_and_odd_gap
#print axioms ES_of_half_divisor_count_of_odd_gap
#print axioms ES_146161_via_half_and_odd_gap
#print axioms ES_of_odd_order_divisor_count
#print axioms ES_429241_via_odd_order
#print axioms erdos_242_iff_rigid_remaining360360_merged_after_block
#print axioms ED2Witness_of_unweighted_square
#print axioms ED2Witness_of_shift24
#print axioms ed2_failure_restricts_four_shifts
#print axioms ED2Witness_of_weighted_unit_cofactor_two
#print axioms ed2_failure_restricts_p2_divisors
#print axioms shift24_restrictions_compatible
#print axioms ED2Witness_short_moduli
#print axioms ed2_iff_small_side
#print axioms ED2Witness_of_dual_factors
#print axioms dual_on_linear_slice_iff
#print axioms weighted_line_factorial_escape
#print axioms erdos_242_iff_rigid_remaining_through47_shortSide
#print axioms ES_of_baseSignedFactors11
#print axioms modulator11_no_pair_iff_obstruction
#print axioms erdos_242_iff_rigid_remaining_through47_modulators11_23
#print axioms modulator11_separates_from_modulator23
#print axioms ES_iff_weighted_short_offset_of_not_ED2
#print axioms rigid_weighted_composite_odd_part
#print axioms erdos_242_iff_rigid_remaining_weighted_composite
#print axioms rigid_weighted_short_iff_quadratic
#print axioms least_nonresidue_coefficient_counterexample
#print axioms weighted_quadratic_complement
#print axioms weighted_quadratic_nonresidue_bound
#print axioms residual_one_mod_840_nearby_prime_character
#print axioms residual_one_mod_840_weighted_coefficient_escapes
#print axioms hard_primes_force_large_weighted_quadratic_coefficient_prime
#print axioms erdos_242_iff_rigid_remaining_weighted_quadratic
#print axioms rigid_weighted_short_iff_perturbation
#print axioms erdos_242_iff_rigid_remaining_weighted_perturbation
#print axioms both_offset_branches_of_majority
#print axioms offset7_both_branches_5569
#print axioms nearby_divisor_constraints_of_no_ES
#print axioms nearby_tests_and_small_offsets_miss_131041
#print axioms weighted_u_one_iff_proper_divisor
#print axioms ES_of_third_modulator_divisor
#print axioms weighted_u_one_sample_check
#print axioms smallR_bound
#print axioms smallV_bound
#print axioms v_lt_p
#print axioms r_lt_p
#print axioms smallRSide_iff_weighted
#print axioms smallVSide_iff_weighted
#print axioms weightedUOne_of_smallRSide
#print axioms weightedUOne_of_smallVSide
#print axioms weightedUOne_small_side_split
#print axioms weightedUOne_iff_exists_smallRSide
#print axioms weightedUOne_iff_exists_smallVSide
#print axioms ES_of_weightedUOne
#print axioms weightedUOne_of_small_modulator
#print axioms properWeightedModulator_of_rigid_ES
#print axioms erdos_242_iff_rigid_remaining_proper_weighted_modulator
#print axioms erdos_242_iff_rigid_remaining_mod17_lift
#print axioms erdos_242_iff_rigid_remaining_mod17_proper_weighted_modulator
#print axioms erdos_242_iff_rigid_remaining_mod17_and19
#print axioms erdos_242_iff_rigid_remaining_mod17_and19_proper_weighted_modulator
#print axioms weighted_short_side
#print axioms weighted_short_coefficient_prime
#print axioms weighted_upper_offset_gap
#print axioms weighted_upper_offset_quadratic_gap
#print axioms hard_primes_exclude_weighted_upper_offsets
#print axioms weighted_coefficient_prime_of_predecessor_modulator
#print axioms weighted_short_no_square_predecessor
#print axioms weighted_modulator_no_predecessor_square_product
#print axioms adaptivePellWitness_iff_gcdCandidate_off_predecessor_square
#print axioms shortSideWeightedModulator_of_rigid_ES
#print axioms erdos_242_iff_rigid_remaining_mod17_and19_short_side
#print axioms erdos_242_iff_rigid_remaining_mod17_and19_two_short_sides
#print axioms erdos_242_iff_rigid_remaining_mod17_and19_and23
#print axioms erdos_242_iff_rigid_remaining_mod17_and19_and23_two_short_sides
#print axioms weightedUOne_cofactor_excluded
#print axioms weightedUOne_iff_restricted_of_not_ED2
#print axioms erdos_242_iff_rigid_remaining_restricted_unit_side
#print axioms squarefree_coefficient_pair_unique
#print axioms weighted_quadratic_squarefree_normalization
#print axioms weighted_quadratic_iff_canonical
#print axioms erdos_242_iff_rigid_remaining_canonical_quadratic
#print axioms weighted_quadratic_strip_factor
#print axioms primeFactors_length_lt_totient_of_no_unit_factor
#print axioms erdos_242_iff_rigid_remaining_irredundant_quadratic
#print axioms ES_of_shiftedSquareWitness
#print axioms short_weighted_of_23_divisor
#print axioms ES_of_23_divisor
#print axioms ES_of_signedFactors23
#print axioms signedExponentSums_eq_univ
#print axioms ES_of_signedFactorModulatorWitness
#print axioms signedFactorModulator_on_23_pell_miss
#print axioms erdos_242_iff_rigid_remaining_after_signed_factor_modulator
#print axioms signedFactorModulatorWitness_iff_weighted_pair
#print axioms ES_iff_ED2_or_signedFactorModulatorWitness
#print axioms erdos_242_iff_rigid_remaining_ed2_or_signed
#print axioms erdos_242_iff_rigid_remaining_through47
#print axioms mod47_weighted_quadratic
#print axioms arbitrarily_large_old_survivors_covered_by_mod47
#print axioms arbitrarily_large_moving_four_three
#print axioms arbitrarily_large_moving_four_three_through47
#print axioms ED2Witness_of_moving_four_three_on_48
#print axioms four_three_dual_at_offset_iff
#print axioms arbitrarily_large_moving_four_three_odd_lift
#print axioms four_three_all_dual_divisors_miss_example
#print axioms erdos_242_composite_lt_block_square
#print axioms exceptional_integer_hard840
#print axioms exceptional_integer_count_bound_840
#print axioms exceptional_integer_density_zero
#print axioms rigidPrimeAbelWeight_eventually_lt
#print axioms rigidPrimeTruncatedLogWeight_eventually_lt
#print axioms allPrimeAbelWeight_tendsto_one
#print axioms rigidPrimeAbelRelative_eventually_lt
#print axioms rigidPrimeReciprocalWeight_eventually_lt
#print axioms log_log_le_two_allPrimeReciprocalWeight
#print axioms rigidPrimeHarmonicRelative_eventually_lt
#print axioms ES_of_baseSignedFactors23
#print axioms modulator23_obstruction_of_no_base
#print axioms modulator23_no_pair_iff_obstruction
#print axioms baseSignedFactors23_of_square_root_nonresidue
#print axioms modulator23_square_no_pair_iff
#print axioms pell_modulator23_factorization
#print axioms pell_modulator_factorization
#print axioms weighted_modulator_multiplier_bound
#print axioms weighted_modulator_coordinates_and_cap
#print axioms rigid_weighted_modulator_cap
#print axioms rigid_adaptivePellWitness_iff_tight_modulator_window
#print axioms weightedPellModulator23Witness_iff_bounded
#print axioms direct_pell_modulator23_search_bound
#print axioms weightedPellModulator23Witness_iff_squarefree_coefficient
#print axioms weightedPellModulator23_misses_176401
#print axioms exists_modulator_seed_eight_square
#print axioms adaptive_modulator_seed_iff
#print axioms adaptive_modulator_seed_roots
#print axioms adaptivePellWitness_iff_bounded
#print axioms adaptivePellWitness_iff_gcdCandidate
#print axioms adaptivePellGcdCandidate_small_seed_of_squarefree
#print axioms adaptivePell_on_two_pell_misses
#print axioms erdos_242_iff_rigid_remaining_after_variable_coefficient_pell
#print axioms ES_of_adaptivePellEightWitness
#print axioms adaptivePellEight_on_23_pell_miss
#print axioms erdos_242_iff_rigid_remaining_after_adaptive_pell
#print axioms arbitrarily_large_factorable_pell_modulators23
#print axioms pell_whole_blocks_miss_above
#print axioms pell_prime_blocks_no_pair_above
#print axioms pell_lift_same_residue
#print axioms pell_lift_preserves_internal_factors
#print axioms pell_blocks_with_many_large_prime_factors
#print axioms prime_pell_modulators23_with_many_large_prime_factors
#print axioms ES_of_pellModulator23Witness
#print axioms ES_of_weightedPellModulator23Witness
#print axioms pellModulator23_on_modular_survivor
#print axioms weightedPellModulator23_on_nonsquare_survivor
#print axioms erdos_242_iff_rigid_remaining_after_pell_transfer
#print axioms erdos_242_iff_rigid_remaining_after_weighted_pell_transfer
#print axioms modulator23_reused_pair_forces_modulator
#print axioms modulator23_obstruction_blocks_reused_pairs
#print axioms finite_modulator_evasion_of_primeOneLinearForms
#print axioms erdos_242_iff_rigid_remaining_modulator23_obstruction
#print axioms baseSignedFactors23_without_unit_at_23
#print axioms signedFactors23_without_23_divisor
#print axioms erdos_242_iff_rigid_remaining_after_23_factors
#print axioms no_23_unweighted_at_offset
#print axioms no_23_ED1_at_offset
#print axioms arbitrarily_large_primes_with_23_weighted_only
#print axioms arbitrarily_large_primes_with_23_divisor_above
#print axioms remaining_after_mod23_of_one_mod_full_period
#print axioms rigidPrime_excludes_small_shifted_squares
#print axioms erdos_242_iff_rigid_remaining_shifted_square
#print axioms ResidueRule.weighted_inverse_valid
#print axioms ResidueRule.unweighted_inverse_valid
#print axioms ResidueRule.character_of_matches
#print axioms ResidueRule.misses_odd_square
#print axioms hard_primes_evade_finite_residue_rules
#print axioms ES_of_smallRSide
#print axioms ES_of_smallVSide
#print axioms erdos_242_of_small_side_cover
#print axioms ErdosStraus_conjecture
#print axioms ErdosStraus_conjecture'

#print axioms ed1_iff_short_offset
#print axioms exact_pair_iff_bounded
#print axioms rigidPrime_iff_bounded_short

end ErdosStraus
