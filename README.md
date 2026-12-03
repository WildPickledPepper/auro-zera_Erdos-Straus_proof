# Erdős–Straus Conjecture: Lean 4 Reductions and Partial Results

**English** · [简体中文](README.zh-CN.md)

This fork formalizes reductions, congruence sieves, and divisor certificates. **It does not prove the full conjecture.**

The conjecture asks whether every integer $n \ge 2$ admits positive integers $x,y,z$ with

$$
\frac{4}{n} = \frac{1}{x} + \frac{1}{y} + \frac{1}{z}.
$$

For example:

$$
\frac{4}{5} = \frac{1}{2} + \frac{1}{4} + \frac{1}{20}.
$$

## What Lean Checks

| Result | Declaration in [`auro-zera-proof.lean`](auro-zera-proof.lean) |
| --- | --- |
| Exact bounded tests for whether a prime escapes the constructions in `RigidPrime` | `rigidPrime_iff_bounded` |
| An equivalence reducing the conjecture to finding an ED2 or signed-factor witness for each prime remaining after the sieve through modulus 47 | `erdos_242_iff_rigid_remaining_through47` |
| A prime for which modulator 11 succeeds via two factors while modulator 23 and the single-divisor test at 11 fail | `modulator11_separates_from_modulator23` |
| Natural density zero for exceptional integers, and vanishing relative Abel and harmonic weights for `RigidPrime` among primes | `exceptional_integer_density_zero`, `rigidPrimeAbelRelative_eventually_lt`, `rigidPrimeHarmonicRelative_eventually_lt` |

These declarations do not depend on the custom axiom `good_divisor_exists`. The file's two full-conjecture theorems, `ErdosStraus_conjecture` and `ErdosStraus_conjecture'`, still depend on it. **The remaining witness-existence step is open**; neither density zero nor a finite search rules out all exceptions.

## Reproduce the Lean Check

With Git and [Elan](https://github.com/leanprover/elan) installed, run the following from a directory where you want the two checkouts. The companion project pins Lean and Mathlib to `v4.19.0`.

```sh
git clone https://github.com/WildPickledPepper/auro-zera_Erdos-Straus_proof.git
git clone https://github.com/whouxe82/es-lean-certification.git
git -C es-lean-certification checkout cfe58b45cf24a121fc5592247188bf5709fc1145
cd es-lean-certification/lean
lake exe cache get
lake env lean ../../auro-zera_Erdos-Straus_proof/auro-zera-proof.lean
```

The file ends with `#print axioms` checks. Look for `ErdosStraus.good_divisor_exists` in the output to see which listed declarations use the remaining assumption.

## Repository Guide

- [`auro-zera-proof.lean`](auro-zera-proof.lean): Main formalization and axiom audits.
- [`DyachenkoAudit.lean`](DyachenkoAudit.lean): Separate Lean audit file.
- [`erdos-straus-hard-prime-coverage-certificate.py`](erdos-straus-hard-prime-coverage-certificate.py): Exploratory congruence-family and coverage-certificate search.
- [`auro_zera_final.pdf`](auro_zera_final.pdf): Original manuscript by Obrian Mc Kenzie (Auro Zera).

This repository builds on the [Auro Zera upstream project](https://github.com/Suro-One/auro-zera_Erdos-Straus_proof). See [LICENSE](LICENSE) for CC0 1.0 terms.
