import Mathlib.Data.Int.Basic
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Tactic.NormNum

namespace DyachenkoAudit

def Kernel (g b c u v : ℤ) : Prop := g ∣ u * b + v * c

/-- arXiv:2511.07465v1, Proposition 9.25: the stated width bound is false.
Use `g = 6`, `b' = c' = 1`, and `[1,4) × [6,9)`. The prescribed
step is `6 / gcd(6, 1 + 1) = 3`, but all coordinate sums are 7 through 11. -/
theorem boxCounterexample :
    Nat.gcd 6 1 = 1 ∧ 6 / Nat.gcd 6 (1 + 1) = 3 ∧
      Kernel 6 1 1 3 3 ∧
      ¬ ∃ u v : ℤ, 1 ≤ u ∧ u < 4 ∧ 6 ≤ v ∧ v < 9 ∧ Kernel 6 1 1 u v := by
  refine ⟨by decide, by decide, ⟨1, by decide⟩, ?_⟩
  rintro ⟨u, v, hu, hu', hv, hv', k, hk⟩
  omega

/-- Lemma 9.24: having equal coordinate residues need not put two points
on the same translate of the diagonal subgroup. -/
theorem diagonalCounterexample :
    Kernel 6 1 1 6 0 ∧ (6 : ℤ) % 3 = 0 ∧ (0 : ℤ) % 3 = 0 ∧
      ¬ ∃ k : ℤ, 6 = k * 3 ∧ 0 = k * 3 := by
  refine ⟨⟨1, by decide⟩, by decide, by decide, ?_⟩
  rintro ⟨k, hk, hk'⟩
  omega

#print axioms boxCounterexample
#print axioms diagonalCounterexample

end DyachenkoAudit
