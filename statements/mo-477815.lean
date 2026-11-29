import Mathlib

/-!
# Positive solutions of a system of quadratic inequalities

Source: https://mathoverflow.net/questions/477815
Credit: @darylmartis

The exponents d and B record the two monomials in each equation. The
allowed degree pairs (1,2), (1,1), and (2,1) give the three forms in the
question. A repeated negative factor contributes twice to the incoming
sum. Reachability along positive entries of B expresses strong connectivity.
-/

namespace OMA.S_mo_477815

def admissible {n : ℕ} (d : Fin n → ℕ) (B : Fin n → Fin n → ℕ) : Prop :=
  (∀ i, B i i = 0 ∧ ((d i = 1 ∧ ((∑ j, B i j) = 1 ∨ (∑ j, B i j) = 2)) ∨
    (d i = 2 ∧ (∑ j, B i j) = 1))) ∧
  ∀ i j, Relation.ReflTransGen (fun k l => 0 < B k l) i j

def feasible {n : ℕ} (d : Fin n → ℕ) (B : Fin n → Fin n → ℕ)
    (s : Fin n → ℝ) : Prop :=
  ∀ i, 0 < s i ∧ (d i : ℝ) * s i < ∑ j, (B j i : ℝ) * s j

noncomputable def slack {n : ℕ} (d : Fin n → ℕ) (B : Fin n → Fin n → ℕ)
    (a x : Fin n → ℝ) (i : Fin n) : ℝ :=
  a i * (x i ^ d i - ∏ j, x j ^ B i j)

theorem main : ∀ (n : ℕ) (d : Fin n → ℕ) (B : Fin n → Fin n → ℕ)
    (a : Fin n → ℝ), admissible d B → (∀ i, 0 < a i) →
    (∃ s, feasible d B s) → ∃ x, (∀ i, 0 < x i) ∧ feasible d B (slack d B a x) := by
  sorry

end OMA.S_mo_477815
