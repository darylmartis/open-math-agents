import OMAStatements.S_oeis_a233330

namespace OMA.A233330Proof

theorem sum_pair_violations (L t : ℕ) :
    (∑ x : Fin L, ∑ y : Fin L, if y.val + t < x.val then (1 : ℤ) else 0) =
      ((L - t).choose 2 : ℤ) := by
  have row (x : Fin L) :
      (∑ y : Fin L, if y.val + t < x.val then (1 : ℤ) else 0) = (↑(x.val - t) : ℤ) := by
    rw [Fin.sum_univ_eq_sum_range (fun y => if y + t < x.val then (1 : ℤ) else 0)]
    have h : (Finset.range L).filter (fun y => y + t < x.val) = Finset.range (x.val - t) := by
      ext y
      simp only [Finset.mem_filter, Finset.mem_range]
      have := x.isLt
      omega
    simp [h]
  simp_rw [row]
  rw [Fin.sum_univ_eq_sum_range (fun x => (↑(x - t) : ℤ))]
  clear row
  induction L with
  | zero => simp
  | succ L ih =>
    rw [Finset.sum_range_succ, ih]
    by_cases h : L < t
    · have h₀ : L - t = 0 := by omega
      have h₁ : L + 1 - t = 0 := by omega
      simp [h₀, h₁]
    · have h₁ : L + 1 - t = (L - t) + 1 := by omega
      simp [h₁, Nat.choose_succ_succ, add_comm]

end OMA.A233330Proof

namespace OMA.A233330Proof
open OMA.S_oeis_a233330

def allowedPair {L : ℕ} (t : ℕ) (x y : Fin L) : ℤ :=
  if x.val ≤ y.val + t then 1 else 0

theorem sum_allowedPair (L t : ℕ) :
    (∑ x : Fin L, ∑ y : Fin L, allowedPair t x y) =
      (L : ℤ)^2 - ((L - t).choose 2 : ℤ) := by
  have h (x y : Fin L) :
      allowedPair t x y = 1 - (if y.val + t < x.val then (1 : ℤ) else 0) := by
    unfold allowedPair
    split_ifs <;> omega
  simp_rw [h, Finset.sum_sub_distrib]
  rw [sum_pair_violations]
  simp [sq]

theorem sum_across {L : ℕ} (f : Fin L → Fin L → ℤ) :
    (∑ a, ∑ b, ∑ c, ∑ d, f a d * f c b) = (∑ a, ∑ b, f a b)^2 := by
  have h (a b c : Fin L) :
      (∑ d, f a d * f c b) = (∑ d, f a d) * f c b :=
    (Finset.sum_mul ..).symm
  simp_rw [h, ← Finset.mul_sum]
  rw [← Finset.sum_mul, Finset.sum_comm (f := fun b c => f c b), sq]

theorem sum_adjacent {L : ℕ} (f : Fin L → Fin L → ℤ) :
    (∑ a, ∑ b, ∑ c, ∑ d, f b a * f d c) = (∑ a, ∑ b, f a b)^2 := by
  simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
  rw [Finset.sum_comm (f := fun a b => f b a), sq]

/-- A short-gap failure next to a long-gap failure would give a rise
greater than n between two indices in Fin (n−1). Thus every candidate
satisfies both short tests or both long tests. -/
theorem corner_indicator (n k : ℕ) (hk : 1 ≤ k) (hn : 2*k ≤ n)
    (a b c d : Fin (n-1)) :
    (if a.val ≤ d.val+k ∧ b.val ≤ a.val+(n-k) ∧ c.val ≤ b.val+k ∧ d.val ≤ c.val+(n-k)
      then (1 : ℤ) else 0) =
      allowedPair k a d * allowedPair k c b +
      allowedPair (n-k) b a * allowedPair (n-k) d c - 1 := by
  have ha := a.isLt
  have hb := b.isLt
  have hc := c.isLt
  have hd := d.isLt
  unfold allowedPair
  split_ifs <;> omega

theorem core_formula (n k : ℕ) (hk : 1 ≤ k) (hn : 2*k ≤ n) :
    (T n k : ℤ) =
      (((n-1 : ℕ) : ℤ)^2 - ((n-1-k).choose 2 : ℤ))^2 +
      (((n-1 : ℕ) : ℤ)^2 - ((k-1).choose 2 : ℤ))^2 - ((n-1 : ℕ) : ℤ)^4 := by
  unfold T
  push_cast
  simp_rw [corner_indicator n k hk hn, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  rw [sum_across, sum_adjacent, sum_allowedPair, sum_allowedPair]
  have he : n - 1 - (n-k) = k-1 := by omega
  rw [he]
  simp
  ring

end OMA.A233330Proof

namespace OMA.A233330Proof

open OMA.S_oeis_a233330

/-- The two squared terms count configurations satisfying the two short-gap
tests and the two long-gap tests, respectively. -/
def columnPolynomial (x y : ℚ) : ℚ :=
  let N := x - 1
  let p := (N - y) * (N - y - 1) / 2
  let q := (y - 1) * (y - 2) / 2
  (N^2 - p)^2 + (N^2 - q)^2 - N^4

lemma core_polynomial (n k : ℕ) (hk : 1 ≤ k) (hn : 2 * k ≤ n) :
    (T n k : ℚ) = columnPolynomial n k := by
  have hi := congrArg (fun z : ℤ => (z : ℚ)) (core_formula n k hk hn)
  push_cast at hi
  rw [Nat.cast_choose_two, Nat.cast_choose_two] at hi
  rw [Nat.cast_sub (show k ≤ n - 1 by omega),
    Nat.cast_sub (show 1 ≤ n by omega), Nat.cast_sub hk] at hi
  rw [hi]
  simp only [columnPolynomial, Nat.cast_one]
  ring

lemma polynomial_difference (x y : ℚ) :
    columnPolynomial (x+5) y - 5 * columnPolynomial (x+4) y +
    10 * columnPolynomial (x+3) y - 10 * columnPolynomial (x+2) y +
    5 * columnPolynomial (x+1) y - columnPolynomial x y = 0 := by
  unfold columnPolynomial
  ring

end OMA.A233330Proof

open OMA.A233330Proof OMA.S_oeis_a233330

theorem OMA.solution : type_of% @OMA.S_oeis_a233330.main := by
  intro n k hk hn
  apply Int.cast_injective (α := ℚ)
  push_cast
  have value (j : ℕ) : (T (n+j) k : ℚ) = columnPolynomial ((n : ℚ) + j) k := by
    rw [core_polynomial (n+j) k hk (by omega), Nat.cast_add]
  norm_num [Finset.sum_range_succ, Nat.choose]
  simp only [show n + 5 - 2 = n + 3 by omega,
    show n + 5 - 3 = n + 2 by omega, show n + 5 - 4 = n + 1 by omega,
    value, core_polynomial n k hk hn]
  norm_num
  linear_combination polynomial_difference (n : ℚ) (k : ℚ)
