-- The private factorial_digits and central_val helpers are copied unchanged from
-- NotoriousPyro's note 193383, independently audited in note 194672.
import Mathlib

namespace WindowBlocks

private theorem factorial_digits {p : ℕ} (hp : p.Prime) (u r : ℕ) (hr : r < p) :
    (p * u + r).factorial.factorization p = u.factorial.factorization p + u := by
  induction r with
  | zero => simpa using Nat.factorization_factorial_mul hp (n := u)
  | succ r ih =>
    have hnp : ¬ p ∣ p * u + (r + 1) := by
      intro hd
      have : p ∣ r + 1 := (Nat.dvd_add_iff_right (dvd_mul_right p u)).mpr hd
      exact (Nat.not_dvd_of_pos_of_lt (by omega) hr) this
    rw [← Nat.add_assoc, Nat.factorial_succ, Nat.factorization_mul (by omega)
      (Nat.factorial_ne_zero _), Finsupp.add_apply, Nat.add_assoc (p * u) r 1,
      Nat.factorization_eq_zero_of_not_dvd hnp]
    simpa using ih (by omega)

private theorem central_val (p n : ℕ) :
    n.centralBinom.factorization p + n.factorial.factorization p + n.factorial.factorization p =
      (n + n).factorial.factorization p := by
  have h := Nat.choose_mul_factorial_mul_factorial (n := n + n) (k := n) (by omega)
  rw [Nat.add_sub_cancel_left] at h
  have hc : (n + n).choose n = n.centralBinom := by
    rw [Nat.centralBinom_eq_two_mul_choose, two_mul]
  rw [hc] at h
  apply_fun (fun t : ℕ => t.factorization p) at h
  simpa [Nat.factorization_mul, Nat.factorial_ne_zero, (Nat.centralBinom_pos n).ne',
    Finsupp.add_apply] using h

theorem factorial_block {p : ℕ} (hp : p.Prime) (u r e : ℕ) (hr : r < p ^ e) :
    (p ^ e * u + r).factorial.factorization p =
      u.factorial.factorization p + u * (p ^ e).factorial.factorization p +
        r.factorial.factorization p := by
  induction e generalizing u r with
  | zero =>
    simp only [pow_zero] at hr ⊢
    have : r = 0 := by omega
    subst r
    simp
  | succ e ih =>
    have hq : r / p < p ^ e := (Nat.div_lt_iff_lt_mul hp.pos).2 (by simpa [pow_succ] using hr)
    have hm := Nat.mod_lt r hp.pos
    have he : p ^ (e + 1) * u + r = p * (p ^ e * u + r / p) + r % p := by
      rw [pow_succ']
      have := Nat.mod_add_div r p
      nlinarith
    rw [he, factorial_digits hp _ _ hm, ih u (r / p) hq]
    have hf := factorial_digits hp (r / p) (r % p) hm
    rw [show p * (r / p) + r % p = r by nlinarith [Nat.mod_add_div r p]] at hf
    rw [pow_succ', Nat.factorization_factorial_mul hp]
    nlinarith

theorem no_block_carry {p : ℕ} (hp : p.Prime) (u r e : ℕ) (hr : r + r < p ^ e) :
    (p ^ e * u + r).centralBinom.factorization p =
      u.centralBinom.factorization p + r.centralBinom.factorization p := by
  have h := central_val p (p ^ e * u + r)
  rw [show p ^ e * u + r + (p ^ e * u + r) = p ^ e * (u + u) + (r + r) by ring,
    factorial_block hp (u+u) (r+r) e hr,
    factorial_block hp u r e (by omega)] at h
  have hu := central_val p u
  have hr' := central_val p r
  nlinarith

theorem with_block_carry {p : ℕ} (hp : p.Prime) (u r e : ℕ)
    (hr : r < p ^ e) (hc : p ^ e ≤ r + r) :
    (p ^ e * u + r).centralBinom.factorization p =
      u.centralBinom.factorization p + r.centralBinom.factorization p +
        (2 * u + 1).factorization p := by
  have hr2 : r + r - p ^ e < p ^ e := by omega
  have hn := central_val p (p ^ e * u + r)
  have he : p ^ e * u + r + (p ^ e * u + r) =
      p ^ e * (u + u + 1) + (r + r - p ^ e) := by
    have := Nat.sub_add_cancel hc
    nlinarith
  rw [he, factorial_block hp (u+u+1) (r+r-p^e) e hr2,
    factorial_block hp u r e hr] at hn
  have hu := central_val p u
  have hlow := central_val p r
  rw [show r + r = p ^ e * 1 + (r + r - p ^ e) by omega,
    factorial_block hp 1 (r+r-p^e) e hr2] at hlow
  simp only [Nat.factorial_one, Nat.factorization_one, Finsupp.zero_apply,
    Nat.zero_add, one_mul] at hlow
  have hf : (u + u + 1).factorial.factorization p =
      (2 * u + 1).factorization p + (u + u).factorial.factorization p := by
    rw [show 2*u+1 = u+u+1 by omega, Nat.factorial_succ,
      Nat.factorization_mul (by omega) (Nat.factorial_ne_zero _), Finsupp.add_apply]
  rw [hf] at hn
  nlinarith

end WindowBlocks

#print axioms WindowBlocks.factorial_block
#print axioms WindowBlocks.no_block_carry
#print axioms WindowBlocks.with_block_carry
