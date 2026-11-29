import OMAStatements.S_oeis_a342645

namespace A342645Proof

open Polynomial

theorem expansion (E L : ℚ[X]) (m k : ℕ) :
    (E * (1 + X * L) ^ k).coeff m =
      ∑ r ∈ Finset.range (m + 1), (k.choose r : ℚ) * (E * (X * L) ^ r).coeff m := by
  calc
    _ = ∑ r ∈ Finset.range (k + 1), (k.choose r : ℚ) * (E * (X * L) ^ r).coeff m := by
      rw [add_comm 1, add_pow, Finset.mul_sum, finsetSum_coeff]
      apply Finset.sum_congr rfl
      intro r _
      rw [one_pow, mul_one, ← mul_assoc, coeff_mul_natCast, mul_comm]
    _ = _ := by
      rcases le_total k m with h | h
      · apply Finset.sum_subset (Finset.range_mono (by omega))
        intro r _ hr
        have hkr : k < r := by simpa using hr
        simp [Nat.choose_eq_zero_of_lt hkr]
      · symm
        apply Finset.sum_subset (Finset.range_mono (by omega))
        intro r _ hr
        have hmr : ¬r ≤ m := by simpa using hr
        have hh : E * (X * L) ^ r = (E * L ^ r) * X ^ r := by rw [mul_pow]; ring
        simp [hh, coeff_mul_X_pow', hmr]

theorem topCoeff (E L : ℚ[X]) (m : ℕ) :
    (E * (X * L) ^ m).coeff m = E.coeff 0 * (L.coeff 0) ^ m := by
  have hh : E * (X * L) ^ m = (E * L ^ m) * X ^ m := by rw [mul_pow]; ring
  simp [hh, coeff_mul_X_pow', coeff_zero_eq_eval_zero]

end A342645Proof

namespace A342645Proof

open Polynomial

noncomputable def binomPoly (m r : ℕ) : ℚ[X] :=
  (descPochhammer ℚ r).comp (X - C (m : ℚ)) * C (r.factorial : ℚ)⁻¹

theorem binomEval (m k r : ℕ) :
    (binomPoly m r).eval (↑(m + k) : ℚ) = (k.choose r : ℚ) := by
  rw [Nat.cast_choose_eq_descPochhammer_div, div_eq_mul_inv]
  simp [binomPoly]

theorem binomDegree (m r : ℕ) : (binomPoly m r).natDegree = r := by
  rw [binomPoly, natDegree_mul_C (by positivity), natDegree_comp,
    natDegree_X_sub_C, descPochhammer_natDegree, mul_one]

theorem binomLC (m r : ℕ) :
    (binomPoly m r).leadingCoeff = (r.factorial : ℚ)⁻¹ := by
  rw [binomPoly, leadingCoeff_mul, leadingCoeff_C,
    leadingCoeff_comp (by rw [natDegree_X_sub_C]; decide),
    (monic_descPochhammer ℚ r).leadingCoeff, leadingCoeff_X_sub_C, one_pow, one_mul, one_mul]

theorem sumDegreeLC (m : ℕ) (a : ℕ → ℚ) (ha : a m ≠ 0) :
    (∑ r ∈ Finset.range (m + 1), binomPoly m r * C (a r)).natDegree = m ∧
    (∑ r ∈ Finset.range (m + 1), binomPoly m r * C (a r)).leadingCoeff =
      (m.factorial : ℚ)⁻¹ * a m := by
  let P := ∑ r ∈ Finset.range (m + 1), binomPoly m r * C (a r)
  have hb (r : ℕ) : (binomPoly m r * C (a r)).natDegree ≤ r :=
    (natDegree_mul_C_le _ _).trans_eq (binomDegree m r)
  have hP : P.natDegree ≤ m := by
    apply natDegree_sum_le_of_forall_le
    intro r hr
    exact (hb r).trans (Nat.le_of_lt_succ (Finset.mem_range.mp hr))
  have hc : P.coeff m = (m.factorial : ℚ)⁻¹ * a m := by
    dsimp only [P]
    rw [finsetSum_coeff, Finset.sum_eq_single m]
    · rw [coeff_mul_C, ← binomLC m m, ← coeff_natDegree, binomDegree]
    · intro r hr hne
      exact coeff_eq_zero_of_natDegree_lt ((hb r).trans_lt (by
        have := Finset.mem_range.mp hr
        omega))
    · simp
  have hd : P.natDegree = m := natDegree_eq_of_le_of_coeff_ne_zero hP (by
    rw [hc]
    exact mul_ne_zero (by positivity) ha)
  exact ⟨hd, (by simpa only [leadingCoeff, hd] using hc : P.leadingCoeff = _)⟩

end A342645Proof

namespace A342645Proof

open Polynomial OMA.S_oeis_a342645

theorem eulerConstant (m : ℕ) : (euler m).coeff 0 = 1 := by
  simp [euler, coeff_zero_eq_eval_zero, eval_prod]

theorem logConstant (m : ℕ) : (logTail m).coeff 0 = (2 : ℚ)⁻¹ := by
  rw [logTail, finsetSum_coeff, Finset.sum_eq_single 0]
  · simp
  · intro r _ hr
    simp [coeff_X_pow, Ne.symm hr]
  · simp

end A342645Proof

open A342645Proof OMA.S_oeis_a342645 Polynomial

theorem OMA.solution : type_of% @OMA.S_oeis_a342645.main := by
  intro m
  let a := fun r : ℕ => (euler m * (X * logTail m) ^ r).coeff m
  let S := ∑ r ∈ Finset.range (m + 1), binomPoly m r * C (a r)
  have ht : a m = ((2 : ℚ)⁻¹) ^ m := by
    simp [a, topCoeff, eulerConstant, logConstant]
  have ha : a m ≠ 0 := ht ▸ (by positivity)
  obtain ⟨hd, hl⟩ := sumDegreeLC m a ha
  change S.natDegree = m at hd
  change S.leadingCoeff = _ at hl
  have hs : S ≠ 0 := by
    intro hz
    rw [hz, leadingCoeff_zero] at hl
    exact (mul_ne_zero (by positivity) ha) hl.symm
  refine ⟨descPochhammer ℚ m * S, ?_, ?_, ?_⟩
  · rw [natDegree_mul (monic_descPochhammer ℚ m).ne_zero hs, descPochhammer_natDegree, hd]
    omega
  · rw [leadingCoeff_mul, (monic_descPochhammer ℚ m).leadingCoeff, one_mul, hl, ht,
      mul_inv_rev, inv_pow]
  · intro n hn
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
    simp only [Nat.add_sub_cancel_left]
    rw [eval_mul, descPochhammer_eval_eq_descFactorial]
    have hk : k ≤ m + k := by omega
    have hmk : m + k - k = m := by omega
    simp only [triangle, if_pos hk, hmk, expansion]
    congr 1
    simp only [S, eval_finsetSum, eval_mul, eval_C, binomEval, a]

