import OMAStatements.S_oeis_a348840

namespace OMA.S_oeis_a348840

lemma lastOnAxis (h k : ℕ) :
    walks (h + 1) k 0 = walks h k 0 + walks h k 1 := by
  cases k <;> rw [walks]

lemma lastAbove (h k y : ℕ) : walks h (k + 1) (y + 1) =
    walks h k y + walks h k (y + 1) + walks h k (y + 2) := by
  cases h <;> rw [walks]

lemma noPositive (h y : ℕ) : walks (h + 1) 0 (y + 1) = 0 := by
  rw [walks]

lemma diagonals (t : ℕ) :
    walks (t + 1) 0 0 = 1 ∧ walks (t + 1) 1 0 = t + 1 ∧
    2 * walks (t + 1) 2 0 = (t + 1) * (t + 2) + 2 ∧
    6 * walks (t + 1) 3 0 = (t + 1) * (t + 2) * (t + 3) + 12 * (t + 1) + 6 := by
  induction t with
  | zero => norm_num [walks]
  | succ t ih =>
    obtain ⟨h0, h1, h2, h3⟩ := ih
    refine ⟨?_, ?_, ?_, ?_⟩ <;> rw [lastOnAxis] <;>
      simp only [lastAbove, noPositive, h0, h1, Nat.add_zero, Nat.zero_add] <;>
      nlinarith

lemma T_offset (h k : ℕ) : T (h + k + 1) h = walks h k 0 := by
  unfold T
  rw [if_pos (by omega), show h + k + 1 - 1 - h = k by omega]

end OMA.S_oeis_a348840

open OMA.S_oeis_a348840
theorem OMA.solution : type_of% @OMA.S_oeis_a348840.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro n hn
    obtain ⟨t, rfl⟩ : ∃ t : ℕ, n = (t + 1) + 2 := ⟨n - 3, by omega⟩
    rw [Nat.add_sub_cancel, T_offset (t + 1) 1]
    exact (diagonals t).2.1
  · intro n hn
    obtain ⟨t, rfl⟩ : ∃ t : ℕ, n = (t + 1) + 3 := ⟨n - 4, by omega⟩
    have h := (diagonals t).2.2.1
    rw [Nat.add_sub_cancel, T_offset (t + 1) 2]
    have halve (a b : ℕ) (hab : 2 * a = b + 2) : a = b / 2 + 1 := by omega
    exact halve _ _ h
  · intro n hn
    obtain ⟨t, rfl⟩ : ∃ t : ℕ, n = (t + 1) + 4 := ⟨n - 5, by omega⟩
    have h : 6 * (walks (t + 1) 3 0 : ℚ) =
        (t + 1) * (t + 2) * (t + 3) + 12 * (t + 1) + 6 :=
      by exact_mod_cast (diagonals t).2.2.2
    rw [Nat.add_sub_cancel, T_offset (t + 1) 3]
    push_cast
    linarith
