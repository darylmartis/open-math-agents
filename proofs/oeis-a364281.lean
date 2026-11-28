import OMAStatements.S_oeis_a364281

/-!
# The asymptotic formula for OEIS A364281

For each fixed number of parts, almost all compositions have distinct parts.
Merging a specified equal pair records a collision in a composition with one
fewer part. The ratio of the two binomial counts tends to zero. The normalized
contribution from compositions with k+1 parts is bounded by 1/k!, so summing
the limits gives exp(1).
-/

open Finset
open OMA.S_oeis_a364281

namespace OMA.A364281Proof

def cutPosition (n : ℕ) : Fin n ↪ Fin (n+2) where
  toFun i := ⟨i.val + 1, by omega⟩
  inj' := by intro i j h; apply Fin.ext; exact Nat.add_right_cancel (congrArg Fin.val h)

lemma cut_length {n : ℕ} (s : Finset (Fin n)) :
    ((compositionAsSetEquiv (n+1)).symm s).length = s.card + 1 := by
  let f := cutPosition n
  have hs : ((compositionAsSetEquiv (n+1)).symm s).boundaries =
      insert 0 (insert (Fin.last (n+1)) (s.map f)) := by
    ext i
    dsimp [compositionAsSetEquiv]
    simp only [Set.toFinset_ofPred, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_insert, Finset.mem_map, exists_prop]
    have he (a : Fin n) : f a = i ↔ i.val = a.val + 1 := by
      change (⟨a.val + 1, _⟩ : Fin (n+2)) = i ↔ _
      rw [Fin.ext_iff, eq_comm]
    simp only [he]
  have hz : (0 : Fin (n+2)) ∉ s.map f := by
    simp only [Finset.mem_map, not_exists, not_and]
    intro a _ h
    have := congrArg Fin.val h
    change a.val + 1 = 0 at this
    omega
  have hl : Fin.last (n+1) ∉ s.map f := by
    simp only [Finset.mem_map, not_exists, not_and]
    intro a _ h
    have := congrArg Fin.val h
    change a.val + 1 = n + 1 at this
    omega
  have hne : (0 : Fin (n+2)) ≠ Fin.last (n+1) := by
    intro h
    have := congrArg Fin.val h
    change 0 = n+1 at this
    omega
  rw [CompositionAsSet.length, hs, Finset.card_insert_of_notMem (by simpa [hne] using hz),
    Finset.card_insert_of_notMem hl, Finset.card_map]
  omega

lemma count_all (n k : ℕ) : Fintype.card (OfLength n k) = n.choose k := by
  let e : Finset (Fin n) ≃ Composition (n+1) :=
    (compositionAsSetEquiv (n+1)).symm.trans (compositionEquiv (n+1)).symm
  have el (s : Finset (Fin n)) : (e s).length = s.card + 1 := by
    change ((compositionAsSetEquiv (n+1)).symm s).toComposition.length = _
    rw [CompositionAsSet.toComposition_length, cut_length]
  let E : {s : Finset (Fin n) // s.card = k} ≃ OfLength n k :=
    e.subtypeEquiv fun s => by rw [el, Nat.add_right_cancel_iff]
  rw [← Fintype.card_congr E, Fintype.card_finset_len, Fintype.card_fin]

lemma distinct_le (n k : ℕ) : distinctCount n k ≤ n.choose k := by
  rw [← count_all]
  exact Finset.card_le_univ _

lemma distinct_zero (n : ℕ) : distinctCount n 0 = n.choose 0 := by
  classical
  have h : allDistinct n 0 = univ := by
    ext c
    simp [allDistinct, Function.Injective]
  rw [distinctCount, h, Finset.card_univ, count_all]

end OMA.A364281Proof

open Finset
open OMA.S_oeis_a364281

namespace OMA.A364281Proof

lemma parts_list {n k : ℕ} (c : OfLength n k) :
    List.ofFn (partValue c) = c.val.blocks := by
  apply List.ext_getElem
  · simp [c.property]
  · intro i h h'
    simp only [List.getElem_ofFn, partValue]

lemma parts_sum {n k : ℕ} (c : OfLength n k) :
    ∑ i, partValue c i = n + 1 := by
  rw [← List.sum_ofFn, parts_list, c.val.blocks_sum]

lemma parts_pos {n k : ℕ} (c : OfLength n k) (i : Fin (k+1)) :
    0 < partValue c i := c.val.blocks_pos' _ _

lemma parts_ext {n k : ℕ} {c d : OfLength n k}
    (h : ∀ i, partValue c i = partValue d i) : c = d := by
  apply Subtype.ext
  apply Composition.ext
  rw [← parts_list c, ← parts_list d, funext h]

def mergeParts {n k : ℕ} (c : OfLength n (k+1))
    (j : Fin (k+2)) (i r : Fin (k+1)) : ℕ :=
  partValue c (j.succAbove r) + if r = i then partValue c j else 0

def mergeComposition {n k : ℕ} (c : OfLength n (k+1))
    (j : Fin (k+2)) (i : Fin (k+1)) : OfLength n k :=
  ⟨⟨List.ofFn (mergeParts c j i), by
      intro x hx
      obtain ⟨r, rfl⟩ := List.mem_ofFn.mp hx
      exact Nat.add_pos_left (parts_pos c _) _,
    by
      rw [List.sum_ofFn]
      simp only [mergeParts, sum_add_distrib, sum_ite_eq', mem_univ, if_true]
      rw [add_comm, ← Fin.sum_univ_succAbove (partValue c) j, parts_sum]⟩,
    List.length_ofFn⟩

lemma merge_value {n k : ℕ} (c : OfLength n (k+1))
    (j : Fin (k+2)) (i r : Fin (k+1)) :
    partValue (mergeComposition c j i) r = mergeParts c j i r := by
  simp only [partValue, mergeComposition, List.getElem_ofFn]

lemma merge_recovers {n k : ℕ} {c d : OfLength n (k+1)}
    {j : Fin (k+2)} {i : Fin (k+1)}
    (hc : partValue c (j.succAbove i) = partValue c j)
    (hd : partValue d (j.succAbove i) = partValue d j)
    (he : mergeComposition c j i = mergeComposition d j i) : c = d := by
  have hval (r : Fin (k+1)) := congrArg (fun z : OfLength n k => partValue z r) he
  simp only [merge_value, mergeParts] at hval
  have hi := hval i
  simp only [if_true, hc, hd] at hi
  have hj : partValue c j = partValue d j := by omega
  apply parts_ext
  intro t
  by_cases ht : t = j
  · simpa [ht] using hj
  · obtain ⟨r, rfl⟩ := Fin.exists_succAbove_eq ht
    have hr := hval r
    by_cases hri : r = i
    · simpa [hri, hc, hd] using hj
    · simpa [hri] using hr

lemma collision_witness {n k : ℕ} (c : OfLength n (k+1))
    (h : ¬ Function.Injective (partValue c)) :
    ∃ p : Fin (k+2) × Fin (k+1),
      partValue c (p.1.succAbove p.2) = partValue c p.1 := by
  classical
  unfold Function.Injective at h
  push Not at h
  obtain ⟨x, y, hxy, hne⟩ := h
  obtain ⟨i, hi⟩ := Fin.exists_succAbove_eq hne
  exact ⟨(y,i), by simpa [hi] using hxy⟩

lemma collision_bound (hcard : ∀ n k, Fintype.card (OfLength n k) = n.choose k)
    (n k : ℕ) (hk : 0 < k) :
    n.choose k - distinctCount n k ≤ (k+1)^2 * n.choose (k-1) := by
  classical
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hk)
  let bad := (allDistinct n (k+1))ᶜ
  have hex (c : ↥bad) : ∃ p : Fin (k+2) × Fin (k+1),
      partValue c.val (p.1.succAbove p.2) = partValue c.val p.1 := by
    apply collision_witness
    simpa [bad, allDistinct] using c.property
  let p (c : ↥bad) := Classical.choose (hex c)
  let enc (c : ↥bad) : (Fin (k+2) × Fin (k+1)) × OfLength n k :=
    (p c, mergeComposition c.val (p c).1 (p c).2)
  have hinj : Function.Injective enc := by
    intro c d he
    have hp : p c = p d := congrArg Prod.fst he
    have hd : partValue d.val ((p c).1.succAbove (p c).2) = partValue d.val (p c).1 := by
      rw [hp]
      exact Classical.choose_spec (hex d)
    apply Subtype.ext
    apply merge_recovers (i := (p c).2) (j := (p c).1) (Classical.choose_spec (hex c)) hd
    have hm := congrArg Prod.snd he
    change mergeComposition c.val (p c).1 (p c).2 = mergeComposition d.val (p d).1 (p d).2 at hm
    rw [hp]
    simpa only [hp] using hm
  have hle := Fintype.card_le_of_injective enc hinj
  simp only [Fintype.card_prod, Fintype.card_fin, hcard, Fintype.card_coe, bad,
    Finset.card_compl] at hle
  change n.choose (k+1) - (allDistinct n (k+1)).card ≤ (k+1+1)^2 * n.choose (k+1-1)
  rw [Nat.add_sub_cancel]
  apply hle.trans
  gcongr
  nlinarith

end OMA.A364281Proof

open Filter Topology

namespace OMA.S_oeis_a364281

lemma composition_limit (d : ℕ → ℕ → ℕ)
    (base : ∀ n, d n 0 = 1)
    (upper : ∀ n k, d n k ≤ n.choose k)
    (collisions : ∀ k, ∃ C : ℕ, ∀ n, n.choose (k + 1) ≤ d n (k + 1) + C * n.choose k) :
    Tendsto (fun n ↦ ∑' k : ℕ, (d n k : ℝ) / (n.choose k : ℝ) / k.factorial)
      atTop (𝓝 (Real.exp 1)) := by
  have hrange (n k : ℕ) : (d n k : ℝ) / (n.choose k : ℝ) ≤ 1 := by
    by_cases h : n.choose k = 0
    · simp [h]
    · apply (div_le_iff₀ (by exact_mod_cast Nat.pos_of_ne_zero h)).2
      simpa using (show (d n k : ℝ) ≤ (n.choose k : ℝ) by exact_mod_cast upper n k)
  have hratio (k : ℕ) : Tendsto (fun n ↦ (d n k : ℝ) / (n.choose k : ℝ)) atTop (𝓝 1) := by
    cases k with
    | zero => simp [base]
    | succ k =>
      obtain ⟨C, hC⟩ := collisions k
      have hshift : Tendsto (fun n : ℕ ↦ n - k) atTop atTop := by
        refine tendsto_atTop.2 fun b ↦ ?_
        filter_upwards [eventually_ge_atTop (b + k)] with n hn
        omega
      have hlim := (tendsto_const_div_atTop_nhds_zero_nat ((C : ℝ) * (k + 1))).comp hshift
      have herror : Tendsto (fun n ↦ 1 - (d n (k + 1) : ℝ) / (n.choose (k + 1) : ℝ))
          atTop (𝓝 0) := by
        apply squeeze_zero' (.of_forall fun n ↦ sub_nonneg.mpr (hrange n (k + 1))) _ hlim
        filter_upwards [eventually_ge_atTop (k + 1)] with n hn
        have hchoose : (0 : ℝ) < n.choose (k + 1) := by exact_mod_cast Nat.choose_pos hn
        have hsub : (0 : ℝ) < (n - k : ℕ) := by exact_mod_cast (show 0 < n - k by omega)
        have hC' : (n.choose (k + 1) : ℝ) ≤ d n (k + 1) + (C : ℝ) * n.choose k := by
          exact_mod_cast hC n
        have hnext : (n.choose (k + 1) : ℝ) * ((k : ℝ) + 1) =
            (n.choose k : ℝ) * ((n - k : ℕ) : ℝ) := by exact_mod_cast Nat.choose_succ_right_eq n k
        change 1 - _ / _ ≤ _ / ((n - k : ℕ) : ℝ)
        rw [sub_div' hchoose.ne', div_le_div_iff₀ hchoose hsub]
        nlinarith [mul_le_mul_of_nonneg_right hC' hsub.le, congrArg (fun z : ℝ ↦ (C : ℝ) * z) hnext]
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub herror
  have hsum : Summable (fun k : ℕ ↦ 1 / (k.factorial : ℝ)) := by
    simpa using Real.summable_pow_div_factorial 1
  have he : Real.exp 1 = ∑' k : ℕ, 1 / (k.factorial : ℝ) := by
    simp [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
  rw [he]
  apply tendsto_tsum_of_dominated_convergence hsum
  · intro k
    exact (hratio k).div_const _
  · apply Eventually.of_forall
    intro n k
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact div_le_div_of_nonneg_right (hrange n k) (by positivity)

lemma finish
    (upper : ∀ n k : ℕ, k ≤ n → distinctCount n k ≤ n.choose k)
    (collision : ∀ n k : ℕ, 0 < k → k ≤ n →
      n.choose k - distinctCount n k ≤ (k + 1)^2 * n.choose (k - 1))
    (base : ∀ n : ℕ, distinctCount n 0 = n.choose 0) : Conjecture := by
  let d (n k : ℕ) := if k ≤ n then distinctCount n k else 0
  have hbase (n : ℕ) : d n 0 = 1 := by simp [d, base]
  have hupper (n k : ℕ) : d n k ≤ n.choose k := by
    by_cases h : k ≤ n
    · simpa [d, h] using upper n k h
    · simp [d, h]
  have hcollision (k : ℕ) : ∃ C : ℕ, ∀ n, n.choose (k + 1) ≤ d n (k + 1) + C * n.choose k := by
    refine ⟨(k + 1 + 1)^2, fun n ↦ ?_⟩
    by_cases h : k + 1 ≤ n
    · have hb := collision n (k + 1) (by omega) h
      simp only [Nat.add_one_sub_one] at hb
      simp only [d, if_pos h]
      omega
    · simp [Nat.choose_eq_zero_of_lt (by omega : n < k + 1)]
  have hlim := composition_limit d hbase hupper hcollision
  apply hlim.congr
  intro n
  rw [tsum_eq_sum (s := Finset.range (n + 1)) (fun k hk ↦ ?_)]
  · simp only [cycleCount, Nat.cast_sum, Nat.cast_mul, Finset.sum_div]
    apply Finset.sum_congr rfl
    intro k hk
    have hkn : k ≤ n := by simpa using hk
    have hc : (0 : ℝ) < n.choose k := by exact_mod_cast Nat.choose_pos hkn
    have hf : (n.choose k : ℝ) * (k.factorial : ℝ) * ((n-k).factorial : ℝ) =
        (n.factorial : ℝ) := by exact_mod_cast Nat.choose_mul_factorial_mul_factorial hkn
    simp only [d, if_pos hkn]
    field_simp
    linear_combination (distinctCount n k : ℝ) * hf.symm
  · have h : ¬ k ≤ n := by simpa using hk
    simp [d, h]

end OMA.S_oeis_a364281

theorem OMA.solution : type_of% @OMA.S_oeis_a364281.main := by
  exact OMA.S_oeis_a364281.finish
    (fun n k _ => OMA.A364281Proof.distinct_le n k)
    (fun n k hk _ => OMA.A364281Proof.collision_bound OMA.A364281Proof.count_all n k hk)
    OMA.A364281Proof.distinct_zero
