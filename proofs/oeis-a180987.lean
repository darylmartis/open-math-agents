import OMAStatements.S_oeis_a180987

/-!
# The column-height bijection for A180987

Lexicographic order forces each column to be an initial segment of ones.
Subtracting the column index from the strictly increasing heights gives weakly
increasing heights in the smaller rectangle. Complementing its entries gives
the row and column orders of A180986.
-/

namespace OMA.A180987Proof

abbrev BinaryMatrix (n k : ℕ) := Fin n → Fin k → Bool

def LexLE {d : ℕ} (a b : Fin d → Bool) : Prop :=
  ∀ j, a j = true → b j = false → ∃ i < j, a i = false ∧ b i = true

def Shape {n k : ℕ} (s : Bool) (M : BinaryMatrix n k) : Prop :=
  (∀ i i' : Fin n, i < i' → LexLE (M i') (M i)) ∧
  (∀ j j' : Fin k, j < j' → LexLE (fun i => M i j) (fun i => M i j') ∧
    (s = true → (fun i => M i j) ≠ (fun i => M i j')))

theorem noRowInversion {n k : ℕ} {s : Bool} {M : BinaryMatrix n k}
    (h : Shape s M) (i : Fin n) :
    ∀ j l : Fin k, j < l → M i j = true → M i l = false → False := by
  induction i using (wellFounded_lt : WellFounded ((· < ·) : Fin n → Fin n → Prop)).induction with
  | h i ih =>
    intro j l hjl hij hil
    obtain ⟨p, hpi, hpj, hpl⟩ := (h.2 j l hjl).1 i hij hil
    obtain ⟨q, hqj, hiq, hpq⟩ := h.1 p i hpi j hij hpj
    exact ih p hpi q j hqj hpq hpj

theorem noColInversion {n k : ℕ} {s : Bool} {M : BinaryMatrix n k}
    (h : Shape s M) {i p : Fin n} (hip : i < p) (j : Fin k) :
    M p j = true → M i j = false → False := by
  intro hpj hij
  obtain ⟨q, hqj, hpq, hiq⟩ := h.1 i p hip j hpj hij
  exact noRowInversion h i q j hqj hiq hij

def support {n : ℕ} (c : Fin n → Bool) : Finset (Fin n) :=
  Finset.univ.filter (fun i => c i = true)

def height {n : ℕ} (c : Fin n → Bool) : Fin (n + 1) :=
  ⟨(support c).card, by have := Finset.card_le_univ (support c); simp at this; omega⟩

def column {n : ℕ} (h : Fin (n + 1)) (i : Fin n) : Bool :=
  decide (i.val < h.val)

theorem column_height {n : ℕ} (c : Fin n → Bool)
    (hc : ∀ i p : Fin n, i < p → c p = true → c i = false → False) :
    column (height c) = c := by
  funext i
  cases hci : c i with
  | false =>
    have hs : support c ⊆ Finset.Iio i := by
      intro p hp
      have hcpt : c p = true := (Finset.mem_filter.mp hp).2
      rcases lt_trichotomy p i with h | h | h
      · exact Finset.mem_Iio.mpr h
      · subst p; simp_all
      · exact (hc i p h hcpt hci).elim
    have hh := Finset.card_le_card hs
    rw [Fin.card_Iio] at hh
    exact decide_eq_false (Nat.not_lt.mpr hh)
  | true =>
    have hs : Finset.Iic i ⊆ support c := by
      intro p hp
      have hle := Finset.mem_Iic.mp hp
      simp only [support, Finset.mem_filter, Finset.mem_univ, true_and]
      rcases hle.lt_or_eq with h | rfl
      · cases hcp : c p with
        | false => exact (hc p i h hci hcp).elim
        | true => rfl
      · exact hci
    have hh := Finset.card_le_card hs
    rw [Fin.card_Iic] at hh
    exact decide_eq_true (show i.val < (support c).card by omega)

theorem height_column {n : ℕ} (h : Fin (n + 1)) : height (column h) = h := by
  apply Fin.ext
  change (support (column h)).card = h.val
  by_cases hh : h.val < n
  · let p : Fin n := ⟨h.val, hh⟩
    have he : support (column h) = Finset.Iio p := by
      ext i
      simp [support, column, p, Fin.lt_def]
    rw [he, Fin.card_Iio]
  · have hv := h.isLt
    have he : support (column h) = Finset.univ := by
      ext i
      have := i.isLt
      simp [support, column, show i.val < h.val by omega]
    simp [he, show h.val = n by omega]

def heights {n k : ℕ} (M : BinaryMatrix n k) (j : Fin k) : Fin (n + 1) :=
  height (fun i => M i j)

def matrixOfHeights {n k : ℕ} (f : Fin k → Fin (n + 1)) (i : Fin n) (j : Fin k) : Bool :=
  column (f j) i

theorem matrix_heights {n k : ℕ} {s : Bool} {M : BinaryMatrix n k} (h : Shape s M) :
    matrixOfHeights (heights M) = M := by
  funext i j
  exact congrFun (column_height (fun p => M p j) (fun p q hpq => noColInversion h hpq j)) i

theorem heights_matrix {n k : ℕ} (f : Fin k → Fin (n + 1)) :
    heights (matrixOfHeights f) = f := by
  funext j
  exact height_column (f j)

theorem heights_mono {n k : ℕ} {s : Bool} {M : BinaryMatrix n k} (h : Shape s M) :
    Monotone (heights M) := by
  intro j l hjl
  rcases hjl.lt_or_eq with hlt | rfl
  · change (support (fun i => M i j)).card ≤ (support (fun i => M i l)).card
    apply Finset.card_le_card
    intro p hp
    have hcpt : M p j = true := (Finset.mem_filter.mp hp).2
    simp only [support, Finset.mem_filter, Finset.mem_univ, true_and]
    cases hpcl : M p l with
    | false => exact (noRowInversion h p j l hlt hcpt hpcl).elim
    | true => rfl
  · rfl

theorem heights_strict {n k : ℕ} {M : BinaryMatrix n k} (h : Shape true M) :
    StrictMono (heights M) := by
  intro j l hjl
  apply lt_of_le_of_ne (heights_mono h hjl.le)
  intro he
  apply ((h.2 j l hjl).2 rfl)
  funext i
  have hm := matrix_heights h
  calc
    M i j = matrixOfHeights (heights M) i j := (congrFun (congrFun hm i) j).symm
    _ = matrixOfHeights (heights M) i l := congrArg (fun a => column a i) he
    _ = M i l := congrFun (congrFun hm i) l

theorem matrix_shape {n k : ℕ} {s : Bool} (f : Fin k → Fin (n + 1))
    (hm : Monotone f) (hs : s = true → StrictMono f) : Shape s (matrixOfHeights f) := by
  constructor
  · intro i p hip j hpj hij
    simp only [matrixOfHeights, column, decide_eq_true_eq, decide_eq_false_iff_not] at hpj hij
    exact (hij (lt_trans hip hpj)).elim
  · intro j l hjl
    constructor
    · intro i hij hil
      simp only [matrixOfHeights, column, decide_eq_true_eq, decide_eq_false_iff_not] at hij hil
      exact (hil (lt_of_lt_of_le hij (hm hjl.le))).elim
    · intro hb he
      have hp := congrArg height he
      change height (column (f j)) = height (column (f l)) at hp
      rw [height_column, height_column] at hp
      exact (ne_of_lt (hs hb hjl)) hp

def strictHeights (n k : ℕ) :
    {M : BinaryMatrix n k // Shape true M} ≃ {f : Fin k → Fin (n + 1) // StrictMono f} where
  toFun M := ⟨heights M.1, heights_strict M.2⟩
  invFun f := ⟨matrixOfHeights f.1, matrix_shape f.1 f.2.monotone (fun _ => f.2)⟩
  left_inv M := Subtype.ext (matrix_heights M.2)
  right_inv f := Subtype.ext (heights_matrix f.1)

def weakHeights (n k : ℕ) :
    {M : BinaryMatrix n k // Shape false M} ≃ {f : Fin k → Fin (n + 1) // Monotone f} where
  toFun M := ⟨heights M.1, heights_mono M.2⟩
  invFun f := ⟨matrixOfHeights f.1, matrix_shape f.1 f.2 (by simp)⟩
  left_inv M := Subtype.ext (matrix_heights M.2)
  right_inv f := Subtype.ext (heights_matrix f.1)

lemma heightGrowth {n k : ℕ} (f : Fin k → Fin (n+1)) (hf : StrictMono f)
    (i d : ℕ) (hd : i + d < k) :
    (f ⟨i, by omega⟩).val + d ≤ (f ⟨i+d, hd⟩).val := by
  induction d with
  | zero => simp
  | succ d ih =>
    have hd' : i + d < k := by omega
    have step : (f ⟨i+d, hd'⟩).val < (f ⟨i+(d+1), hd⟩).val :=
      hf (show (⟨i+d, hd'⟩ : Fin k) < ⟨i+(d+1), hd⟩ from
        Fin.mk_lt_mk.mpr (by omega))
    have := ih hd'
    omega

lemma heightGap {n k : ℕ} (f : Fin k → Fin (n+1)) (hf : StrictMono f)
    (i j : Fin k) (hij : i ≤ j) :
    (f i).val + (j.val - i.val) ≤ (f j).val := by
  have hle : i.val ≤ j.val := hij
  have heq : i.val + (j.val - i.val) = j.val := by omega
  have hb : i.val + (j.val - i.val) < k := heq.trans_lt j.isLt
  have h := heightGrowth f hf i.val (j.val - i.val) hb
  have hind : (⟨i.val + (j.val - i.val), hb⟩ : Fin k) = j := Fin.ext heq
  rwa [hind] at h

lemma heightFloor {n k : ℕ} (f : Fin k → Fin (n+1)) (hf : StrictMono f)
    (i : Fin k) : i.val ≤ (f i).val := by
  let z : Fin k := ⟨0, Nat.zero_lt_of_lt i.isLt⟩
  have h := heightGap f hf z i (by exact Nat.zero_le _)
  change (f z).val + (i.val - 0) ≤ (f i).val at h
  omega

def heightShift {n k : ℕ} (hk : k ≤ n) :
    {h : Fin k → Fin (n+1) // StrictMono h} ≃
      {h : Fin k → Fin ((n-k+1)+1) // Monotone h} where
  toFun h := ⟨fun i => ⟨(h.val i).val - i.val, by
    have hi := i.isLt
    let last : Fin k := ⟨k-1, by omega⟩
    have hgap := heightGap h.val h.property i last (by
      change i.val ≤ k-1
      omega)
    change (h.val i).val + (k-1-i.val) ≤ (h.val last).val at hgap
    have hbound := (h.val last).isLt
    omega⟩, by
    intro i j hij
    change (h.val i).val - i.val ≤ (h.val j).val - j.val
    have hgap := heightGap h.val h.property i j hij
    have hle : i.val ≤ j.val := hij
    omega⟩
  invFun h := ⟨fun i => ⟨(h.val i).val + i.val, by
    have hbound := (h.val i).isLt
    omega⟩, by
    intro i j hij
    change (h.val i).val + i.val < (h.val j).val + j.val
    have hle : (h.val i).val ≤ (h.val j).val := h.property hij.le
    have hij' : i.val < j.val := hij
    omega⟩
  left_inv h := by
    apply Subtype.ext
    funext i
    apply Fin.ext
    change (h.val i).val - i.val + i.val = (h.val i).val
    exact Nat.sub_add_cancel (heightFloor h.val h.property i)
  right_inv h := by
    apply Subtype.ext
    funext i
    apply Fin.ext
    change (h.val i).val + i.val - i.val = (h.val i).val
    omega

def heightSetEquiv (n k : ℕ) :
    {h : Fin k → Fin (n + 1) // StrictMono h} ≃ Set.powersetCard (Fin (n + 1)) k where
  toFun h := ⟨Finset.univ.image h.val, by
    change (Finset.univ.image h.val).card = k
    rw [Finset.card_image_of_injective _ h.property.injective]
    simp⟩
  invFun s := ⟨s.val.orderEmbOfFin s.property, (s.val.orderEmbOfFin s.property).strictMono⟩
  left_inv h := by
    apply Subtype.ext
    symm
    apply Finset.orderEmbOfFin_unique _ _ h.property
    intro i
    exact Finset.mem_image_of_mem _ (Finset.mem_univ i)
  right_inv s := Subtype.ext (s.val.image_orderEmbOfFin_univ s.property)

theorem strictHeightCard (n k : ℕ) :
    Nat.card {h : Fin k → Fin (n + 1) // StrictMono h} = (n + 1).choose k := by
  rw [Nat.card_congr (heightSetEquiv n k), Set.powersetCard.card]
  simp

theorem lexBridge {d : ℕ} (a b : Fin d → Bool) :
    toLex a ≤ toLex b ↔ LexLE a b := by
  constructor
  · intro hab j ha hb
    rcases lt_or_eq_of_le hab with h | h
    · obtain ⟨i, hp, hi⟩ := h
      change a i < b i at hi
      obtain ⟨hai, hbi⟩ := Bool.lt_iff.mp hi
      refine ⟨i, ?_, hai, hbi⟩
      rcases lt_trichotomy i j with h | rfl | h
      · exact h
      · simp_all
      · have he : a j = b j := hp j h
        simp_all
    · have h' : a = b := toLex_inj.mp h
      simp_all
  · intro h
    by_contra! hba
    obtain ⟨j, hp, hj⟩ := hba
    change b j < a j at hj
    obtain ⟨hbj, haj⟩ := Bool.lt_iff.mp hj
    obtain ⟨i, hij, ha, hb⟩ := h j haj hbj
    have he : b i = a i := hp i hij
    simp_all

theorem strictLexBridge {d : ℕ} (a b : Fin d → Bool) :
    toLex a < toLex b ↔ LexLE a b ∧ a ≠ b := by
  constructor
  · intro h
    exact ⟨(lexBridge a b).mp h.le, fun e => h.ne (congrArg toLex e)⟩
  · rintro ⟨hle, hne⟩
    exact lt_of_le_of_ne ((lexBridge a b).mpr hle) (fun e => hne (toLex_inj.mp e))

theorem flipLex {d : ℕ} (a b : Fin d → Bool) :
    LexLE (fun i => !(a i)) (fun i => !(b i)) ↔ LexLE b a := by
  constructor
  · intro h j hbj haj
    obtain ⟨i, hi, ha, hb⟩ := h j (by simp [haj]) (by simp [hbj])
    exact ⟨i, hi, by simpa using hb, by simpa using ha⟩
  · intro h j haj hbj
    obtain ⟨i, hi, hb, ha⟩ := h j (by simpa using hbj) (by simpa using haj)
    exact ⟨i, hi, by simp [ha], by simp [hb]⟩

def StrictSet (n k : ℕ) : Set (BinaryMatrix n k) :=
  {M | (∀ i i' : Fin n, i < i' → toLex (M i') ≤ toLex (M i)) ∧
    (∀ j j' : Fin k, j < j' → toLex (fun i => M i j) < toLex (fun i => M i j'))}

def WeakSet (n k : ℕ) : Set (BinaryMatrix n k) :=
  {M | (∀ i i' : Fin n, i < i' → toLex (M i) ≤ toLex (M i')) ∧
    (∀ j j' : Fin k, j < j' → toLex (fun i => M i j') ≤ toLex (fun i => M i j))}

def strictShape (n k : ℕ) :
    StrictSet n k ≃ {M : BinaryMatrix n k // Shape true M} :=
  Equiv.subtypeEquivRight fun M => by
    change ((∀ i i' : Fin n, i < i' → toLex (M i') ≤ toLex (M i)) ∧ _) ↔ _
    simp only [Shape, lexBridge, strictLexBridge, true_implies]

def flipMatrix {n k : ℕ} (M : BinaryMatrix n k) : BinaryMatrix n k :=
  fun i j => !(M i j)

theorem flipRow {n k : ℕ} (M : BinaryMatrix n k) (i : Fin n) :
    flipMatrix M i = fun j => !(M i j) := rfl

theorem flipShape {n k : ℕ} (M : BinaryMatrix n k) :
    Shape false (flipMatrix M) ↔ M ∈ WeakSet n k := by
  simp only [Shape, flipRow, Bool.false_eq_true, false_implies, and_true,
    WeakSet, Set.mem_ofPred_eq, lexBridge, flipLex]

theorem flip_twice {n k : ℕ} (M : BinaryMatrix n k) : flipMatrix (flipMatrix M) = M := by
  funext i j
  simp [flipMatrix]

def weakShape (n k : ℕ) :
    WeakSet n k ≃ {M : BinaryMatrix n k // Shape false M} where
  toFun M := ⟨flipMatrix M.val, (flipShape M.val).mpr M.property⟩
  invFun M := ⟨flipMatrix M.val, (flipShape _).mp (by rw [flip_twice]; exact M.property)⟩
  left_inv M := Subtype.ext (flip_twice M.val)
  right_inv M := Subtype.ext (flip_twice M.val)

end OMA.A180987Proof

open OMA.A180987Proof

theorem OMA.A180987Proof.count_eq_choose (n k : ℕ) :
    OMA.S_oeis_a180987.T n k = (n + 1).choose k := by
  change Nat.card (StrictSet n k) = _
  exact (Nat.card_congr ((strictShape n k).trans (strictHeights n k))).trans
    (strictHeightCard n k)

theorem OMA.solution : type_of% @OMA.S_oeis_a180987.main := by
  intro n k _ hk
  change (StrictSet n k).ncard = (WeakSet (n - k + 1) k).ncard
  apply Set.ncard_congr'
  exact (strictShape n k).trans <| (strictHeights n k).trans <| (heightShift hk).trans <|
    (weakHeights (n - k + 1) k).symm.trans (weakShape (n - k + 1) k).symm
