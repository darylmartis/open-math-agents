import OMAStatements.S_oeis_a347018
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.List.Palindrome
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Int.Cast.Lemmas
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Tauto
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

namespace OMA.A347018Binary

/-- State numbers record the longest suffix that is a proper initial segment
of a forbidden word. In order these are the empty word, 0, 1, 01, 10, 010,
101, 1011, and 10110. A completed forbidden word leads to `none`. -/
abbrev State := Fin 9

def step (s : State) (b : Bool) : Option State :=
  if b then ![some 2, some 3, some 2, some 2, some 6, none, some 7, some 2, none] s
  else ![some 1, some 1, some 4, some 5, some 1, some 1, none, some 8, some 1] s

def advance (s : Option State) (b : Bool) : Option State := s.bind (step · b)

/-- Can two surviving ends be joined when the right end is read in reverse?
The table lists the incompatible right states for each left state. The two
identities below verify its behavior when a bit crosses the join and at
the terminal separator. -/
def compatible : Option State → Option State → Bool
  | some u, some v =>
    decide (v ∉ (![[], [6], [5,8], [4,5,8], [3,6,7], [2,3,6,7],
                   [1,4,5,6,8], [4,5,8], [2,3,6,7]] : Fin 9 → List State) u)
  | _, _ => false

theorem slide : ∀ (s t : Option State) (b : Bool),
    compatible (advance s b) t = compatible s (advance t b) := by decide

theorem compatible_one : ∀ s : Option State,
    compatible s (some 1) = (advance s false).isSome := by decide

def readWeight (f : State → ℤ) (s : Option State) : ℤ := s.elim 0 f

def push (f : State → ℤ) (s : State) : ℤ :=
  readWeight f (step s false) + readWeight f (step s true)

def weight (f : State → ℤ) : ℕ → State → ℤ
  | 0 => f
  | k + 1 => push (weight f k)

/-- Ordinary words finish at the right separator. Palindromes meet in the
middle, either with the two ends touching or with one freely chosen bit. -/
def ends (s : State) : ℤ := if compatible (some s) (some 1) then 1 else 0
def evenEnds (s : State) : ℤ := if compatible (some s) (some s) then 1 else 0
def oddEnds (s : State) : ℤ :=
  (if compatible (step s false) (some s) then 1 else 0) +
  (if compatible (step s true) (some s) then 1 else 0)

def ordered (k : ℕ) : ℤ := weight ends k 1
def pal (k : ℕ) : ℤ := weight (if k % 2 = 0 then evenEnds else oddEnds) (k / 2) 1

def total : ℕ → ℤ
  | 0 => 0
  | 1 | 2 => 2
  | k + 3 => ordered k + pal k

end OMA.A347018Binary

namespace OMA.A347018Binary

open List

def avoids (w : List Bool) : Prop :=
  ¬ ([false, true, false, true] <:+: w) ∧
  ¬ ([true, false, true, false] <:+: w) ∧
  ¬ ([true, false, true, true, false, true] <:+: w)

/-- Each entry lists the remaining suffixes of forbidden words whose nonempty
    proper prefix has just been seen at the end of the input. -/
def remaining : State → List (List Bool) :=
  ![
    [],
    [[true, false, true]],
    [[false, true, false], [false, true, true, false, true]],
    [[false, true], [false, true, false], [false, true, true, false, true]],
    [[true, false], [true, true, false, true], [true, false, true]],
    [[true], [true, false], [true, true, false, true], [true, false, true]],
    [[false], [true, false, true], [false, true], [false, true, false], [false, true, true, false, true]],
    [[false, true], [false, true, false], [false, true, true, false, true]],
    [[true], [true, false], [true, true, false, true], [true, false, true]]]

def allowed : Option State → List Bool → Prop
  | none, _ => False
  | some s, w => avoids w ∧ ∀ r ∈ remaining s, ¬ (r <+: w)

lemma allowed_step (s : Option State) (b : Bool) (w : List Bool) :
    allowed s (b :: w) ↔ allowed (advance s b) w := by
  cases s with
  | none => rfl
  | some s =>
    fin_cases s <;> cases b <;>
      simp [allowed, advance, step, remaining, avoids, List.infix_cons_iff] <;> tauto

lemma allowed_empty (s : Option State) : allowed s [] ↔ s.isSome = true := by
  cases s with
  | none => simp [allowed]
  | some s =>
    fin_cases s <;> simp [allowed, remaining, avoids]

lemma allowed_fold (s : Option State) (w : List Bool) :
    allowed s w ↔ (w.foldl advance s).isSome = true := by
  induction w generalizing s with
  | nil => exact allowed_empty s
  | cons b w ih => exact (allowed_step s b w).trans (ih _)

theorem valid_iff_compatible (w : List Bool) :
    OMA.S_oeis_a347018.valid w ↔ compatible (w.foldl advance (some 1)) (some 1) = true := by
  have h := allowed_fold (some 0) ([false] ++ w ++ [false])
  have hstep : advance (some 0) false = some 1 := by decide
  simpa [OMA.S_oeis_a347018.valid, avoids, allowed, remaining, List.foldl_append, hstep,
    compatible_one] using h

end OMA.A347018Binary

namespace A347018Words

/-- Picking the smaller of a word and its reverse chooses one representative
    for each orbit, including a palindromic word exactly once. -/
theorem twice_card_canonical {α : Type*} [LinearOrder α]
    (s : Finset α) (r : α → α) (hr : Function.Involutive r)
    (hs : ∀ w, r w ∈ s ↔ w ∈ s) :
    2 * (s.filter fun w => w ≤ r w).card =
      s.card + (s.filter fun w => w = r w).card := by
  have paired : (s.filter fun w => w < r w).card = (s.filter fun w => r w < w).card := by
    apply Finset.card_bijective r hr.bijective
    intro w
    simp only [Finset.mem_filter, hr w, hs w]
  have allParts := s.card_filter_add_card_filter_not (fun w => w ≤ r w)
  simp only [not_le] at allParts
  have lowParts := (s.filter fun w => w ≤ r w).card_filter_add_card_filter_not (fun w => w = r w)
  have heq : ((s.filter fun w => w ≤ r w).filter fun w => w = r w) =
      s.filter (fun w => w = r w) := by ext w; simp; grind
  have hlt : ((s.filter fun w => w ≤ r w).filter fun w => ¬ w = r w) =
      s.filter (fun w => w < r w) := by ext w; simp; grind
  rw [heq,hlt] at lowParts
  omega

end A347018Words

namespace A347018Words

def wrap (b : Bool) : List Bool ↪ List Bool where
  toFun w := b :: (w ++ [b])
  inj' := by intro w v h; simpa using h

@[simp] lemma wrap_apply (b : Bool) (w : List Bool) : wrap b w = b :: (w ++ [b]) := rfl

def palWords : ℕ → Finset (List Bool)
  | 0 => {[]}
  | 1 => {[false], [true]}
  | k+2 => ((palWords k).map (wrap false)) ∪ ((palWords k).map (wrap true))

lemma mem_palWords_sound : ∀ k w, w ∈ palWords k → w.length = k ∧ w.reverse = w
  | 0, w, h => by
    simp only [palWords, Finset.mem_singleton] at h
    subst w
    decide
  | 1, w, h => by
    simp only [palWords, Finset.mem_insert, Finset.mem_singleton] at h
    rcases h with rfl | rfl <;> decide
  | k+2, w, h => by
    rw [palWords, Finset.mem_union] at h
    rcases h with h | h
    all_goals
      obtain ⟨v, hv, rfl⟩ := Finset.mem_map.mp h
      obtain ⟨hl, hr⟩ := mem_palWords_sound k v hv
      simp [hl,hr]

lemma mem_palWords_complete {w : List Bool} (h : List.Palindrome w) :
    w ∈ palWords w.length := by
  induction h with
  | nil => simp [palWords]
  | singleton b => cases b <;> simp [palWords]
  | @cons_concat b w h ih =>
    rw [show (b :: (w ++ [b])).length = w.length + 2 by simp]
    rw [palWords, Finset.mem_union]
    cases b
    · exact Or.inl (Finset.mem_map.mpr ⟨_, ih, rfl⟩)
    · exact Or.inr (Finset.mem_map.mpr ⟨_, ih, rfl⟩)

lemma mem_palWords (k : ℕ) (w : List Bool) :
    w ∈ palWords k ↔ w.length = k ∧ w.reverse = w := by
  constructor
  · exact mem_palWords_sound k w
  · rintro ⟨rfl,h⟩
    exact mem_palWords_complete (List.Palindrome.of_reverse_eq h)

lemma sum_palWords_two {R : Type*} [AddCommMonoid R] (k : ℕ) (f : List Bool → R) :
    ∑ w ∈ palWords (k+2), f w =
      (∑ w ∈ palWords k, f (false :: (w ++ [false]))) +
      (∑ w ∈ palWords k, f (true :: (w ++ [true]))) := by
  have hd : Disjoint ((palWords k).map (wrap false)) ((palWords k).map (wrap true)) := by
    apply Finset.disjoint_left.mpr
    intro w hw hw'
    obtain ⟨a, _, rfl⟩ := Finset.mem_map.mp hw
    obtain ⟨b, _, h⟩ := Finset.mem_map.mp hw'
    simp at h
  rw [palWords, Finset.sum_union hd]
  simp [Finset.sum_map]

/-- The transfer for a fixed word reads the same bit on both sides.
    The compatibility identity allows that last bit to move to the other state. -/
lemma sum_palWords_transfer {σ R : Type*} [AddCommMonoid R] (next : σ → Bool → σ)
    (weight : σ → σ → R)
    (slide : ∀ s t b, weight (next s b) t = weight s (next t b))
    (k : ℕ) (s : σ) :
    (∑ w ∈ palWords (k+2), weight (w.foldl next s) s) =
      (∑ w ∈ palWords k, weight (w.foldl next (next s false)) (next s false)) +
      (∑ w ∈ palWords k, weight (w.foldl next (next s true)) (next s true)) := by
  rw [sum_palWords_two]
  simp only [List.foldl_cons, List.foldl_append, List.foldl_nil, slide]

end A347018Words

namespace OMA.A347018Binary

open A347018Words

def score (s t : Option State) : ℤ := if compatible s t then 1 else 0

lemma reverse_slide (s t : Option State) (w : List Bool) :
    compatible (w.foldl advance s) t = compatible s (w.reverse.foldl advance t) := by
  induction w generalizing s t with
  | nil => rfl
  | cons b w ih =>
    simp only [List.foldl_cons, List.reverse_cons, List.foldl_append, List.foldl_nil]
    rw [ih, slide]

lemma start_reverse (w : List Bool) :
    compatible (w.reverse.foldl advance (some 1)) (some 1) =
    compatible (w.foldl advance (some 1)) (some 1) := by
  have hs : ∀ s t : Option State, compatible s t = compatible t s := by decide
  rw [reverse_slide, List.reverse_reverse, hs]

def palSum (k : ℕ) (s : Option State) : ℤ :=
  ∑ w ∈ palWords k, score (w.foldl advance s) s

theorem palSum_step (k : ℕ) (s : Option State) :
    palSum (k+2) s = palSum k (advance s false) + palSum k (advance s true) := by
  exact sum_palWords_transfer advance score
    (fun s t b => by simp only [score, slide]) k s

theorem palSum_even (m : ℕ) (s : Option State) :
    palSum (2*m) s = readWeight (weight evenEnds m) s := by
  induction m generalizing s with
  | zero =>
    revert s
    decide
  | succ m ih =>
    rw [Nat.mul_succ, palSum_step, ih, ih]
    cases s <;> rfl

theorem palSum_odd (m : ℕ) (s : Option State) :
    palSum (2*m+1) s = readWeight (weight oddEnds m) s := by
  induction m generalizing s with
  | zero =>
    revert s
    decide
  | succ m ih =>
    rw [show 2*(m+1)+1 = (2*m+1)+2 by omega, palSum_step, ih, ih]
    cases s <;> rfl

theorem palSum_start (k : ℕ) : palSum k (some 1) = pal k := by
  by_cases he : k % 2 = 0
  · calc
      palSum k (some 1) = palSum (2*(k/2)) (some 1) := by congr 1; omega
      _ = pal k := by simpa [pal,he,readWeight] using palSum_even (k/2) (some 1)
  · calc
      palSum k (some 1) = palSum (2*(k/2)+1) (some 1) := by congr 1; omega
      _ = pal k := by simpa [pal,he,readWeight] using palSum_odd (k/2) (some 1)

end OMA.A347018Binary

namespace OMA.A347018Binary

open OMA.S_oeis_a347018 A347018Words

theorem mem_words (k : ℕ) (w : List Bool) : w ∈ words k ↔ w.length = k := by
  have hp (b : Bool) (v : List Bool) : prepend b v = b :: v := rfl
  induction k generalizing w with
  | zero => simp [words]
  | succ k ih =>
    cases w with
    | nil => simp [words, Finset.mem_map, hp]
    | cons b w => cases b <;> simp [words, Finset.mem_map, hp, ih]

theorem reverse_language
    (hvalid : ∀ w, valid w ↔ compatible (w.foldl advance (some 1)) (some 1) = true)
    (k : ℕ) (w : List Bool) : w.reverse ∈ language k ↔ w ∈ language k := by
  simp only [language, Finset.mem_filter, mem_words, List.length_reverse, hvalid, start_reverse]

theorem card_pal_language
    (hvalid : ∀ w, valid w ↔ compatible (w.foldl advance (some 1)) (some 1) = true)
    (k : ℕ) : (((language k).filter (fun w => w = w.reverse)).card : ℤ) = pal k := by
  have he : (language k).filter (fun w => w = w.reverse) =
      (palWords k).filter (fun w => compatible (w.foldl advance (some 1)) (some 1) = true) := by
    ext w
    simp only [language, Finset.mem_filter, mem_words, mem_palWords, hvalid]
    grind
  rw [he, ← palSum_start]
  simp [palSum, score]

theorem twice_a
    (hvalid : ∀ w, valid w ↔ compatible (w.foldl advance (some 1)) (some 1) = true)
    (k : ℕ) : 2 * a (k+3) = ((language k).card : ℤ) + pal k := by
  rw [a, ← card_pal_language hvalid]
  have hn := twice_card_canonical (language k) List.reverse List.reverse_reverse
    (reverse_language hvalid k)
  have hz := congrArg (fun n : ℕ => (n : ℤ)) hn
  push_cast at hz
  convert! hz using 8

end OMA.A347018Binary

namespace OMA.A347018Binary

open OMA.S_oeis_a347018

lemma sum_words_cons (f : List Bool → ℤ) (k : ℕ) :
    ∑ w ∈ words (k+1), f w =
      (∑ w ∈ words k, f (false :: w)) + (∑ w ∈ words k, f (true :: w)) := by
  have hp (b : Bool) (w : List Bool) : prepend b w = b :: w := rfl
  have hd : Disjoint ((words k).map (prepend false)) ((words k).map (prepend true)) := by
    apply Finset.disjoint_left.mpr
    intro w hw hv
    obtain ⟨u, _, rfl⟩ := Finset.mem_map.mp hw
    obtain ⟨v, _, he⟩ := Finset.mem_map.mp hv
    simp [hp] at he
  rw [words, Finset.sum_union hd]
  simp [Finset.sum_map, hp]

lemma ordered_transfer (f : State → ℤ) (k : ℕ) (s : Option State) :
    ∑ w ∈ words k, readWeight f (w.foldl advance s) = readWeight (weight f k) s := by
  induction k generalizing s with
  | zero => simp [words, weight]
  | succ k ih =>
    rw [sum_words_cons]
    simp only [List.foldl_cons, ih]
    cases s <;> simp [readWeight, advance, weight, push]

lemma ends_as_indicator (s : Option State) :
    readWeight ends s = if compatible s (some 1) then 1 else 0 := by
  cases s <;> rfl

lemma card_ordered (hvalid : ∀ w, valid w ↔ compatible (w.foldl advance (some 1)) (some 1) = true)
    (k : ℕ) : ((language k).card : ℤ) = ordered k := by
  have h := ordered_transfer ends k (some 1)
  simp only [ends_as_indicator] at h
  simpa [language, ordered, readWeight, ← hvalid, Finset.sum_boole] using h

end OMA.A347018Binary

namespace OMA.A347018Binary

/-- The six coefficients of p(t) = t⁵ − 2t⁴ + t³ − t² − t + 1. -/
def quintic {A : Type*} [AddCommGroup A] (a b c d e f : A) : A :=
  a - b - b + c - d - e + f

theorem push_quintic (a b c d e f : State → ℤ) :
    push (quintic a b c d e f) =
    quintic (push a) (push b) (push c) (push d) (push e) (push f) := by
  funext s
  cases h₀ : step s false <;> cases h₁ : step s true <;>
    simp [quintic, push, readWeight, h₀, h₁]
  all_goals ring

theorem push_zero : push 0 = 0 := by
  funext s
  cases h₀ : step s false <;> cases h₁ : step s true <;>
    simp [push, readWeight, h₀, h₁]

def defect (f : State → ℤ) (k : ℕ) : State → ℤ :=
  quintic (weight f (k+5)) (weight f (k+4)) (weight f (k+3))
    (weight f (k+2)) (weight f (k+1)) (weight f k)

theorem defect_succ (f : State → ℤ) (k : ℕ) :
    defect f (k+1) = push (defect f k) := by
  unfold defect
  rw [push_quintic]
  rfl

theorem defect_from (f : State → ℤ) (h : defect f 1 = 0) (k : ℕ) :
    defect f (k+1) = 0 := by
  induction k with
  | zero => exact h
  | succ k ih => rw [defect_succ f (k+1), ih, push_zero]

theorem ordinary_seed : defect ends 1 = 0 := by funext s; revert s; decide
theorem even_seed : defect evenEnds 1 = 0 := by funext s; revert s; decide
theorem odd_seed : defect oddEnds 1 = 0 := by funext s; revert s; decide

/-- The ordinary count obeys p(E), where E shifts the word length by one. -/
theorem ordered_quintic (k : ℕ) :
    quintic (ordered (k+6)) (ordered (k+5)) (ordered (k+4))
      (ordered (k+3)) (ordered (k+2)) (ordered (k+1)) = 0 :=
  congrFun (defect_from ends ordinary_seed k) 1

/-- Adding a mirrored letter pair advances the palindrome length by two,
    so the palindrome count obeys p(E²). -/
theorem pal_quintic (k : ℕ) :
    quintic (pal (k+12)) (pal (k+10)) (pal (k+8))
      (pal (k+6)) (pal (k+4)) (pal (k+2)) = 0 := by
  simp only [pal, show (k+12)%2 = k%2 by omega, show (k+10)%2 = k%2 by omega,
    show (k+8)%2 = k%2 by omega, show (k+6)%2 = k%2 by omega,
    show (k+4)%2 = k%2 by omega, show (k+2)%2 = k%2 by omega,
    show (k+12)/2 = k/2+6 by omega, show (k+10)/2 = k/2+5 by omega,
    show (k+8)/2 = k/2+4 by omega, show (k+6)/2 = k/2+3 by omega,
    show (k+4)/2 = k/2+2 by omega, show (k+2)/2 = k/2+1 by omega]
  split_ifs
  · exact congrFun (defect_from evenEnds even_seed (k/2)) 1
  · exact congrFun (defect_from oddEnds odd_seed (k/2)) 1

def Rec (n : ℕ) : Prop :=
  total n = 2*total (n-1) + total (n-2) - 3*total (n-3) + 2*total (n-4)
    - total (n-5) - 2*total (n-6) + total (n-7) + 3*total (n-8)
    - 4*total (n-9) - total (n-10) + 2*total (n-11) - 2*total (n-12)
    + 2*total (n-13) + total (n-14) - total (n-15)

theorem late (k : ℕ) : Rec (k+20) := by
  let c (j : ℕ) := ordered j + pal j
  change c (k+17) = 2*c (k+16) + c (k+15) - 3*c (k+14) + 2*c (k+13)
    - c (k+12) - 2*c (k+11) + c (k+10) + 3*c (k+9) - 4*c (k+8)
    - c (k+7) + 2*c (k+6) - 2*c (k+5) + 2*c (k+4) + c (k+3) - c (k+2)
  have h₁ := ordered_quintic (k+1)
  have h₂ := ordered_quintic (k+3)
  have h₃ := ordered_quintic (k+5)
  have h₄ := ordered_quintic (k+7)
  have h₅ := ordered_quintic (k+9)
  have h₆ := ordered_quintic (k+11)
  have h₇ := pal_quintic k
  have h₈ := pal_quintic (k+1)
  have h₉ := pal_quintic (k+2)
  have h₁₀ := pal_quintic (k+3)
  have h₁₁ := pal_quintic (k+4)
  have h₁₂ := pal_quintic (k+5)
  simp only [c, quintic, Nat.add_assoc, Nat.reduceAdd] at *
  -- Apply p(E²) to the ordinary relation and p(E) to the palindrome relation.
  -- Their sum is p(E)p(E²) applied to the sum of the two counts.
  linear_combination
    (h₆ - 2*h₅ + h₄ - h₃ - h₂ + h₁) + (h₁₂ - 2*h₁₁ + h₁₀ - h₉ - h₈ + h₇)

theorem initial : (List.range 15).map (fun i => total (i+1)) =
    [2,2,2,4,6,10,16,28,48,86,148,268,476,866,1556] := by decide

theorem early : Rec 16 ∧ Rec 17 ∧ Rec 18 ∧ Rec 19 := by unfold Rec; decide

theorem recurrence (n : ℕ) (hn : 15 < n) : Rec n := by
  by_cases h : 20 ≤ n
  · obtain ⟨k, rfl⟩ : ∃ k : ℕ, n = k+20 := ⟨n-20, by omega⟩
    exact late k
  · have hl : n = 16 ∨ n = 17 ∨ n = 18 ∨ n = 19 := by omega
    rcases hl with rfl | rfl | rfl | rfl
    · exact early.1
    · exact early.2.1
    · exact early.2.2.1
    · exact early.2.2.2

end OMA.A347018Binary

namespace OMA.A347018Binary

open OMA.S_oeis_a347018

theorem total_eq_twice : ∀ n, total n = 2 * a n
  | 0 | 1 | 2 => by decide
  | k+3 => by
    rw [twice_a valid_iff_compatible, card_ordered valid_iff_compatible]
    rfl

end OMA.A347018Binary

open OMA.A347018Binary OMA.S_oeis_a347018

theorem OMA.solution : type_of% @OMA.S_oeis_a347018.main := by
  constructor
  · have double_injective : Function.Injective (fun x : ℤ => 2*x) := by
      intro x y h
      change 2*x = 2*y at h
      omega
    apply List.map_injective_iff.mpr double_injective
    simpa only [List.map_map, Function.comp_def, ← total_eq_twice] using
      (show (List.range 15).map (fun i => total (i+1)) =
        [1,1,1,2,3,5,8,14,24,43,74,134,238,433,778].map (fun x : ℤ => 2*x) from initial)
  · intro n hn
    have h := recurrence n hn
    unfold Rec at h
    simp only [total_eq_twice] at h
    omega
