import Mathlib

/-! Elementary deletion bounds. The algebraic incidence theorem of Raz, Sharir,
and de Zeeuw is NOT formalized here. These lemmas supply its outlier bookkeeping.
-/
namespace CurveOutliers

open Finset Filter Asymptotics
open scoped Classical

/-- In a family whose distinct blocks share at most one point, the number of
blocks of size at least two meeting `B` is at most `|B| * |S|`. -/
theorem touching_card_le {α : Type*} [DecidableEq α] (S B : Finset α) (F : Finset (Finset α))
    (contained : ∀ L ∈ F, L ⊆ S)
    (large : ∀ L ∈ F, 2 ≤ L.card)
    (unique : ∀ L ∈ F, ∀ M ∈ F, ∀ p ∈ L, ∀ q ∈ L,
      p ≠ q → p ∈ M → q ∈ M → L = M) :
    (F.filter fun L => ¬Disjoint L B).card ≤ B.card * S.card := by
  classical
  let T := F.filter fun L => ¬Disjoint L B
  have pair : ∀ L : {L // L ∈ T},
      ∃ p : {p // p ∈ B}, ∃ q : {q // q ∈ S},
        p.val ∈ L.val ∧ q.val ∈ L.val ∧ p.val ≠ q.val := by
    intro L
    obtain ⟨hF, hB⟩ := mem_filter.mp L.property
    obtain ⟨p, hpL, hpB⟩ := not_disjoint_iff.mp hB
    obtain ⟨q, hqL, hqp⟩ := exists_mem_ne (s := L.val)
      (by have := large L.val hF; omega) p
    exact ⟨⟨p, hpB⟩, ⟨q, contained L.val hF hqL⟩, hpL, hqL, Ne.symm hqp⟩
  choose p q hp hq hpq using pair
  let f : {L // L ∈ T} → {p // p ∈ B} × {q // q ∈ S} := fun L => (p L, q L)
  have injective : Function.Injective f := by
    intro L M eq
    have ep : (p L).val = (p M).val := congrArg (fun z => z.1.val) eq
    have eq' : (q L).val = (q M).val := congrArg (fun z => z.2.val) eq
    apply Subtype.ext
    exact unique L.val (mem_filter.mp L.property).1 M.val
      (mem_filter.mp M.property).1 (p L).val (hp L) (q L).val (hq L)
      (hpq L) (ep ▸ hp M) (eq' ▸ hq M)
  simpa [T] using Fintype.card_le_of_injective f injective

/-- Removing `B` loses at most `|B| * |S|` blocks. -/
theorem deletion_bound {α : Type*} [DecidableEq α] (S B : Finset α) (F : Finset (Finset α))
    (contained : ∀ L ∈ F, L ⊆ S)
    (large : ∀ L ∈ F, 2 ≤ L.card)
    (unique : ∀ L ∈ F, ∀ M ∈ F, ∀ p ∈ L, ∀ q ∈ L,
      p ≠ q → p ∈ M → q ∈ M → L = M) :
    F.card ≤ (F.filter fun L => Disjoint L B).card + B.card * S.card := by
  have bound := touching_card_le S B F contained large unique
  have partition := card_filter_add_card_filter_not (s := F) (p := fun L => Disjoint L B)
  omega

/-- Exact four-point lines represented by their four sample points. Saturation
means every sample point on the block's affine span is already in the block. -/
noncomputable def fourBlocks (S : Finset (EuclideanSpace ℝ (Fin 2))) :
    Finset (Finset (EuclideanSpace ℝ (Fin 2))) :=
  (Finset.powerset S).filter fun (L : Finset (EuclideanSpace ℝ (Fin 2))) =>
    L.card = 4 ∧ Collinear ℝ (↑L : Set (EuclideanSpace ℝ (Fin 2))) ∧
    ∀ p ∈ S, p ∈ affineSpan ℝ (↑L : Set (EuclideanSpace ℝ (Fin 2))) → p ∈ L

private theorem mem_fourBlocks {S L : Finset (EuclideanSpace ℝ (Fin 2))} :
    L ∈ fourBlocks S ↔ L ⊆ S ∧ L.card = 4 ∧
      Collinear ℝ (↑L : Set (EuclideanSpace ℝ (Fin 2))) ∧
      ∀ p ∈ S, p ∈ affineSpan ℝ (↑L : Set (EuclideanSpace ℝ (Fin 2))) → p ∈ L := by
  simp only [fourBlocks, mem_filter, mem_powerset]

private theorem blocks_unique (S L M : Finset (EuclideanSpace ℝ (Fin 2)))
    (hL : L ∈ fourBlocks S) (hM : M ∈ fourBlocks S)
    (p q : EuclideanSpace ℝ (Fin 2)) (hpL : p ∈ L) (hqL : q ∈ L)
    (hpq : p ≠ q) (hpM : p ∈ M) (hqM : q ∈ M) : L = M := by
  obtain ⟨hLS, _, colL, satL⟩ := mem_fourBlocks.mp hL
  obtain ⟨hMS, _, colM, satM⟩ := mem_fourBlocks.mp hM
  have span : affineSpan ℝ (↑L : Set (EuclideanSpace ℝ (Fin 2))) =
      affineSpan ℝ (↑M : Set (EuclideanSpace ℝ (Fin 2))) :=
    (colL.affineSpan_eq_of_ne hpL hqL hpq).symm.trans
      (colM.affineSpan_eq_of_ne hpM hqM hpq)
  apply Finset.Subset.antisymm
  · intro x hx
    apply satM x (hLS hx)
    rw [← span]
    exact subset_affineSpan ℝ (↑L : Set (EuclideanSpace ℝ (Fin 2))) hx
  · intro x hx
    apply satL x (hMS hx)
    rw [span]
    exact subset_affineSpan ℝ (↑M : Set (EuclideanSpace ℝ (Fin 2))) hx

private theorem blocks_survive (S B : Finset (EuclideanSpace ℝ (Fin 2))) :
    (fourBlocks S).filter (fun L => Disjoint L B) ⊆ fourBlocks (S \ B) := by
  intro L hL
  obtain ⟨hL, hB⟩ := mem_filter.mp hL
  obtain ⟨hLS, hc, hcol, hsat⟩ := mem_fourBlocks.mp hL
  apply mem_fourBlocks.mpr
  refine ⟨?_, hc, hcol, ?_⟩
  · intro x hx
    exact mem_sdiff.mpr ⟨hLS hx, disjoint_left.mp hB hx⟩
  · intro x hx hspan
    exact hsat x (mem_sdiff.mp hx).1 hspan

private theorem blocks_large (S L : Finset (EuclideanSpace ℝ (Fin 2)))
    (hL : L ∈ fourBlocks S) : 2 ≤ L.card :=
  (show 2 ≤ 4 by omega).trans_eq (mem_fourBlocks.mp hL).2.1.symm

/-- A concrete planar version of the deletion bound, with no incidence
hypotheses or unproved algebraic results. -/
theorem four_lines_deletion (S B : Finset (EuclideanSpace ℝ (Fin 2))) :
    (fourBlocks S).card ≤ (fourBlocks (S \ B)).card + B.card * S.card := by
  calc
    (fourBlocks S).card ≤
        ((fourBlocks S).filter fun L => Disjoint L B).card + B.card * S.card :=
      deletion_bound S B (fourBlocks S)
        (fun L hL => (mem_fourBlocks.mp hL).1)
        (fun L hL => blocks_large S L hL)
        (fun L hL M hM p hpL q hqL hpq hpM hqM =>
          blocks_unique S L M hL hM p q hpL hqL hpq hpM hqM)
    _ ≤ (fourBlocks (S \ B)).card + B.card * S.card :=
      Nat.add_le_add_right (Finset.card_le_card (blocks_survive S B)) _
/-- A subquadratic good count survives a sublinear exceptional set. -/
theorem littleO_transfer (f g b : ℕ → ℝ)
    (fg : ∀ n, 0 ≤ f n ∧ f n ≤ g n + b n * n)
    (gn : ∀ n, 0 ≤ g n) (bn : ∀ n, 0 ≤ b n)
    (hg : g =o[atTop] fun n => (n : ℝ)^2)
    (hb : b =o[atTop] fun n => (n : ℝ)) :
    f =o[atTop] fun n => (n : ℝ)^2 := by
  have product : (fun n => b n * n) =o[atTop] fun n => (n : ℝ)^2 := by
    simpa only [pow_two] using hb.mul_isBigO (isBigO_refl (fun n : ℕ => (n : ℝ)) atTop)
  apply (isBigO_of_le atTop ?_).trans_isLittleO (hg.add product)
  intro n
  rw [Real.norm_of_nonneg (fg n).1,
    Real.norm_of_nonneg (add_nonneg (gn n) (mul_nonneg (bn n) (Nat.cast_nonneg n)))]
  exact (fg n).2

#print axioms touching_card_le
#print axioms deletion_bound
#print axioms four_lines_deletion
#print axioms littleO_transfer

end CurveOutliers
