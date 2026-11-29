import OMAStatements.S_oeis_a071102
import Mathlib.Tactic.NormNum

open OMA.S_oeis_a071102

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a071102.main) := by
  intro h
  have even := (h.2 1 (by decide)).2
  have gram : a 2 = 4 := by
    letI : Subsingleton (Cell 2) := inferInstanceAs (Subsingleton (Fin 1 × Fin 1))
    let center : Fin 1 × Fin 1 := (0, 0)
    rw [a, Matrix.det_eq_elem_of_subsingleton _ center, Matrix.mul_apply]
    norm_num [Fintype.sum_prod_type, Fin.sum_univ_two, Matrix.conjTranspose_apply,
      kasteleyn, center, Complex.I_mul_I]
  norm_num [trigProduct, gram] at even
