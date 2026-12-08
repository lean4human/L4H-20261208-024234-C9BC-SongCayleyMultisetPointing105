-- trureturing-ref: e06a13acafb2078b0f9de23b9d7aeb845b287ea0
import Target
import D5.S3.Combinatorics.Permutation.Cayley.Song1015
import Mathlib.Data.Nat.Choose.Vandermonde
import Mathlib.Tactic.FieldSimp

open scoped BigOperators

private theorem song1015PointingCard (p j : ℕ) :
    Nat.card (song1015Pointing (Fin p) j) = (p + j - 1).choose j := by
  let e : song1015Pointing (Fin p) j ≃ Sym (Fin p) j :=
    { toFun := fun M => Sym.mk M.val M.prop
      invFun := fun M => ⟨(M : Multiset (Fin p)), Sym.card_coe (s := M)⟩
      left_inv := fun M => Subtype.ext (Sym.coe_mk M.val M.prop)
      right_inv := fun M => by apply Sym.ext; simp }
  rw [Nat.card_congr e, Sym.natCard_sym_eq_choose, Nat.card_fin]

private theorem song1015PointedSeriesZero (F : PowerSeries ℚ) :
    song1015PointedSeries 0 F = F := by
  ext p
  simp [song1015PointedSeries, song1015PointingCard]

private theorem song1015DerivativeCoeff (F : PowerSeries ℚ) (p i : ℕ) :
    PowerSeries.coeff p (PowerSeries.X ^ i * PowerSeries.derivative^[i] F) =
      (p.descFactorial i : ℚ) * PowerSeries.coeff p F := by
  rw [PowerSeries.coeff_X_pow_mul']
  by_cases h : i ≤ p
  · rw [ite_eq_left h, PowerSeries.coeff_iterate_derivative, Nat.sub_add_cancel h]
    congr 2
    conv_rhs => rw [← Nat.sub_add_cancel h]
    rw [Nat.add_descFactorial_eq_ascFactorial]
  · rw [ite_eq_right h, Nat.descFactorial_eq_zero_iff_lt.mpr (Nat.lt_of_not_ge h)]
    simp

private theorem song1015ChooseExpansion (p j : ℕ) (hj : 0 < j) :
    ((p + j - 1).choose j : ℚ) =
      ∑ i ∈ Finset.range (j + 1), (p.choose i : ℚ) * ((j - 1).choose (j - i) : ℚ) := by
  have h : p + j - 1 = p + (j - 1) := by omega
  rw [h]
  exact_mod_cast ((Nat.add_choose_eq p (j - 1) j).trans
    (Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk _ _))

private theorem song1015PointedSeriesPositive (F : PowerSeries ℚ) (j : ℕ) (hj : 0 < j) :
    song1015PointedSeries j F =
      ∑ i ∈ Finset.range (j + 1),
        ((Nat.choose (j - 1) (j - i) : ℚ) / (i.factorial : ℚ)) •
          (PowerSeries.X ^ i * PowerSeries.derivative^[i] F) := by
  ext p
  simp only [song1015PointedSeries, PowerSeries.coeff_mk, song1015PointingCard,
    map_sum, PowerSeries.coeff_smul, song1015DerivativeCoeff, smul_eq_mul]
  rw [song1015ChooseExpansion p j hj, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  rw [Nat.descFactorial_eq_factorial_mul_choose, Nat.cast_mul]
  have h : (i.factorial : ℚ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero i
  field_simp

theorem wishpool_solution : wishpool_target_prop := by
  refine ⟨?_, song1015PointingCard, song1015PointedSeriesZero, song1015PointedSeriesPositive⟩
  intro m l hr
  exact D5.S3.Combinatorics.Permutation.Cayley.Song1015.result m l hr
