import Mathlib

/-! # The singlet and its mixture with white noise -/
namespace N11.NoisyBell
open Matrix
open scoped ComplexOrder Kronecker
noncomputable section

variable {m n : Type*}

/-- A product with a sum on the right is the sum of the products. -/
theorem kronecker_sum {ι : Type*} (s : Finset ι) (X : Matrix m m ℂ) (Y : ι → Matrix n n ℂ) :
    X ⊗ₖ (∑ j ∈ s, Y j) = ∑ j ∈ s, X ⊗ₖ Y j := by
  ext ⟨a, b⟩ ⟨c, d⟩
  simp [Matrix.sum_apply, Finset.mul_sum]

/-- A product with a sum on the left is the sum of the products. -/
theorem sum_kronecker {ι : Type*} (s : Finset ι) (X : ι → Matrix m m ℂ) (Y : Matrix n n ℂ) :
    (∑ i ∈ s, X i) ⊗ₖ Y = ∑ i ∈ s, X i ⊗ₖ Y := by
  ext ⟨a, b⟩ ⟨c, d⟩
  simp [Matrix.sum_apply, Finset.sum_mul]

/-- The singlet vector `01 - 10` of two qubits, not normalized. -/
def singletVec : Fin 2 × Fin 2 → ℂ := fun p =>
  if p = (0, 1) then 1 else if p = (1, 0) then -1 else 0

/-- The singlet state of two qubits as a density matrix: half the projector on `01 - 10`. -/
noncomputable def singlet : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  ((1 / 2 : ℝ) : ℂ) • Matrix.vecMulVec singletVec (star singletVec)

theorem singletVec_00 : singletVec (0, 0) = 0 := by simp [singletVec]

theorem singletVec_01 : singletVec (0, 1) = 1 := by simp [singletVec]

theorem singletVec_10 : singletVec (1, 0) = -1 := by simp [singletVec]

theorem singletVec_11 : singletVec (1, 1) = 0 := by simp [singletVec]

/-- The entries of the singlet state. -/
theorem singlet_apply (p q : Fin 2 × Fin 2) :
    singlet p q = singletVec p * star (singletVec q) / 2 := by
  simp [singlet, Matrix.vecMulVec_apply]
  ring

/-- The singlet is a positive matrix. -/
theorem singlet_posSemidef : singlet.PosSemidef := by
  unfold singlet
  exact (Matrix.posSemidef_vecMulVec_self_star singletVec).smul
    (Complex.zero_le_real.mpr (by norm_num))

/-- The singlet has trace 1. With `singlet_posSemidef` this says it is a state. -/
theorem singlet_trace : singlet.trace = 1 := by
  simp only [Matrix.trace, Matrix.diag_apply, Fintype.sum_prod_type, Fin.sum_univ_two,
    singlet_apply, singletVec_00, singletVec_01, singletVec_10, singletVec_11]
  norm_num

/-- The average of a product of two measurements in the singlet state, written out in the
entries of the two matrices. -/
theorem singlet_corr (A B : Matrix (Fin 2) (Fin 2) ℂ) :
    (singlet * (A ⊗ₖ B)).trace
      = (A 0 0 * B 1 1 - A 0 1 * B 1 0 - A 1 0 * B 0 1 + A 1 1 * B 0 0) / 2 := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Fintype.sum_prod_type,
    Fin.sum_univ_two, singlet_apply, singletVec_00, singletVec_01, singletVec_10,
    singletVec_11, Matrix.kronecker_apply]
  simp only [star_zero, star_one, star_neg]
  ring

abbrev Pair := Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ

def state (v : ℝ) : Pair := (v : ℂ) • singlet + (((1-v)/4 : ℝ) : ℂ) • (1 : Pair)

theorem density (v : ℝ) (hv : 0 ≤ v) (hv' : v ≤ 1) :
    (state v).PosSemidef ∧ (state v).trace = 1 := by
  constructor
  · exact (singlet_posSemidef.smul (Complex.nonneg_iff.mpr ⟨hv,rfl⟩)).add
      (Matrix.PosSemidef.one.smul (Complex.nonneg_iff.mpr
        ⟨div_nonneg (sub_nonneg.mpr hv') (by norm_num),rfl⟩))
  · rw [state,trace_add,trace_smul,trace_smul,singlet_trace,trace_one]
    simp only [smul_eq_mul,Fintype.card_prod,Fintype.card_fin]
    push_cast
    ring

end
end N11.NoisyBell
