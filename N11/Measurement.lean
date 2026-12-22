import Mathlib

/-! # Qubit states and binary projective measurements -/
namespace N11.Qubit
open Matrix
noncomputable section

/-- The Pauli matrix `σx`. -/
def σx : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; 1, 0]

/-- The Pauli matrix `σy`. -/
def σy : Matrix (Fin 2) (Fin 2) ℂ := !![0, -Complex.I; Complex.I, 0]

/-- The Pauli matrix `σz`. -/
def σz : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; 0, -1]

/-- The matrix that belongs to the point `(x, y, z)`: one half of `1 + x σx + y σy + z σz`. -/
def ρ (x y z : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  (1/2 : ℂ) • (1 + (x:ℂ) • σx + (y:ℂ) • σy + (z:ℂ) • σz)

/-- The four entries of `ρ x y z`, written out. -/
theorem ρ_eq (x y z : ℝ) :
    ρ x y z = !![((1 + z) / 2 : ℂ), ((x - y * Complex.I) / 2 : ℂ);
                 ((x + y * Complex.I) / 2 : ℂ), ((1 - z) / 2 : ℂ)] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [ρ, σx, σy, σz] <;> ring

/-- The matrix of a point is Hermitian. This is the first condition on a density matrix. -/
theorem ρ_isHermitian (x y z : ℝ) : (ρ x y z).IsHermitian := by
  rw [Matrix.IsHermitian, ρ_eq]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Complex.ext_iff]

/-- The matrix of a point has trace one. The chances of all outcomes add up to one. -/
theorem ρ_trace (x y z : ℝ) : (ρ x y z).trace = 1 := by
  rw [ρ_eq]
  simp [Matrix.trace, Fin.sum_univ_two]
  ring

/-- Different points give different matrices. -/
theorem ρ_injective {x y z x' y' z' : ℝ} (h : ρ x y z = ρ x' y' z') :
    x = x' ∧ y = y' ∧ z = z' := by
  rw [ρ_eq, ρ_eq] at h
  have h00 := congrFun (congrFun h 0) 0
  have h10 := congrFun (congrFun h 1) 0
  simp [Complex.ext_iff] at h00 h10
  exact ⟨h10.1, h10.2, h00⟩

/-- Every Hermitian 2×2 matrix of trace one is the matrix of exactly one point `(x, y, z)`.
The coordinates determine the measurement direction for a pure state. -/
theorem hermitian_trace_one (M : Matrix (Fin 2) (Fin 2) ℂ) (hM : M.IsHermitian)
    (htr : M.trace = 1) : ∃! r : ℝ × ℝ × ℝ, M = ρ r.1 r.2.1 r.2.2 := by
  have h00 : star (M 0 0) = M 0 0 := by
    have := congrFun (congrFun hM 0) 0
    simpa [Matrix.conjTranspose_apply] using this
  have h11 : star (M 1 1) = M 1 1 := by
    have := congrFun (congrFun hM 1) 1
    simpa [Matrix.conjTranspose_apply] using this
  have h01 : star (M 1 0) = M 0 1 := by
    have := congrFun (congrFun hM 0) 1
    simpa [Matrix.conjTranspose_apply] using this
  have htr' : M 0 0 + M 1 1 = 1 := by
    simpa [Matrix.trace, Fin.sum_univ_two] using htr
  simp only [Complex.ext_iff, Complex.star_def, Complex.conj_re, Complex.conj_im,
    Complex.add_re, Complex.add_im, Complex.one_re, Complex.one_im] at h00 h11 h01 htr'
  refine ⟨(2 * (M 1 0).re, 2 * (M 1 0).im, (M 0 0).re - (M 1 1).re), ?_, ?_⟩
  · show M = ρ (2 * (M 1 0).re) (2 * (M 1 0).im) ((M 0 0).re - (M 1 1).re)
    rw [ρ_eq]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Complex.ext_iff] <;> constructor <;> linarith
  · rintro ⟨x, y, z⟩ hxyz
    have hxyz' : M = ρ x y z := hxyz
    have key : ρ x y z = ρ (2 * (M 1 0).re) (2 * (M 1 0).im) ((M 0 0).re - (M 1 1).re) := by
      rw [← hxyz']
      rw [ρ_eq]
      ext i j
      fin_cases i <;> fin_cases j <;> simp [Complex.ext_iff] <;> constructor <;> linarith
    obtain ⟨hx, hy, hz⟩ := ρ_injective key
    simp [hx, hy, hz]

/-- A state is pure (the matrix is a projection) exactly when the point lies on the surface of
the ball. Mixed states are the inside. -/
theorem ρ_pure_iff (x y z : ℝ) :
    ρ x y z * ρ x y z = ρ x y z ↔ x ^ 2 + y ^ 2 + z ^ 2 = 1 := by
  rw [ρ_eq]
  constructor
  · intro h
    have h00 := congrFun (congrFun h 0) 0
    simp [Matrix.mul_apply, Fin.sum_univ_two, Complex.ext_iff] at h00
    nlinarith [h00]
  · intro h
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, Complex.ext_iff] <;>
      constructor <;> nlinarith [h]

end
end N11.Qubit

namespace N11.Measurement
open Matrix
noncomputable section
variable {N I : Type*} [Fintype N] [DecidableEq N] [Fintype I]

/-- A complete family of mutually orthogonal self-adjoint projections. -/
structure Projective (P : I → Matrix N N ℂ) : Prop where
  hermitian : ∀ i, (P i).IsHermitian
  idem : ∀ i, P i * P i = P i
  orthogonal : ∀ i j, i ≠ j → P i * P j = 0
  complete : ∑ i, P i = 1

/-- A projection and its complement, with true labeling the projection. -/
def binary (E : Matrix N N ℂ) (i : Bool) := if i then E else 1 - E

theorem binary_projective (E : Matrix N N ℂ) (hh : E.IsHermitian) (he : E * E = E) :
    Projective (binary E) := by
  constructor
  · intro i
    cases i <;> simp [binary, Matrix.IsHermitian, hh.eq]
  · intro i
    cases i <;> simp [binary, Matrix.mul_sub, Matrix.sub_mul, he]
  · intro i j hn
    cases i <;> cases j <;> simp_all [binary, Matrix.mul_sub, Matrix.sub_mul]
  · simp [binary]

end
end N11.Measurement
