import N11.Average.Rotation

/-!
# Rotations about a fixed axis

The orbit of a second direction is a circle. Its dot product with a
third direction is a constant plus one harmonic of the angle.
-/
namespace N11.TangentScore
open GrothendieckThree Filter Topology MeasureTheory Set Matrix
noncomputable section

/-- Rotation by angle t about the direction x. -/
def spinMatrix (x : Dir) (t : ℝ) : Matrix (Fin 3) (Fin 3) ℝ := fun i j =>
  Real.cos t*(if i=j then 1 else 0) + (1-Real.cos t)*x.val i*x.val j +
    Real.sin t*turn x.val i j

theorem spin_mem (x : Dir) (t : ℝ) : spinMatrix x t ∈ Matrix.orthogonalGroup (Fin 3) ℝ := by
  rw [Matrix.mem_orthogonalGroup_iff]
  have hx := dp_self x
  have ht := Real.sin_sq_add_cos_sq t
  simp only [dp,Fin.sum_univ_three] at hx
  ext i j
  change ∑ k, spinMatrix x t i k*spinMatrix x t j k = _
  simp only [spinMatrix,Matrix.one_apply,Fin.sum_univ_three]
  generalize Real.sin t = s at *
  generalize Real.cos t = c at *
  generalize e0 : x.val 0 = x0 at *
  generalize e1 : x.val 1 = x1 at *
  generalize e2 : x.val 2 = x2 at *
  fin_cases i <;> fin_cases j <;> simp [turn,e0,e1,e2]
  · linear_combination (1-x0*x0)*ht + (s^2+(1-c)^2*x0*x0)*hx
  · linear_combination (-x0*x1)*ht + ((1-c)^2*x0*x1)*hx
  · linear_combination (-x0*x2)*ht + ((1-c)^2*x0*x2)*hx
  · linear_combination (-x0*x1)*ht + ((1-c)^2*x0*x1)*hx
  · linear_combination (1-x1*x1)*ht + (s^2+(1-c)^2*x1*x1)*hx
  · linear_combination (-x1*x2)*ht + ((1-c)^2*x1*x2)*hx
  · linear_combination (-x0*x2)*ht + ((1-c)^2*x0*x2)*hx
  · linear_combination (-x1*x2)*ht + ((1-c)^2*x1*x2)*hx
  · linear_combination (1-x2*x2)*ht + (s^2+(1-c)^2*x2*x2)*hx

def spin (x : Dir) (t : ℝ) : Rot := ⟨spinMatrix x t,spin_mem x t⟩

def triple (x y z : Vec) : ℝ :=
  (x 1*y 2-x 2*y 1)*z 0 + (x 2*y 0-x 0*y 2)*z 1 + (x 0*y 1-x 1*y 0)*z 2

theorem spin_dp (x y z : Dir) (t : ℝ) : dp (act (spin x t) y).val z.val =
    dp x.val y.val*dp x.val z.val +
      Real.cos t*(dp y.val z.val-dp x.val y.val*dp x.val z.val) +
      Real.sin t*triple x.val y.val z.val := by
  have e : dp (act (spin x t) y).val z.val =
      ∑ i, (∑ j, spinMatrix x t i j*y.val j)*z.val i := rfl
  have h (i : Fin 3) : ∑ j, spinMatrix x t i j*y.val j =
      Real.cos t*y.val i + (1-Real.cos t)*x.val i*dp x.val y.val +
        Real.sin t*dp (turn x.val i) y.val := by
    simp only [spinMatrix,add_mul,Finset.sum_add_distrib,dp,
      Finset.mul_sum,mul_ite,mul_one,mul_zero,ite_mul,zero_mul,Finset.sum_ite_eq,
      Finset.mem_univ,if_true]
    simp only [mul_assoc]
  rw [e]
  simp_rw [h]
  have u0 : dp (turn x.val 0) y.val = -x.val 2*y.val 1+x.val 1*y.val 2 := by
    simp [dp,turn,Fin.sum_univ_three]
  have u1 : dp (turn x.val 1) y.val = x.val 2*y.val 0-x.val 0*y.val 2 := by
    simp [dp,turn,Fin.sum_univ_three]; ring
  have u2 : dp (turn x.val 2) y.val = -x.val 1*y.val 0+x.val 0*y.val 1 := by
    simp [dp,turn,Fin.sum_univ_three]
  rw [Fin.sum_univ_three,u0,u1,u2]
  simp only [dp,triple,Fin.sum_univ_three]
  ring

theorem spin_axis (x : Dir) (t : ℝ) : act (spin x t) x = x := by
  have hx := dp_self x
  apply Subtype.ext
  funext i
  simp only [dp,Fin.sum_univ_three] at hx
  fin_cases i <;> simp [act,spin,spinMatrix,Matrix.mulVec,dotProduct,Fin.sum_univ_three,turn]
  · linear_combination ((1-Real.cos t)*x.val 0)*hx
  · linear_combination ((1-Real.cos t)*x.val 1)*hx
  · linear_combination ((1-Real.cos t)*x.val 2)*hx

theorem spin_cont (x : Dir) : Continuous (spin x) := by
  refine Continuous.subtype_mk ?_ _
  refine continuous_pi fun i => continuous_pi fun j => ?_
  unfold spinMatrix
  fun_prop

theorem gramian (x y z : Dir) :
    (dp y.val z.val-dp x.val y.val*dp x.val z.val)^2 + triple x.val y.val z.val^2 =
      (1-dp x.val y.val^2)*(1-dp x.val z.val^2) := by
  have hx := dp_self x
  have hy := dp_self y
  have hz := dp_self z
  have g : triple x.val y.val z.val^2 =
      dp x.val x.val*dp y.val y.val*dp z.val z.val +
        2*dp x.val y.val*dp y.val z.val*dp x.val z.val - dp x.val x.val*dp y.val z.val^2 -
        dp y.val y.val*dp x.val z.val^2 - dp z.val z.val*dp x.val y.val^2 := by
    simp only [triple,dp,Fin.sum_univ_three]
    ring
  rw [g,hx,hy,hz]
  ring
end
end N11.TangentScore
