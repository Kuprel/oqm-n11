import N11.Average.Rotation

/-!
# Every direction can be carried to every other

The reflection exchanging two unit vectors is an orthogonal matrix.
-/
namespace N11.TangentScore
open GrothendieckThree Filter Topology MeasureTheory Set Matrix
noncomputable section

/-- Any direction can be carried to any other by one reflection. -/
theorem carry (x y : Dir) : ∃ R : Rot, act R x = y := by
  by_cases h : x = y
  · exact ⟨1,h ▸ act_one x⟩
  obtain ⟨d,hd⟩ : ∃ d : Vec, ∀ k, d k = y.val k - x.val k := ⟨_,fun _ => rfl⟩
  have nz : dp d d ≠ 0 := by
    intro e
    apply h
    apply Subtype.ext
    funext k
    have z := (Finset.sum_eq_zero_iff_of_nonneg fun k _ => mul_self_nonneg (d k)).mp e k
      (Finset.mem_univ k)
    have := mul_self_eq_zero.mp z
    rw [hd] at this
    linarith
  let A : Matrix (Fin 3) (Fin 3) ℝ := fun i j => (if i=j then 1 else 0) - 2/dp d d*d i*d j
  have hx := dp_self x
  have hy := dp_self y
  have hA : A ∈ Matrix.orthogonalGroup (Fin 3) ℝ := by
    rw [Matrix.mem_orthogonalGroup_iff]
    have hq : (dp d d)⁻¹ * dp d d = 1 := inv_mul_cancel₀ nz
    have ex : dp d d = d 0*d 0+d 1*d 1+d 2*d 2 := by simp only [dp,Fin.sum_univ_three]
    ext i j
    change ∑ k, A i k*A j k = _
    simp only [A,Matrix.one_apply,Fin.sum_univ_three,div_eq_mul_inv]
    generalize (dp d d)⁻¹ = q at *
    rw [ex] at hq
    have key : (4*q*d i*d j)*(q*(d 0*d 0+d 1*d 1+d 2*d 2)) = 4*q*d i*d j := by rw [hq,mul_one]
    fin_cases i <;> fin_cases j <;> simp at key ⊢ <;> linear_combination key
  refine ⟨⟨A,hA⟩,Subtype.ext (funext fun i => ?_)⟩
  have e : (A *ᵥ x.val) i = x.val i - 2/dp d d*d i*dp d x.val := by
    simp only [A,Matrix.mulVec,dotProduct,sub_mul,ite_mul,one_mul,zero_mul,
      Finset.sum_sub_distrib,Finset.sum_ite_eq,Finset.mem_univ,if_true,dp,Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun _ _ => by ring
  have f : dp d d = -2*dp d x.val := by
    simp only [dp,hd,Fin.sum_univ_three] at hx hy ⊢
    linear_combination hy - hx
  change (A *ᵥ x.val) i = _
  rw [e]
  have : 2/dp d d*d i*dp d x.val = -d i := by
    rw [div_mul_eq_mul_div,div_mul_eq_mul_div,div_eq_iff nz]
    linear_combination (d i)*f
  rw [this,hd]
  ring

end
end N11.TangentScore
