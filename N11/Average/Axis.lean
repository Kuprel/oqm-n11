import N11.Average.Circle
import N11.Average.Spin

/-!
# Averaging a Legendre kernel about an axis

Rotate the second direction about the first by a uniform angle. The
average against a third direction factors through the axis. The phase
of the orbit is removed by periodicity.
-/
namespace N11.TangentScore
open GrothendieckThree Filter Topology MeasureTheory Set
noncomputable section

theorem dp_bound (x y : Dir) : dp x.val y.val ∈ Icc (-1:ℝ) 1 := by
  have hx := dp_self x
  have hy := dp_self y
  have a : 0 ≤ ∑ k, (x.val k+y.val k)^2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have b : 0 ≤ ∑ k, (x.val k-y.val k)^2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  simp only [dp,Fin.sum_univ_three] at *
  constructor <;> nlinarith

theorem cross_bound {a b : ℝ} (ha : a ∈ Icc 0 Real.pi) (hb : b ∈ Icc 0 Real.pi) (t : ℝ) :
    cross a b t ∈ Icc (-1:ℝ) 1 := by
  have pos := mul_nonneg (Real.sin_nonneg_of_mem_Icc ha) (Real.sin_nonneg_of_mem_Icc hb)
  have u := Real.cos_le_one (a-b)
  have l := Real.neg_one_le_cos (a+b)
  rw [Real.cos_sub] at u
  rw [Real.cos_add] at l
  have h1 := mul_le_mul_of_nonneg_left (Real.cos_le_one t) pos
  have h2 := mul_le_mul_of_nonneg_left (Real.neg_one_le_cos t) pos
  unfold cross
  constructor <;> linarith

/-- The product formula with cosines as variables. -/
theorem circle_cos (n : ℕ) {u v : ℝ} (hu : u ∈ Icc (-1:ℝ) 1) (hv : v ∈ Icc (-1:ℝ) 1) :
    ∫ t in (0:ℝ)..2*Real.pi, P n (cross (Real.arccos u) (Real.arccos v) t) =
      2*Real.pi*(P n u*P n v) := by
  rw [circle,Real.cos_arccos hu.1 hu.2,Real.cos_arccos hv.1 hv.2]

theorem axis_average (n : ℕ) (x y z : Dir) :
    ∫ t in (0:ℝ)..2*Real.pi, P n (dp (act (spin x t) y).val z.val) =
      2*Real.pi*(P n (dp x.val y.val)*P n (dp x.val z.val)) := by
  have hu := dp_bound x y
  have hv := dp_bound x z
  have g := gramian x y z
  let a := Real.arccos (dp x.val y.val)
  let b := Real.arccos (dp x.val z.val)
  have ca : Real.cos a = dp x.val y.val := Real.cos_arccos hu.1 hu.2
  have cb : Real.cos b = dp x.val z.val := Real.cos_arccos hv.1 hv.2
  have pos : 0 ≤ Real.sin a*Real.sin b :=
    mul_nonneg (Real.sin_nonneg_of_mem_Icc ⟨Real.arccos_nonneg _,Real.arccos_le_pi _⟩)
      (Real.sin_nonneg_of_mem_Icc ⟨Real.arccos_nonneg _,Real.arccos_le_pi _⟩)
  let w : ℂ := ⟨dp y.val z.val-dp x.val y.val*dp x.val z.val,triple x.val y.val z.val⟩
  have nw : ‖w‖ = Real.sin a*Real.sin b := by
    rw [← sq_eq_sq₀ (norm_nonneg _) pos,← Complex.normSq_eq_norm_sq,Complex.normSq_apply,
      mul_pow,Real.sin_sq,Real.sin_sq,ca,cb,← g]
    ring
  have hr : Real.sin a*Real.sin b*Real.cos w.arg =
      dp y.val z.val-dp x.val y.val*dp x.val z.val := nw ▸ Complex.norm_mul_cos_arg w
  have hi : Real.sin a*Real.sin b*Real.sin w.arg = triple x.val y.val z.val :=
    nw ▸ Complex.norm_mul_sin_arg w
  have eq (t : ℝ) : dp (act (spin x t) y).val z.val = cross a b (t-w.arg) := by
    rw [spin_dp,← hr,← hi]
    unfold cross
    rw [Real.cos_sub,ca,cb]
    ring
  simp_rw [eq]
  have per : Function.Periodic (fun t => P n (cross a b t)) (2*Real.pi) := by
    intro t
    simp only [cross,Real.cos_add_two_pi]
  rw [intervalIntegral.integral_comp_sub_right (fun t => P n (cross a b t)) w.arg]
  have h := per.intervalIntegral_add_eq (0-w.arg) 0
  rw [zero_add] at h
  rw [show 2*Real.pi-w.arg = 0-w.arg+2*Real.pi by ring,h,circle,ca,cb]
end
end N11.TangentScore
