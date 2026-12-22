import Mathlib

/-!
# A bound for all probability laws on fixed responses

The pointwise check and the projection products are external inputs.
The first lemma applies to either sign of an angular score. The last
lemma permits an arbitrary probability space for the pair and latitude.
-/

namespace N11.FixedResponses
noncomputable section
open MeasureTheory Set

theorem interpolate {f g h : ℝ → ℝ} {K a b x : ℝ} (hK : 0 ≤ K)
    (df : ∀ t, HasDerivAt f (g t) t) (dg : ∀ t, HasDerivAt g (h t) t)
    (curvature : ∀ t ∈ Icc a b, -K ≤ h t) (hx : x ∈ Icc a b) :
    f x ≤ max (f a) (f b) + K*(b-a)^2/8 := by
  let u (t : ℝ) := f t + K/2*((t-a)*(t-b))
  let v (t : ℝ) := g t + K/2*((t-b)+(t-a))
  have du (t : ℝ) : HasDerivAt u (v t) t := by
    have d := (df t).add
      ((((hasDerivAt_id' t).sub_const a).mul ((hasDerivAt_id' t).sub_const b)).const_mul (K/2))
    simp only [one_mul, mul_one] at d
    exact d
  have dv (t : ℝ) : HasDerivAt v (h t + K) t := by
    have d := (dg t).add
      ((((hasDerivAt_id' t).sub_const b).add ((hasDerivAt_id' t).sub_const a)).const_mul (K/2))
    rw [show K/2 * (1+1) = K by ring] at d
    exact d
  have cv : ConvexOn ℝ (Icc a b) u := by
    apply convexOn_of_hasDerivWithinAt2_nonneg (convex_Icc a b)
      (f' := v) (f'' := fun t => h t + K)
    · exact (continuous_iff_continuousAt.mpr fun t => (du t).continuousAt).continuousOn
    · exact fun t _ => (du t).hasDerivWithinAt
    · exact fun t _ => (dv t).hasDerivWithinAt
    · exact fun t ht => by linarith [curvature t (interior_subset ht)]
  have ab := hx.1.trans hx.2
  have hu := cv.le_max_of_mem_Icc (left_mem_Icc.mpr ab) (right_mem_Icc.mpr ab) hx
  simp only [u, sub_self, zero_mul, mul_zero, add_zero] at hu
  linarith [mul_nonneg hK (sq_nonneg (2*x-a-b))]

theorem expected_lt {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {s : Ω → ℝ} {U : ℝ} (hs : Integrable s μ)
    (bound : ∀ z, s z < U) : (∫ z, s z ∂μ) < U := by
  have hc : Integrable (fun _ : Ω => U) μ := integrable_const U
  have le : s ≤ᵐ[μ] fun _ => U := Filter.Eventually.of_forall fun z => (bound z).le
  have lt : (∫ z, s z ∂μ) < ∫ _ : Ω, U ∂μ := by
    refine lt_of_le_of_ne (integral_mono_ae hs hc le) ?_
    intro eq
    obtain ⟨z, hz⟩ := ((integral_eq_iff_of_ae_le hs hc le).mp eq).exists
    exact (bound z).ne hz
  simpa using lt

/-- Each draw z gives the leading term f and finitely many higher terms g.
R may include the absolute values of further coefficients as well. -/
theorem margin {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    [Fintype ι] {f : Ω → ℝ} {g : ι → Ω → ℝ} {d : ι → ℝ} {R U : ℝ}
    (hf : Integrable f μ) (hg : ∀ k, Integrable (g k) μ)
    (hd : ∀ k, |d k| ≤ 1) (cost : ∑ k, |∫ z, g k z ∂μ| ≤ R)
    (bound : ∀ z, f z + ∑ k, d k * g k z < U) :
    (∫ z, f z ∂μ) - R < U := by
  have hi : ∀ k ∈ (Finset.univ : Finset ι),
      Integrable (fun z => d k * g k z) μ := fun k _ => (hg k).const_mul (d k)
  have hs := integrable_finsetSum _ hi
  have lt := expected_lt (hf.add hs) bound
  simp only [Pi.add_apply, integral_add hf hs, integral_finsetSum _ hi, integral_const_mul] at lt
  have lower : ∑ k, -|∫ z, g k z ∂μ| ≤ ∑ k, d k * ∫ z, g k z ∂μ := by
    refine Finset.sum_le_sum fun k _ => ?_
    apply (abs_le.mp ?_).1
    rw [abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg _) (hd k)
  rw [Finset.sum_neg_distrib] at lower
  linarith

end
end N11.FixedResponses

#print axioms N11.FixedResponses.interpolate
#print axioms N11.FixedResponses.expected_lt
#print axioms N11.FixedResponses.margin
