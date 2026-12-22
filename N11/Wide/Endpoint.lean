import N11.SignAveraging

/-!
# Degree 2047 and the alternating zonal responses

The ordinary signs are projected through degree 2047. The alternating
group contributes at all odd degrees through 7999. Split the residual
into its low part and two high parts. The integral identity and the
four coefficient estimates are the inputs from outside this file.
-/

namespace N11.TangentScore
open GrothendieckThree MeasureTheory WernerLocality
noncomputable section

def wideEndpoint : ℝ := 691981357365093494259608 / 10^24

theorem wide_improvement :
    691978388760545122496191 / (10:ℝ)^24 < 691981348868062473544329 / 10^24 ∧
    691981348868062473544329 / (10:ℝ)^24 < wideEndpoint := by
  norm_num [wideEndpoint]

theorem wide_reciprocal : 1 / wideEndpoint < (1445125638:ℝ) / 10^9 := by
  norm_num [wideEndpoint]

theorem three_parts {ι : Type*} [Fintype ι] {c x y z : ι → ℝ} {a b d : ℝ}
    (parts : ∀ i, c i = x i + y i + z i)
    (hx : ∑ i, |x i| ≤ a) (hy : ∑ i, |y i| ≤ b) (hz : ∑ i, |z i| ≤ d) :
    ∑ i, |c i| ≤ a + b + d := by
  calc
    _ ≤ ∑ i, (|x i| + |y i| + |z i|) := by
      refine Finset.sum_le_sum fun i _ => ?_
      rw [parts]
      exact (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
    _ ≤ _ := by
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
      exact add_le_add (add_le_add hx hy) hz

theorem wide_response {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {L : ℝ} (c x y z : Terms → ℝ)
    (first : 691982744177232773758566 / (10:ℝ)^24 ≤ L)
    (parts : ∀ i, c i = x i + y i + z i)
    (low : ∑ i, |x i| ≤ 1330707253466806737 / (10:ℝ)^24)
    (ordinary : ∑ i, |y i| ≤ 43349225854936278 / (10:ℝ)^24)
    (waves : ∑ i, |z i| ≤ 12755659957755943 / (10:ℝ)^24)
    {f g : Dir → Ω → ℝ}
    (mf : ∀ u, Measurable (f u)) (mg : ∀ v, Measurable (g v))
    (hf : ∀ u t, |f u t| ≤ 1) (hg : ∀ v t, |g v t| ≤ 1)
    (identity : ∀ u v : Dir, (∫ t, f u t * g v t ∂μ) =
      L * dp u.val v.val + ∑ i, c i * P (degree i) (dp u.val v.val)) :
    ProjectorLocal (NoisyBell.state wideEndpoint) ∧ wideEndpoint ≤ projectiveVisibility ∧
      K < (1445125638:ℝ)/10^9 := by
  have pos : 0 < wideEndpoint := by norm_num [wideEndpoint]
  have margin : wideEndpoint + ∑ i, |c i| ≤ L := by
    refine (add_le_add le_rfl (three_parts parts low ordinary waves)).trans (le_trans ?_ first)
    norm_num [wideEndpoint]
  obtain ⟨locality,lower⟩ := response_bound pos.le c margin mf mg hf hg identity
  refine ⟨locality,lower,lt_of_le_of_lt ?_ wide_reciprocal⟩
  rw [certified.1] at lower
  rw [le_div_iff₀ pos,mul_comm]
  exact (le_div_iff₀ (zero_lt_one.trans_le K_bounds.1)).mp lower

end
end N11.TangentScore

#print axioms N11.TangentScore.wide_improvement
#print axioms N11.TangentScore.wide_reciprocal
#print axioms N11.TangentScore.three_parts
#print axioms N11.TangentScore.wide_response
