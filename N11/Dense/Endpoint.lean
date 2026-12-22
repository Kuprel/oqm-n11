import N11.SignAveraging

/-!
# Dense response certificate for N11 with one equatorial strip

The spherical response identity and two rational bounds are inputs.
The bounds use all 24 decimal places from the integer calculation.
The residual includes both the computed degrees and the corrected tail.
-/
namespace N11.TangentScore
open GrothendieckThree Filter Topology
noncomputable section
open MeasureTheory WernerLocality

def denseEndpoint : ℝ := 691978388760545122496191 / 10^24

theorem dense_improvement :
    691971423797253196237528 / (10:ℝ)^24 < 691978388747396157714813 / 10^24 ∧
    691978388747396157714813 / (10:ℝ)^24 < denseEndpoint := by
  norm_num [denseEndpoint]

theorem dense_reciprocal : 1 / denseEndpoint < (1445131837:ℝ) / 10^9 := by
  norm_num [denseEndpoint]

theorem dense_response {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {L : ℝ} (c : Terms → ℝ)
    (first : 691979399906070189138850 / (10:ℝ)^24 ≤ L)
    (residual : ∑ k, |c k| ≤ (549130094407507887 + 462015430659134772) / (10:ℝ)^24)
    {f g : Dir → Ω → ℝ}
    (mf : ∀ x, Measurable (f x)) (mg : ∀ y, Measurable (g y))
    (hf : ∀ x z, |f x z| ≤ 1) (hg : ∀ y z, |g y z| ≤ 1)
    (identity : ∀ x y : Dir, (∫ z, f x z * g y z ∂μ) =
      L * dp x.val y.val + ∑ k, c k * P (degree k) (dp x.val y.val)) :
    ProjectorLocal (NoisyBell.state denseEndpoint) ∧ denseEndpoint ≤ projectiveVisibility ∧
      K < (1445131837:ℝ)/10^9 := by
  have pos : 0 < denseEndpoint := by norm_num [denseEndpoint]
  have margin : denseEndpoint + ∑ k, |c k| ≤ L := by
    refine (add_le_add le_rfl residual).trans (le_trans ?_ first)
    norm_num [denseEndpoint]
  obtain ⟨locality,lower⟩ := response_bound pos.le c margin mf mg hf hg identity
  refine ⟨locality,lower,lt_of_le_of_lt ?_ dense_reciprocal⟩
  rw [certified.1] at lower
  rw [le_div_iff₀ pos,mul_comm]
  exact (le_div_iff₀ (zero_lt_one.trans_le K_bounds.1)).mp lower
end
end N11.TangentScore

#print axioms N11.TangentScore.dense_improvement
#print axioms N11.TangentScore.dense_reciprocal
#print axioms N11.TangentScore.dense_response
