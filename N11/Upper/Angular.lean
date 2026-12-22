import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Integrated triangle inequality for the N11 angular estimate

For odd harmonic blocks indexed by n (degree 2n+1), take
D n t = 2 P_{2n+1}(t) - P_{2n+1}(2t²-1).
The sign autocorrelation supplies the pointwise inequality. The Legendre
moments of W(t) = t H(t²) vanish outside a finite set. The transfer below
uses a summable majorant for the entire series, including those degrees.
-/
namespace N11.TriangleEnergy

open MeasureTheory
noncomputable section

theorem sign_triangle {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {a b c : Ω → ℝ}
    (ha : ∀ x, a x = 1 ∨ a x = -1) (hb : ∀ x, b x = 1 ∨ b x = -1)
    (hc : ∀ x, c x = 1 ∨ c x = -1)
    (hab : Integrable (fun x => a x * b x) μ)
    (hbc : Integrable (fun x => b x * c x) μ)
    (hac : Integrable (fun x => a x * c x) μ)
    (same : (∫ x, b x * c x ∂μ) = ∫ x, a x * b x ∂μ) :
    2 * (∫ x, a x * b x ∂μ) - (∫ x, a x * c x ∂μ) ≤ 1 := by
  have h : ∀ x, a x * b x + b x * c x - a x * c x ≤ 1 := by
    intro x
    rcases ha x with h|h <;> rcases hb x with j|j <;> rcases hc x with k|k <;>
      norm_num [h,j,k]
  have hs : Integrable (fun x => a x * b x + b x * c x) μ := hab.add hbc
  have t : (∫ x, a x * b x + b x * c x - a x * c x ∂μ) ≤ ∫ _x, (1:ℝ) ∂μ :=
    integral_mono (hs.sub hac) (integrable_const (1:ℝ)) h
  rw [integral_sub hs hac, integral_add hab hbc, same,
    integral_const, probReal_univ, one_smul] at t
  rw [two_mul]
  exact t

theorem integrated {T : Type*} [MeasurableSpace T] {ν : Measure T}
    {p β : ℕ → ℝ} {W C : T → ℝ} {D : ℕ → T → ℝ} {s : Finset ℕ}
    (mass : HasSum p 1) (hp : ∀ n, 0 ≤ p n)
    (hw : Integrable W ν) (hw0 : ∀ᵐ t ∂ν, 0 ≤ W t)
    (hd : ∀ n, AEStronglyMeasurable (D n) ν)
    (hd3 : ∀ n, ∀ᵐ t ∂ν, |D n t| ≤ 3)
    (series : ∀ᵐ t ∂ν, HasSum (fun n => p n * D n t) (C t))
    (triangle : ∀ᵐ t ∂ν, C t ≤ 1)
    (moments : ∀ n, (∫ t, W t * D n t ∂ν) = if n ∈ s then β n else 0) :
    ∑ n ∈ s, p n * β n ≤ ∫ t, W t ∂ν := by
  let F : ℕ → T → ℝ := fun n t => p n * (W t * D n t)
  have major : ∀ t, HasSum (fun n => p n * (W t * 3)) (W t * 3) := by
    intro t
    simpa using mass.mul_right (W t * 3)
  have hint : Integrable (fun t => ∑' n, p n * (W t * 3)) ν := by
    simp only [fun t => (major t).tsum_eq]
    exact hw.mul_const 3
  have hlim : ∀ᵐ t ∂ν, HasSum (fun n => F n t) (W t * C t) := by
    filter_upwards [series] with t ht
    simpa only [F, mul_left_comm (W t)] using ht.mul_left (W t)
  have hsum := hasSum_integral_of_dominated_convergence (μ := ν) (F := F)
    (f := fun t => W t * C t) (fun n t => p n * (W t * 3))
    (fun n => aestronglyMeasurable_const.mul (hw.aestronglyMeasurable.mul (hd n)))
    (by
      intro n
      filter_upwards [hw0, hd3 n] with t ht h
      simp only [F, Real.norm_eq_abs, abs_mul, abs_of_nonneg (hp n), abs_of_nonneg ht]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h ht) (hp n))
    (Filter.Eventually.of_forall fun t => (major t).summable) hint hlim
  have finite : HasSum (fun n => ∫ t, F n t ∂ν) (∑ n ∈ s, p n * β n) := by
    have eq : (∑ n ∈ s, p n * β n) = ∑ n ∈ s, ∫ t, F n t ∂ν := by
      refine Finset.sum_congr rfl fun n hn => ?_
      simp only [F, integral_const_mul, moments, if_pos hn]
    rw [eq]
    apply hasSum_sum_of_ne_finset_zero
    intro n hn
    simp only [F, integral_const_mul, moments, if_neg hn, mul_zero]
  rw [finite.unique hsum]
  by_cases hi : Integrable (fun t => W t * C t) ν
  · refine integral_mono_ae hi hw ?_
    filter_upwards [hw0, triangle] with t h k
    exact mul_le_of_le_one_right h k
  · rw [integral_undef hi]
    exact integral_nonneg_of_ae hw0

/-- Closing the angular estimate. The two decimal allowances each cover
one part of the Young bound. This statement uses the published estimates
and the rational comparison results as hypotheses. -/
theorem close_score {M a b Y L : ℝ}
    (ha : a ≤ 0.99804508415) (hb : b ≤ 0.001894280410)
    (hY : Y ≤ 0.000023657796) (hL : L ≤ 0.000023657796)
    (score : M ≤ max 0.691279 (a * 0.692350000006 + b*M + Y + L)) :
    M < 0.69235534478 := by
  rcases le_max_iff.mp score with h | h
  · linarith
  by_contra! hm
  have hprod := mul_le_mul_of_nonneg_right hb (show 0 ≤ M by linarith)
  linarith

theorem reciprocal {K : ℝ} (hK : 0 < K) (h : 1 / K < 0.69235534478) :
    1.4443450282 < K := by
  have h' := (div_lt_iff₀ hK).mp h
  linarith

end
end N11.TriangleEnergy

#print axioms N11.TriangleEnergy.sign_triangle
#print axioms N11.TriangleEnergy.integrated
#print axioms N11.TriangleEnergy.close_score
#print axioms N11.TriangleEnergy.reciprocal
