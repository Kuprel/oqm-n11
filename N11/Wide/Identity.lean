import N11.Average.Signs
import N11.Wide.Endpoint

/-!
# The endpoint without an assumed integral identity

The averaged local model is constructed from the finite mixture itself.
Only four numerical bounds on its explicit coefficients remain. Degrees
through 2047 are combined first. Above that the two groups of pairs are
bounded separately, as in the integer verifier.
-/
namespace N11.TangentScore
open GrothendieckThree MeasureTheory WernerLocality
noncomputable section

/-- Any mixture of odd bounded pairs with a coefficient margin is a local model. -/
theorem mixture_bound {r : ℝ} (hr : 0 ≤ r) (m : Mixture) (odd : ∀ k, Odd (m.right k))
    (b : ℕ → ℝ) (hb : mass 4000 b ≠ 0)
    (margin : r + ∑ k : Terms, |m.coeff 4000 b (degree k)| ≤ m.coeff 4000 b 1) :
    ProjectorLocal (NoisyBell.state r) ∧ r ≤ projectiveVisibility := by
  obtain ⟨Ω,_,μ,F,G,_,mF,mG,bF,bG,h⟩ := m.identity 4000 b hb
  exact response_bound (μ:=μ) hr (fun k => m.coeff 4000 b (degree k)) margin mF mG bF bG
    fun x y => (h x y).trans (m.terms odd b _)

/-- The rotation sequence of the certificate, with D = 8003. -/
def rotationWeight (k : ℕ) : ℝ :=
  ((2*k+1)*(8003-(2*k+1)))*(2*8003^2+3*((2*k+1)*(8003-(2*k+1))))

theorem rotation_mass : mass 4000 rotationWeight ≠ 0 := by
  have h := Finset.single_le_sum (f:=fun k => rotationWeight k^2)
    (fun k _ => sq_nonneg _) (Finset.mem_range.mpr (show 0 < 4000+1 by norm_num))
  have p : 0 < rotationWeight 0^2 := by norm_num [rotationWeight]
  exact (p.trans_le h).ne'

/-- Contribution of a subfamily to the degree-n coefficient. -/
def Mixture.part (m : Mixture) (s : m.Index → Prop) [inst : DecidablePred s] (n : ℕ) : ℝ :=
  filt 4000 rotationWeight n*∑ k, if s k then
    m.weight k*(mode n (m.left k) (m.right k)*P n (m.height k)) else 0

theorem Mixture.part_add (m : Mixture) (s : m.Index → Prop) [DecidablePred s] (n : ℕ) :
    m.coeff 4000 rotationWeight n = m.part s n + m.part (fun k => ¬ s k) n := by
  unfold Mixture.coeff Mixture.part
  rw [← mul_add,← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  by_cases h : s k <;> simp [h]

/-- The four inequalities checked by the integer programs, in units of 10⁻²⁴.
They concern explicit finite sums of double integrals over the sphere. -/
structure WideBounds (m : Mixture) (wave : m.Index → Prop) [DecidablePred wave] : Prop where
  first : 691982744177232773758566 / (10:ℝ)^24 ≤ m.coeff 4000 rotationWeight 1
  low : ∑ k : Terms, (if degree k ≤ 2047 then |m.coeff 4000 rotationWeight (degree k)| else 0) ≤
    1330707253466806737 / (10:ℝ)^24
  ordinary : ∑ k : Terms,
    (if degree k ≤ 2047 then 0 else |m.part (fun i => ¬ wave i) (degree k)|) ≤
      43349225854936278 / (10:ℝ)^24
  waves : ∑ k : Terms, (if degree k ≤ 2047 then 0 else |m.part wave (degree k)|) ≤
    12755659957755943 / (10:ℝ)^24

/-- The computer-assisted endpoint. The integral identity is no longer a hypothesis. -/
theorem wide_certificate (m : Mixture) (odd : ∀ k, Odd (m.right k))
    (wave : m.Index → Prop) [DecidablePred wave] (bounds : WideBounds m wave) :
    ProjectorLocal (NoisyBell.state wideEndpoint) ∧ wideEndpoint ≤ projectiveVisibility ∧
      K < (1445125638:ℝ)/10^9 := by
  obtain ⟨Ω,_,μ,F,G,_,mF,mG,bF,bG,h⟩ := m.identity 4000 rotationWeight rotation_mass
  refine wide_response (μ:=μ) (L:=m.coeff 4000 rotationWeight 1)
    (fun k => m.coeff 4000 rotationWeight (degree k))
    (fun k => if degree k ≤ 2047 then m.coeff 4000 rotationWeight (degree k) else 0)
    (fun k => if degree k ≤ 2047 then 0 else m.part (fun i => ¬ wave i) (degree k))
    (fun k => if degree k ≤ 2047 then 0 else m.part wave (degree k))
    bounds.first (fun k => ?_) ?_ ?_ ?_ mF mG bF bG fun x y => (h x y).trans (m.terms odd _ _)
  · by_cases c : degree k ≤ 2047
    · simp [c]
    · simp only [c,if_false,zero_add]
      rw [m.part_add wave,add_comm]
  · simpa only [apply_ite abs,abs_zero] using bounds.low
  · simpa only [apply_ite abs,abs_zero] using bounds.ordinary
  · simpa only [apply_ite abs,abs_zero] using bounds.waves

/-- The same conclusion for mixtures of sector and band signs, which are always odd. -/
theorem sign_certificate {ι : Type} [Fintype ι] (weight height : ι → ℝ) (left right : ι → SignData)
    (nonneg : ∀ k, 0 ≤ weight k) (total : ∑ k, weight k = 1)
    (mem : ∀ k, height k ∈ Set.Icc (-1:ℝ) 1)
    (wave : (signMixture weight height left right nonneg total mem).Index → Prop)
    [DecidablePred wave] (bounds : WideBounds _ wave) :
    ProjectorLocal (NoisyBell.state wideEndpoint) ∧ wideEndpoint ≤ projectiveVisibility ∧
      K < (1445125638:ℝ)/10^9 :=
  wide_certificate _ (fun k => (right k).odd) wave bounds
end
end N11.TangentScore

#print axioms N11.TangentScore.Mixture.identity
#print axioms N11.TangentScore.mixture_bound
#print axioms N11.TangentScore.wide_certificate
#print axioms N11.TangentScore.sign_certificate
#print axioms N11.TangentScore.surface_unique
