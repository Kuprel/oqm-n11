import N11.Average.Carry

/-!
# The uniform measure on directions

The image of any direction under a uniform rotation has the same law.
It is invariant under every orthogonal matrix.
-/
namespace N11.TangentScore
open GrothendieckThree Filter Topology MeasureTheory Set Matrix
noncomputable section

def base : Dir := ⟨![0,0,1],by simp [Fin.sum_univ_succ]⟩

/-- Uniform probability on directions. -/
def surface : Measure Dir := spinMeasure.map fun R => act R base

theorem act_measurable (x : Dir) : Measurable fun R => act R x :=
  (act_cont.comp (by fun_prop : Continuous fun R : Rot => (R,x))).measurable

instance : IsProbabilityMeasure surface :=
  Measure.isProbabilityMeasure_map (act_measurable base).aemeasurable

theorem law (x : Dir) : spinMeasure.map (fun R => act R x) = surface := by
  obtain ⟨S,hS⟩ := carry base x
  have h := map_mul_right_eq_self spinMeasure S
  unfold surface
  conv_rhs => rw [← h]
  rw [Measure.map_map (act_measurable base) (measurable_mul_const S)]
  congr 1
  funext R
  change _ = act (R*S) base
  rw [act_mul,hS]

theorem invariant (S : Rot) : surface.map (act S) = surface := by
  have ms : Measurable (act S) :=
    (act_cont.comp (by fun_prop : Continuous fun x : Dir => (S,x))).measurable
  unfold surface
  rw [Measure.map_map ms (act_measurable base)]
  have h := map_mul_left_eq_self spinMeasure S
  conv_rhs => rw [← h]
  rw [Measure.map_map (act_measurable base) (measurable_const_mul S)]
  congr 1
  funext R
  exact (act_mul S R base).symm

/-- It is the only invariant probability measure, hence normalized area. -/
theorem surface_unique (ν : Measure Dir) [IsProbabilityMeasure ν]
    (h : ∀ S : Rot, ν.map (act S) = ν) : ν = surface := by
  ext A hA
  have m : MeasurableSet ((fun p : Rot × Dir => act p.1 p.2) ⁻¹' A) := act_cont.measurable hA
  have ms (S : Rot) : Measurable (act S) :=
    (act_cont.comp (by fun_prop : Continuous fun x : Dir => (S,x))).measurable
  have a : (spinMeasure.prod ν) ((fun p : Rot × Dir => act p.1 p.2) ⁻¹' A) = ν A := by
    rw [Measure.prod_apply m]
    have e (R : Rot) : ν (Prod.mk R ⁻¹' ((fun p : Rot × Dir => act p.1 p.2) ⁻¹' A)) = ν A := by
      conv_rhs => rw [← h R,Measure.map_apply (ms R) hA]
      rfl
    simp_rw [e]
    simp
  have b : (spinMeasure.prod ν) ((fun p : Rot × Dir => act p.1 p.2) ⁻¹' A) = surface A := by
    rw [Measure.prod_apply_symm m]
    have e (x : Dir) : spinMeasure ((fun R => (R,x)) ⁻¹'
        ((fun p : Rot × Dir => act p.1 p.2) ⁻¹' A)) = surface A := by
      conv_rhs => rw [← law x,Measure.map_apply (act_measurable x) hA]
      rfl
    simp_rw [e]
    simp
  exact a.symm.trans b
end
end N11.TangentScore
