import N11.Average.Basic
import N11.HarmonicRounding

/-!
# Uniform rotations and the uniform measure on directions

Use the full orthogonal group with its Haar probability measure. The
image of one direction is the unique invariant probability measure on
the sphere. Rotations about a fixed axis sweep out the circles used by
the latitude average.
-/
namespace N11.TangentScore
open GrothendieckThree Filter Topology MeasureTheory Set Matrix
noncomputable section

abbrev Rot := Matrix.orthogonalGroup (Fin 3) ℝ
instance : MeasurableSpace Rot := borel Rot
instance : BorelSpace Rot := ⟨rfl⟩

theorem dp_mulVec (R : Rot) (x y : Vec) : dp (R.val *ᵥ x) (R.val *ᵥ y) = dp x y := by
  change (R.val *ᵥ x) ⬝ᵥ (R.val *ᵥ y) = x ⬝ᵥ y
  have h : R.valᵀ * R.val = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using (Unitary.mem_iff.mp R.property).1
  rw [Matrix.dotProduct_mulVec,Matrix.vecMul_mulVec,h,Matrix.vecMul_one]

def act (R : Rot) (x : Dir) : Dir :=
  ⟨R.val *ᵥ x.val,by simpa only [dp,pow_two] using (dp_mulVec R x.val x.val).trans (dp_self x)⟩

@[simp] theorem act_dp (R : Rot) (x y : Dir) : dp (act R x).val (act R y).val = dp x.val y.val :=
  dp_mulVec R _ _

theorem act_mul (R S : Rot) (x : Dir) : act (R*S) x = act R (act S x) :=
  Subtype.ext (by change (R.val*S.val) *ᵥ x.val = R.val *ᵥ (S.val *ᵥ x.val); rw [Matrix.mulVec_mulVec])

theorem act_one (x : Dir) : act 1 x = x := Subtype.ext (by
  change (1 : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ x.val = x.val; rw [Matrix.one_mulVec])

theorem act_inv (R : Rot) (x : Dir) : act R (act R⁻¹ x) = x := by
  rw [← act_mul,mul_inv_cancel,act_one]

theorem dp_act (R : Rot) (x y : Dir) : dp (act R x).val y.val = dp x.val (act R⁻¹ y).val := by
  conv_lhs => rw [← act_inv R y]
  exact act_dp R _ _

theorem act_cont : Continuous fun p : Rot × Dir => act p.1 p.2 := by
  refine Continuous.subtype_mk ?_ _
  exact (continuous_subtype_val.comp continuous_fst).matrix_mulVec
    (continuous_subtype_val.comp continuous_snd)

instance : CompactSpace Rot := by
  apply isCompact_iff_compactSpace.mp
  have c : IsCompact {A : Matrix (Fin 3) (Fin 3) ℝ | ∀ i, A i ∈ {v : Fin 3 → ℝ | ∀ j, v j ∈ Icc (-1:ℝ) 1}} :=
    isCompact_pi_infinite fun _ => isCompact_pi_infinite fun _ => isCompact_Icc
  refine c.of_isClosed_subset isClosed_unitary ?_
  intro A hA i j
  exact abs_le.mp (by simpa using entry_norm_bound_of_unitary (𝕜:=ℝ) hA i j)

/-- Haar probability measure on the orthogonal group. -/
def spinMeasure : Measure Rot := Measure.haarMeasure ⊤
instance : spinMeasure.IsHaarMeasure := by unfold spinMeasure; infer_instance
instance : IsProbabilityMeasure spinMeasure := ⟨by
  unfold spinMeasure
  exact Measure.haarMeasure_self (K₀:=(⊤ : TopologicalSpace.PositiveCompacts Rot))⟩

instance : spinMeasure.IsMulRightInvariant := by
  constructor
  intro S
  have : IsProbabilityMeasure (Measure.map (fun R => R*S) spinMeasure) :=
    Measure.isProbabilityMeasure_map (measurable_mul_const S).aemeasurable
  exact Measure.isHaarMeasure_eq_of_isProbabilityMeasure _ _

end
end N11.TangentScore
