import N11.Wide.Identity
import Mathlib.MeasureTheory.Measure.Prokhorov

/-!
# One local model for all directions

Locality of every finite table gives, by compactness, one probability measure on
sign assignments to all directions at once. This gives existence only. It does not give
a formula, and it does not say that the signs are measurable in the direction.
-/
namespace N11.AllDirections
open GrothendieckThree WernerLocality TangentScore MeasureTheory Set
open scoped BoundedContinuousFunction
noncomputable section

/-- A sign for every direction, on each side. -/
abbrev Signs := (Dir → Bool) × (Dir → Bool)

instance : MeasurableSpace Signs := borel Signs
instance : BorelSpace Signs := ⟨rfl⟩

theorem bit_continuous : Continuous bit := continuous_of_discreteTopology
theorem bit_abs (b : Bool) : |bit b| ≤ 1 := by cases b <;> simp [bit]

def left (x : Dir) : Signs →ᵇ ℝ :=
  BoundedContinuousFunction.mkOfCompact ⟨fun s => bit (s.1 x),
    bit_continuous.comp ((continuous_apply x).comp continuous_fst)⟩
def right (y : Dir) : Signs →ᵇ ℝ :=
  BoundedContinuousFunction.mkOfCompact ⟨fun s => bit (s.2 y),
    bit_continuous.comp ((continuous_apply y).comp continuous_snd)⟩

/-- Measures with the required means and correlation for one pair of directions. -/
def good (r : ℝ) (p : Dir × Dir) : Set (ProbabilityMeasure Signs) :=
  {μ | ∫ s, left p.1 s ∂(μ : Measure Signs) = 0 ∧ ∫ s, right p.2 s ∂(μ : Measure Signs) = 0 ∧
    ∫ s, (left p.1 * right p.2) s ∂(μ : Measure Signs) = -(r * dp p.1.val p.2.val)}

theorem integral_continuous (f : Signs →ᵇ ℝ) :
    Continuous fun μ : ProbabilityMeasure Signs => ∫ s, f s ∂(μ : Measure Signs) :=
  continuous_iff_continuousAt.mpr fun _ =>
    (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp Filter.tendsto_id) f

theorem good_closed (r : ℝ) (p : Dir × Dir) : IsClosed (good r p) :=
  (isClosed_eq (integral_continuous _) continuous_const).inter
    ((isClosed_eq (integral_continuous _) continuous_const).inter
      (isClosed_eq (integral_continuous _) continuous_const))

/-- A finite average of point masses. -/
def atoms {κ : Type*} [Fintype κ] (v : κ → ℝ) (p : κ → Signs) : Measure Signs :=
  ∑ k, ENNReal.ofReal (v k) • Measure.dirac (p k)

theorem atoms_mass {κ : Type*} [Fintype κ] {v : κ → ℝ} (hv : ∀ k, 0 ≤ v k) (ht : ∑ k, v k = 1)
    (p : κ → Signs) : IsProbabilityMeasure (atoms v p) := by
  constructor
  simp only [atoms, Measure.coe_finset_sum, Finset.sum_apply, Measure.smul_apply, measure_univ,
    smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_sum_of_nonneg fun k _ => hv k, ht, ENNReal.ofReal_one]

theorem atoms_integral {κ : Type*} [Fintype κ] {v : κ → ℝ} (hv : ∀ k, 0 ≤ v k)
    (p : κ → Signs) (f : Signs →ᵇ ℝ) : ∫ s, f s ∂(atoms v p) = ∑ k, v k * f (p k) := by
  have hf : StronglyMeasurable (f : Signs → ℝ) := f.continuous.stronglyMeasurable
  rw [atoms, integral_finset_sum_measure fun k _ =>
    ((integrable_dirac' hf (by simp)).smul_measure ENNReal.ofReal_ne_top)]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [integral_smul_measure, integral_dirac' _ _ hf, ENNReal.toReal_ofReal (hv k), smul_eq_mul]

/-- Finitely many pairs of directions can be served by a finite average of point masses. -/
theorem finite_good {r : ℝ} (h : AllLocal r) (T : Finset (Dir × Dir)) :
    ∃ μ : ProbabilityMeasure Signs, ∀ p ∈ T, μ ∈ good r p := by
  classical
  let X := T.image Prod.fst
  let Y := T.image Prod.snd
  obtain ⟨ι,_,w,z,hw,ht,hz,he⟩ := mem_convexHull_iff_exists_fintype.mp
    (h _ _ (fun i => (X.equivFin.symm i).val) (fun j => (Y.equivFin.symm j).val))
  choose q hq using hz
  let A : ι → Dir → Bool := fun i x => if hx : x ∈ X then (q i).1 (X.equivFin ⟨x,hx⟩) else true
  let B : ι → Dir → Bool := fun i y => if hy : y ∈ Y then (q i).2 (Y.equivFin ⟨y,hy⟩) else true
  let v : ι × Bool → ℝ := fun k => w k.1 / 2
  let s : ι × Bool → Signs := fun k =>
    (fun x => if k.2 then A k.1 x else !(A k.1 x), fun y => if k.2 then !(B k.1 y) else B k.1 y)
  have hv : ∀ k, 0 ≤ v k := fun k => div_nonneg (hw _) (by norm_num)
  have hs : ∑ k, v k = 1 := by
    rw [Fintype.sum_prod_type, ← ht]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Fintype.sum_bool]
    simp only [v]
    ring
  refine ⟨⟨atoms v s, atoms_mass hv hs s⟩, fun p hp => ?_⟩
  have hx : p.1 ∈ X := Finset.mem_image_of_mem _ hp
  have hy : p.2 ∈ Y := Finset.mem_image_of_mem _ hp
  have table : ∑ i, w i * (bit (A i p.1) * bit (B i p.2)) = r * dp p.1.val p.2.val := by
    have e := congrFun (congrFun he (X.equivFin ⟨_,hx⟩)) (Y.equivFin ⟨_,hy⟩)
    simp only [← hq, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, vertex, product, dots, Function.comp_apply,
      Equiv.symm_apply_apply] at e
    simpa only [A, B, dif_pos hx, dif_pos hy, dp] using e
  change (∫ t, left p.1 t ∂(atoms v s) = 0) ∧ (∫ t, right p.2 t ∂(atoms v s) = 0) ∧
    ∫ t, (left p.1 * right p.2) t ∂(atoms v s) = -(r * dp p.1.val p.2.val)
  refine ⟨?_, ?_, ?_⟩
  · rw [atoms_integral hv, Fintype.sum_prod_type]
    refine Finset.sum_eq_zero fun i _ => ?_
    cases h : A i p.1 <;> simp [left, s, v, bit, h]
  · rw [atoms_integral hv, Fintype.sum_prod_type]
    refine Finset.sum_eq_zero fun i _ => ?_
    cases h : B i p.2 <;> simp [right, s, v, bit, h]
  · rw [atoms_integral hv, Fintype.sum_prod_type, ← table, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    cases h : A i p.1 <;> cases h' : B i p.2 <;> simp [left, right, s, v, bit, h, h'] <;> ring

/-- One measure serves every pair of directions. -/
theorem all_good {r : ℝ} (h : AllLocal r) : ∃ μ : ProbabilityMeasure Signs, ∀ p, μ ∈ good r p := by
  obtain ⟨μ, -, hμ⟩ := isCompact_univ.inter_iInter_nonempty (good r) (good_closed r) fun T => by
    obtain ⟨μ, hμ⟩ := finite_good h T
    exact ⟨μ, mem_univ _, mem_iInter₂.mpr hμ⟩
  exact ⟨μ, mem_iInter.mp hμ⟩

/-- **One local model for all directions.** One probability space carries a sign for every
direction on each side, with the joint law of the noisy singlet for every pair. -/
theorem one_model {r : ℝ} (h : AllLocal r) : ∃ μ : ProbabilityMeasure Signs,
    ∀ (x y : Dir) (a b : Bool), (μ : Measure Signs).real {s | s.1 x = a ∧ s.2 y = b} =
      (1 - bit a * bit b * (r * dp x.val y.val)) / 4 := by
  obtain ⟨μ, hμ⟩ := all_good h
  refine ⟨μ, fun x y a b => ?_⟩
  obtain ⟨hx, hy, hxy⟩ := hμ (x,y)
  have cl : IsClosed {s : Signs | s.1 x = a ∧ s.2 y = b} :=
    (isClosed_eq ((continuous_apply x).comp continuous_fst) continuous_const).inter
      (isClosed_eq ((continuous_apply y).comp continuous_snd) continuous_const)
  have int (f : Signs →ᵇ ℝ) : Integrable (fun s => f s) (μ : Measure Signs) := f.integrable _
  rw [← integral_indicator_one cl.measurableSet]
  have e : ({s : Signs | s.1 x = a ∧ s.2 y = b}.indicator 1 : Signs → ℝ) = fun s =>
      (1/4 + bit a / 4 * left x s) + (bit b / 4 * right y s + bit a * bit b / 4 * (left x * right y) s) := by
    funext s
    simp only [indicator, mem_ofPred_eq, left, right, BoundedContinuousFunction.mul_apply,
      BoundedContinuousFunction.mkOfCompact_apply, ContinuousMap.coe_mk, Pi.one_apply]
    cases s.1 x <;> cases s.2 y <;> cases a <;> cases b <;> norm_num [bit]
  have h1 : Integrable (fun s => bit a / 4 * left x s) (μ : Measure Signs) := (int _).const_mul _
  have h2 : Integrable (fun s => bit b / 4 * right y s) (μ : Measure Signs) := (int _).const_mul _
  have h3 : Integrable (fun s => bit a * bit b / 4 * (left x * right y) s) (μ : Measure Signs) :=
    (int _).const_mul _
  have h0 : Integrable (fun _ => (1/4:ℝ)) (μ : Measure Signs) := integrable_const _
  have h01 : Integrable (fun s => 1/4 + bit a / 4 * left x s) (μ : Measure Signs) := h0.add h1
  have h23 : Integrable (fun s => bit b / 4 * right y s + bit a * bit b / 4 * (left x * right y) s)
      (μ : Measure Signs) := h2.add h3
  rw [e, integral_add h01 h23, integral_add h0 h1, integral_add h2 h3, integral_const_mul,
    integral_const_mul, integral_const_mul]
  simp only at hx hy hxy
  rw [hx, hy, hxy, integral_const, probReal_univ]
  simp only [smul_eq_mul]
  ring

/-- The same statement with the Born probabilities of the state itself. -/
theorem born_model {r : ℝ} (hr : 0 ≤ r) (h : ProjectorLocal (NoisyBell.state r)) :
    ∃ μ : ProbabilityMeasure Signs, ∀ (x y : Dir) (a b : Bool),
      (μ : Measure Signs).real {s | s.1 x = a ∧ s.2 y = b} =
        born (NoisyBell.state r) (spin ∘ fun _ : Fin 1 => x) (spin ∘ fun _ : Fin 1 => y) 0 0 a b := by
  obtain ⟨μ, hμ⟩ := one_model ((threshold hr).mpr ((projective_threshold hr).mp h))
  refine ⟨μ, fun x y a b => ?_⟩
  rw [hμ, joint]
  rfl

/-- The certified endpoint, for all directions at once, from the four numerical bounds. -/
theorem wide_model (m : Mixture) (odd : ∀ k, TangentScore.Odd (m.right k))
    (wave : m.Index → Prop) [DecidablePred wave] (bounds : WideBounds m wave) :
    ∃ μ : ProbabilityMeasure Signs, ∀ (x y : Dir) (a b : Bool),
      (μ : Measure Signs).real {s | s.1 x = a ∧ s.2 y = b} =
        born (NoisyBell.state wideEndpoint) (spin ∘ fun _ : Fin 1 => x)
          (spin ∘ fun _ : Fin 1 => y) 0 0 a b :=
  born_model (by norm_num [wideEndpoint]) (wide_certificate m odd wave bounds).1

end
end N11.AllDirections

#print axioms N11.AllDirections.all_good
#print axioms N11.AllDirections.one_model
#print axioms N11.AllDirections.born_model
#print axioms N11.AllDirections.wide_model
