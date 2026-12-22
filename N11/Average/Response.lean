import N11.Average.Kernel

/-!
# Local responses with a prescribed Legendre expansion

Mix finitely many pairs of odd bounded responses. Each pair has its own
latitude. Rotate one side by the squared-character density, then rotate
both sides together. The averaged product is a finite Legendre sum whose
coefficients are explicit double integrals over the sphere.
-/
namespace N11.TangentScore
open GrothendieckThree Filter Topology MeasureTheory Set
noncomputable section

/-- Finite mixture of response pairs with their latitude cosines. -/
structure Mixture where
  Index : Type
  [fin : Fintype Index]
  weight : Index → ℝ
  height : Index → ℝ
  left : Index → Dir → ℝ
  right : Index → Dir → ℝ
  weight_nonneg : ∀ k, 0 ≤ weight k
  weight_sum : ∑ k, weight k = 1
  height_mem : ∀ k, height k ∈ Icc (-1:ℝ) 1
  left_measurable : ∀ k, Measurable (left k)
  right_measurable : ∀ k, Measurable (right k)
  left_bound : ∀ k x, |left k x| ≤ 1
  right_bound : ∀ k x, |right k x| ≤ 1

attribute [instance] Mixture.fin

/-- Degree-n coefficient of the averaged product. -/
def Mixture.coeff (m : Mixture) (M : ℕ) (b : ℕ → ℝ) (n : ℕ) : ℝ :=
  filt M b n*∑ k, m.weight k*(mode n (m.left k) (m.right k)*P n (m.height k))

/-- Shared randomness selects a pair, then a common rotation. -/
def Mixture.law (m : Mixture) : @Measure (m.Index × Rot) (@Prod.instMeasurableSpace _ _ ⊤ _) :=
  letI : MeasurableSpace m.Index := ⊤
  (∑ k, ENNReal.ofReal (m.weight k) • Measure.dirac k).prod spinMeasure

/-- The integral identity for an arbitrary finite mixture. -/
theorem Mixture.identity (m : Mixture) (M : ℕ) (b : ℕ → ℝ) (hb : mass M b ≠ 0) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω) (F G : Dir → Ω → ℝ),
      IsProbabilityMeasure μ ∧ (∀ x, Measurable (F x)) ∧ (∀ y, Measurable (G y)) ∧
      (∀ x z, |F x z| ≤ 1) ∧ (∀ y z, |G y z| ≤ 1) ∧
      ∀ x y : Dir, ∫ z, F x z*G y z ∂μ =
        ∑ n ∈ Finset.range (2*M+1), m.coeff M b n*P n (dp x.val y.val) := by
  letI : MeasurableSpace m.Index := ⊤
  let h := fun (k : m.Index) (n : ℕ) => filt M b n*P n (m.height k)
  let ν : Measure m.Index := ∑ k, ENNReal.ofReal (m.weight k) • Measure.dirac k
  have hν : IsProbabilityMeasure ν := ⟨by
    simp only [ν,Measure.coe_finsetSum,Finset.sum_apply,Measure.smul_apply,measure_univ,
      smul_eq_mul,mul_one]
    rw [← ENNReal.ofReal_sum_of_nonneg fun k _ => m.weight_nonneg k,m.weight_sum,
      ENNReal.ofReal_one]⟩
  let F := fun (x : Dir) (z : m.Index × Rot) => m.left z.1 (act z.2 x)
  let G := fun (y : Dir) (z : m.Index × Rot) => blur (h z.1) (2*M+1) (m.right z.1) (act z.2 y)
  have mF (x : Dir) : Measurable (F x) :=
    measurable_from_prod_countable_right fun k => (m.left_measurable k).comp (act_measurable x)
  have mG (y : Dir) : Measurable (G y) :=
    measurable_from_prod_countable_right fun k =>
      (blur_measurable (h k) (2*M+1) (m.right_measurable k) (m.right_bound k)).comp (act_measurable y)
  have bF (x : Dir) (z) : |F x z| ≤ 1 := m.left_bound _ _
  have bG (y : Dir) (z) : |G y z| ≤ 1 :=
    blur_bound (by omega) (by simp [h,filt_zero M b hb])
      (latitude_nonneg M b (m.height_mem _)) (m.right_bound _) _
  refine ⟨m.Index × Rot,inferInstance,ν.prod spinMeasure,F,G,inferInstance,mF,mG,bF,bG,?_⟩
  intro x y
  have i : Integrable (fun z => F x z*G y z) (ν.prod spinMeasure) :=
    bounded_integrable (C:=1) ((mF x).mul (mG y)) fun z => by
      rw [abs_mul]
      exact mul_le_one₀ (bF x z) (abs_nonneg _) (bG y z)
  rw [integral_prod _ i]
  have inner (k : m.Index) : ∫ R, F x (k,R)*G y (k,R) ∂spinMeasure =
      ∑ n ∈ Finset.range (2*M+1), h k n*mode n (m.left k) (m.right k)*P n (dp x.val y.val) :=
    blur_pair (h k) (2*M+1) (m.left_measurable k) (m.right_measurable k) (m.left_bound k)
      (m.right_bound k) x y
  simp_rw [inner]
  rw [integral_finsetSum_measure fun k _ => (integrable_dirac (by simp)).smul_measure
    ENNReal.ofReal_ne_top]
  simp_rw [integral_smul_measure,integral_dirac,ENNReal.toReal_ofReal (m.weight_nonneg _),
    smul_eq_mul,Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun n _ => ?_
  unfold Mixture.coeff
  rw [Finset.mul_sum,Finset.sum_mul]
  exact Finset.sum_congr rfl fun k _ => by simp only [h]; ring

/-- The antipode, as an orthogonal transformation. -/
def flip : Rot := -1

theorem flip_dp (x y : Dir) : dp x.val (act flip y).val = -dp x.val y.val := by
  have e : (act flip y).val = -y.val := by
    change (-1 : Matrix (Fin 3) (Fin 3) ℝ).mulVec y.val = _
    rw [Matrix.neg_mulVec,Matrix.one_mulVec]
  rw [e]
  simp [dp]

theorem P_neg (n : ℕ) (t : ℝ) : P n (-t) = (-1)^n*P n t ∧ Q n (-t) = -((-1)^n*Q n t) := by
  induction n with
  | zero => simp [P,Q,jet]
  | succ n ih =>
    rw [nextP,nextP,nextQ,nextQ,ih.1,ih.2,pow_succ]
    constructor <;> ring

def Odd (f : Dir → ℝ) := ∀ x, f (act flip x) = -f x

/-- Even degrees vanish for odd responses. -/
theorem mode_even {f g : Dir → ℝ} (mg : Measurable g) (hg : Odd g) {n : ℕ} (hn : Even n) :
    mode n f g = 0 := by
  have z (v : Dir) : project n g v = 0 := by
    have ma : Measurable (act flip) := (act_cont.comp (Continuous.prodMk_right flip)).measurable
    have mk : Measurable fun w : Dir => g w*P n (dp v.val w.val) :=
      mg.mul ((contP n).comp (dp_cont.comp (Continuous.prodMk_right v))).measurable
    have e : project n g v = -project n g v := by
      conv_lhs => unfold project; rw [← invariant flip]
      rw [integral_map ma.aemeasurable mk.aestronglyMeasurable]
      unfold project
      rw [← integral_neg]
      refine integral_congr_ae (ae_of_all _ fun w => ?_)
      simp only
      rw [hg,flip_dp,(P_neg n _).1,hn.neg_one_pow]
      ring
    linarith
  rw [mode_project]
  simp [z]

theorem odd_sum (a : ℕ → ℝ) (h : ∀ n, a (2*n) = 0) (M : ℕ) :
    ∑ n ∈ Finset.range (2*M+1), a n = ∑ n ∈ Finset.range M, a (2*n+1) := by
  induction M with
  | zero => simpa using h 0
  | succ M ih =>
    rw [show 2*(M+1)+1 = 2*M+1+1+1 by ring,Finset.sum_range_succ,Finset.sum_range_succ,ih,
      Finset.sum_range_succ,show 2*M+1+1 = 2*(M+1) by ring,h,add_zero]

theorem odd_split (a : ℕ → ℝ) (h : ∀ n, a (2*n) = 0) (N : ℕ) :
    ∑ n ∈ Finset.range (2*(N+1)+1), a n = a 1 + ∑ k : Fin N, a (2*k.val+3) := by
  rw [odd_sum a h,Finset.sum_range_succ',add_comm,Finset.sum_range]
  rfl

theorem Mixture.coeff_even (m : Mixture) (odd : ∀ k, Odd (m.right k)) (M : ℕ) (b : ℕ → ℝ)
    (n : ℕ) : m.coeff M b (2*n) = 0 := by
  unfold Mixture.coeff
  simp [mode_even (m.right_measurable _) (odd _) (even_two_mul n)]

/-- The exact hypothesis of the endpoint theorem, now proved. -/
theorem Mixture.terms (m : Mixture) (odd : ∀ k, Odd (m.right k)) (b : ℕ → ℝ) (s : ℝ) :
    ∑ n ∈ Finset.range (2*4000+1), m.coeff 4000 b n*P n s =
      m.coeff 4000 b 1*s + ∑ k : Terms, m.coeff 4000 b (degree k)*P (degree k) s := by
  have h := odd_split (fun n => m.coeff 4000 b n*P n s)
    (fun n => by simp only [m.coeff_even odd,zero_mul]) 3999
  simp only [linearP] at h
  exact h
end
end N11.TangentScore
