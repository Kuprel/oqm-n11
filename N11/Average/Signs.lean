import N11.Average.Response

/-!
# The two families of signs used in the certificates

A sector sign compares the height with a threshold depending on the
nearest of 2N longitude centers. Opposite centers have opposite
thresholds. A band sign reverses at a finite list of latitudes. Both
vanish on their boundaries, which makes them exactly odd.
-/
namespace N11.TangentScore
open GrothendieckThree MeasureTheory Set
noncomputable section

theorem sign_measurable : Measurable Real.sign := by
  unfold Real.sign
  exact Measurable.ite measurableSet_Iio measurable_const
    (Measurable.ite measurableSet_Ioi measurable_const measurable_const)

theorem sign_bound (r : ℝ) : |Real.sign r| ≤ 1 := by
  rcases Real.sign_apply_eq r with h | h | h <;> simp [h]

/-- Extend N thresholds to all integers with period 2N and opposite signs across N. -/
def extend (N : ℕ) (h : ℤ → ℝ) (j : ℤ) : ℝ :=
  if j % (2*N) < N then h (j % (2*N)) else -h (j % (2*N) - N)

theorem extend_opposite {N : ℕ} (hN : 0 < N) (h : ℤ → ℝ) (j k : ℤ) :
    extend N h (j+(N+2*N*k)) = -extend N h j := by
  have e : (j+(N+2*N*k)) % (2*N) = (j+N) % (2*N) := by
    rw [← add_assoc,Int.add_mul_emod_self_left]
  have p : (0:ℤ) < 2*N := by omega
  have l := Int.emod_nonneg j p.ne'
  have u := Int.emod_lt_of_pos j p
  have f : (j+N) % (2*N) = if j % (2*N) < N then j % (2*N) + N else j % (2*N) - N := by
    rw [Int.add_emod]
    have hn : (N:ℤ) % (2*N) = N := Int.emod_eq_of_lt (by omega) (by omega)
    rw [hn]
    split_ifs with c
    · exact Int.emod_eq_of_lt (by omega) (by omega)
    · rw [← Int.sub_emod_right]
      rw [show j % (2*N) + N - 2*N = j % (2*N) - N by ring]
      exact Int.emod_eq_of_lt (by omega) (by omega)
  unfold extend
  rw [e,f]
  by_cases c : j % (2*N) < N
  · simp only [c,if_true]
    rw [if_neg (by omega)]
    congr 2
    ring
  · simp only [c,if_false,neg_neg]
    rw [if_pos (by omega)]

def longitude (x : Dir) : ℝ := (⟨x.val 0,x.val 1⟩ : ℂ).arg

theorem longitude_measurable : Measurable longitude := by
  have h : Measurable fun x : Dir => (⟨x.val 0,x.val 1⟩ : ℂ) := by
    have coe : Measurable fun x : Dir => (x.val : Vec) := measurable_subtype_coe
    exact Complex.measurableEquivRealProd.symm.measurable.comp
      (((measurable_pi_apply 0).comp coe).prodMk ((measurable_pi_apply 1).comp coe))
  exact Complex.measurable_arg.comp h

/-- Sign with 2N longitude sectors centered at πj/N. -/
def sector (N : ℕ) (h : ℤ → ℝ) (x : Dir) : ℝ :=
  Real.sign (x.val 2 - extend N h (round (longitude x*N/Real.pi)))

theorem flip_val (x : Dir) (i : Fin 3) : (act flip x).val i = -x.val i := by
  change ((-1 : Matrix (Fin 3) (Fin 3) ℝ).mulVec x.val) i = _
  rw [Matrix.neg_mulVec,Matrix.one_mulVec]
  rfl

theorem sector_measurable (N : ℕ) (h : ℤ → ℝ) : Measurable (sector N h) := by
  have r : Measurable fun x => round (longitude x*N/Real.pi) :=
    by
      simp only [round_eq]
      exact Int.measurable_floor.comp
        (((longitude_measurable.mul_const _).div_const _).add_const _)
  have e : Measurable (extend N h) := measurable_from_top
  have z : Measurable fun x : Dir => x.val 2 := (measurable_pi_apply 2).comp measurable_subtype_coe
  exact sign_measurable.comp (z.sub (e.comp r))

theorem extend_small {N : ℕ} {h : ℤ → ℝ} (hh : ∀ j, |h j| < 1) (j : ℤ) : |extend N h j| < 1 := by
  unfold extend
  split_ifs
  · exact hh _
  · rw [abs_neg]; exact hh _

theorem sector_odd {N : ℕ} (hN : 0 < N) {h : ℤ → ℝ} (hh : ∀ j, |h j| < 1) :
    Odd (sector N h) := by
  intro x
  unfold sector
  by_cases p : (⟨x.val 0,x.val 1⟩ : ℂ) = 0
  · have p0 : x.val 0 = 0 := congrArg Complex.re p
    have p1 : x.val 1 = 0 := congrArg Complex.im p
    have s := dp_self x
    simp only [dp,Fin.sum_univ_three,p0,p1,mul_zero,zero_add] at s
    have big (j : ℤ) : (extend N h j) < 1 ∧ -1 < extend N h j :=
      ⟨(abs_lt.mp (extend_small hh j)).2,(abs_lt.mp (extend_small hh j)).1⟩
    rw [flip_val]
    rcases mul_self_eq_one_iff.mp s with c | c
    · rw [c,Real.sign_of_neg (by linarith [(big (round (longitude (act flip x)*N/Real.pi))).2]),
        Real.sign_of_pos (by linarith [(big (round (longitude x*N/Real.pi))).1])]
    · rw [c,Real.sign_of_pos (by linarith [(big (round (longitude (act flip x)*N/Real.pi))).1]),
        Real.sign_of_neg (by linarith [(big (round (longitude x*N/Real.pi))).2])]
      norm_num
  have a : ((longitude (act flip x) : ℝ) : Real.Angle) = ((longitude x+Real.pi : ℝ) : Real.Angle) := by
    have e : (⟨(act flip x).val 0,(act flip x).val 1⟩ : ℂ) = -⟨x.val 0,x.val 1⟩ := by
      rw [flip_val,flip_val]; rfl
    unfold longitude
    rw [e,Complex.arg_neg_coe_angle p]
    rfl
  obtain ⟨k,hk⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.mp a
  have n : longitude (act flip x)*N/Real.pi = longitude x*N/Real.pi+((N+2*N*k : ℤ):ℝ) := by
    have : longitude (act flip x) = longitude x+Real.pi+2*Real.pi*k := by linarith
    rw [this]
    push_cast
    field_simp
    ring
  rw [n,round_add_intCast,extend_opposite hN,flip_val,← Real.sign_neg]
  congr 1
  ring

/-- Sign reversing at the equator and at each listed height on both sides. -/
def bands (l : List ℝ) (x : Dir) : ℝ :=
  Real.sign (x.val 2)*(l.map fun h => Real.sign (|x.val 2|-h)).prod

theorem bands_measurable (l : List ℝ) : Measurable (bands l) := by
  have z : Measurable fun x : Dir => x.val 2 := (measurable_pi_apply 2).comp measurable_subtype_coe
  refine (sign_measurable.comp z).mul ?_
  induction l with
  | nil => simp
  | cons h l ih =>
    simp only [List.map_cons,List.prod_cons]
    exact (sign_measurable.comp ((continuous_abs.measurable.comp z).sub_const h)).mul ih

theorem bands_bound (l : List ℝ) (x : Dir) : |bands l x| ≤ 1 := by
  unfold bands
  rw [abs_mul]
  refine mul_le_one₀ (sign_bound _) (abs_nonneg _) ?_
  induction l with
  | nil => simp
  | cons h l ih =>
    simp only [List.map_cons,List.prod_cons,abs_mul]
    exact mul_le_one₀ (sign_bound _) (abs_nonneg _) ih

theorem bands_odd (l : List ℝ) : Odd (bands l) := by
  intro x
  unfold bands
  rw [flip_val,abs_neg,Real.sign_neg,neg_mul]

/-- The sign data allowed in a certificate. -/
inductive SignData where
  | sector (N : ℕ) (pos : 0 < N) (h : ℤ → ℝ) (small : ∀ j, |h j| < 1)
  | bands (l : List ℝ)
  | opposite (l : List ℝ)

def SignData.fn : SignData → Dir → ℝ
  | .sector N _ h _ => TangentScore.sector N h
  | .bands l => TangentScore.bands l
  | .opposite l => fun x => -TangentScore.bands l x

theorem SignData.measurable : ∀ s : SignData, Measurable s.fn
  | .sector N _ h _ => sector_measurable N h
  | .bands l => bands_measurable l
  | .opposite l => (bands_measurable l).neg

theorem SignData.bound : ∀ (s : SignData) (x : Dir), |s.fn x| ≤ 1
  | .sector _ _ _ _, _ => sign_bound _
  | .bands l, x => bands_bound l x
  | .opposite l, x => (abs_neg _).trans_le (bands_bound l x)

theorem SignData.odd : ∀ s : SignData, Odd s.fn
  | .sector _ pos _ small => sector_odd pos small
  | .bands l => bands_odd l
  | .opposite l => fun x => congrArg Neg.neg (bands_odd l x)

/-- A mixture given by integers and thresholds alone. -/
def signMixture {ι : Type} [Fintype ι] (weight height : ι → ℝ) (left right : ι → SignData)
    (nonneg : ∀ k, 0 ≤ weight k) (total : ∑ k, weight k = 1)
    (mem : ∀ k, height k ∈ Icc (-1:ℝ) 1) : Mixture where
  Index := ι
  weight := weight
  height := height
  left k := (left k).fn
  right k := (right k).fn
  weight_nonneg := nonneg
  weight_sum := total
  height_mem := mem
  left_measurable k := (left k).measurable
  right_measurable k := (right k).measurable
  left_bound k := (left k).bound
  right_bound k := (right k).bound
end
end N11.TangentScore
