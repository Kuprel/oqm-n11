import N11.Average.Basic

/-!
# The squared character filter is nonnegative

The degree-k character of a rotation by angle w is U_{2k}(cos(w/2)). For
rotations taking one point to another, half-angle cosines run over
c cos t with c the cosine of half the separation. Averaging gives the
Legendre polynomial. The product rule for characters then writes the
filtered zonal kernel as the average of a square.
-/
namespace N11.TangentScore
open Filter Topology MeasureTheory Set Polynomial Polynomial.Chebyshev
noncomputable section

def chi (n : ℕ) (x : ℝ) : ℝ := (U ℝ (2*(n:ℤ))).eval x

theorem contChi (n : ℕ) : Continuous (chi n) := (U ℝ (2*(n:ℤ))).continuous

theorem half_flux (n : ℕ) (c t : ℝ) :
    HasDerivAt (fun t => c*Real.sin t*(-(U ℝ (2*(n:ℤ)+1)).eval (c*Real.cos t)*((n:ℝ)+1)⁻¹))
      ((2*c^2-1)*chi n (c*Real.cos t) + c*(c^2-1)*((n:ℝ)+1)⁻¹*
        ((derivative (U ℝ (2*(n:ℤ)))).eval (c*Real.cos t)*Real.cos t) -
          chi (n+1) (c*Real.cos t)) t := by
  have dc := (Real.hasDerivAt_cos t).const_mul c
  have dv := HasDerivAt.comp (h₂:=fun x => (U ℝ (2*(n:ℤ)+1)).eval x) t
    ((U ℝ (2*(n:ℤ)+1)).hasDerivAt (c*Real.cos t)) dc
  have h := ((Real.hasDerivAt_sin t).const_mul c).fun_mul (dv.fun_neg.mul_const ((n:ℝ)+1)⁻¹)
  refine h.congr_deriv ?_
  have h1 := congrArg (Polynomial.eval (c*Real.cos t)) (U_add_two ℝ (2*(n:ℤ)))
  have h2 := congrArg (fun p => Polynomial.eval (c*Real.cos t) (derivative p))
    (U_eq_X_mul_U_add_T ℝ (2*(n:ℤ)))
  have h3 := congrArg (Polynomial.eval (c*Real.cos t)) (add_one_mul_T_eq_poly_in_U (R:=ℝ) (2*(n:ℤ)))
  have h4 := congrArg (Polynomial.eval (c*Real.cos t)) (U_eq_X_mul_U_add_T ℝ (2*(n:ℤ)))
  have e : U ℝ (2*((n+1:ℕ):ℤ)) = U ℝ (2*(n:ℤ)+2) := by congr 1
  have hi : ((n:ℝ)+1)⁻¹ * ((n:ℝ)+1) = 1 := inv_mul_cancel₀ (by positivity)
  have ht := Real.sin_sq_add_cos_sq t
  simp only [T_derivative_eq_U,derivative_add,derivative_mul,derivative_X,add_sub_cancel_right,
    eval_add,eval_mul,eval_sub,eval_X,eval_one,eval_pow,eval_ofNat,eval_natCast,
    one_mul,Int.cast_add,Int.cast_mul,Int.cast_ofNat,Int.cast_natCast,Int.cast_one] at h1 h2 h3 h4
  unfold chi
  rw [e,h1]
  simp only [Function.comp_apply]
  generalize ((n:ℝ)+1)⁻¹ = i at *
  generalize (U ℝ (2*(n:ℤ))).eval (c*Real.cos t) = u at *
  generalize (U ℝ (2*(n:ℤ)+1)).eval (c*Real.cos t) = v at *
  generalize (T ℝ (2*(n:ℤ)+1)).eval (c*Real.cos t) = w at *
  generalize (derivative (U ℝ (2*(n:ℤ)))).eval (c*Real.cos t) = du at *
  generalize (derivative (U ℝ (2*(n:ℤ)+1))).eval (c*Real.cos t) = dv' at *
  linear_combination (c^2*Real.sin t^2*i)*h2 +
    c^2*i*((2*n+2)*u+c*Real.cos t*du)*ht + (2*c^2*u-2*(c*Real.cos t)*v)*hi +
    i*(c*Real.cos t)*h3 + i*(c*Real.cos t)*(2*n+1)*h4

theorem half (n : ℕ) : ∀ c : ℝ, ∫ t in (0:ℝ)..2*Real.pi, chi n (c*Real.cos t) =
    2*Real.pi*P n (2*c^2-1) := by
  induction n with
  | zero => intro c; simp [chi]
  | succ n ih =>
    intro c
    have cU := contChi n
    have cV := contChi (n+1)
    have cD : Continuous fun x : ℝ => (derivative (U ℝ (2*(n:ℤ)))).eval x := Polynomial.continuous _
    have d : ∫ t in (0:ℝ)..2*Real.pi,
        (derivative (U ℝ (2*(n:ℤ)))).eval (c*Real.cos t)*Real.cos t =
          2*Real.pi*(Q n (2*c^2-1)*(4*c)) := by
      have h := under (F:=fun c t => chi n (c*Real.cos t))
        (G:=fun c t => (derivative (U ℝ (2*(n:ℤ)))).eval (c*Real.cos t)*Real.cos t)
        (by unfold Function.uncurry; fun_prop) (by unfold Function.uncurry; fun_prop)
        (fun c t => HasDerivAt.comp (h₂:=chi n) c ((U ℝ (2*(n:ℤ))).hasDerivAt _)
          (((hasDerivAt_id' c).mul_const (Real.cos t)).congr_deriv (one_mul _)))
        0 (2*Real.pi) c
      simp_rw [ih] at h
      refine h.unique (HasDerivAt.const_mul _ (HasDerivAt.comp (h₂:=P n) c (derivatives n _).1 ?_))
      exact ((((hasDerivAt_id' c).fun_pow 2).const_mul 2).sub_const 1).congr_deriv (by
        push_cast; ring)
    have i0 : IntervalIntegrable (fun t => chi n (c*Real.cos t)) volume 0 (2*Real.pi) :=
      (cU.comp (by fun_prop)).intervalIntegrable _ _
    have i1 : IntervalIntegrable (fun t => chi (n+1) (c*Real.cos t)) volume 0 (2*Real.pi) :=
      (cV.comp (by fun_prop)).intervalIntegrable _ _
    have iD : IntervalIntegrable (fun t => (derivative (U ℝ (2*(n:ℤ)))).eval (c*Real.cos t)*
        Real.cos t) volume 0 (2*Real.pi) :=
      ((cD.comp (by fun_prop : Continuous fun t => c*Real.cos t)).mul
        Real.continuous_cos).intervalIntegrable _ _
    have z := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (a:=0) (b:=2*Real.pi) (fun t _ => half_flux n c t)
      (((i0.const_mul _).add (iD.const_mul _)).sub i1)
    rw [intervalIntegral.integral_sub ((i0.const_mul _).add (iD.const_mul _)) i1,
      intervalIntegral.integral_add (i0.const_mul _) (iD.const_mul _)] at z
    simp only [intervalIntegral.integral_const_mul,Real.sin_two_pi,Real.sin_zero,mul_zero,
      zero_mul,sub_zero] at z
    rw [ih,d] at z
    rw [nextP,div_eq_mul_inv]
    linear_combination -z

theorem two_T_U (m j : ℤ) : 2*T ℝ m*U ℝ j = U ℝ (j+m) + U ℝ (j-m) := by
  induction m using Polynomial.Chebyshev.induct with
  | zero => simp [two_mul]
  | one => rw [U_add_one,T_one]; ring
  | add_two k ih1 ih2 =>
    have h₁ := U_add_two ℝ (j+k)
    have h₂ := U_sub_two ℝ (j-k)
    have h₃ := T_add_two ℝ k
    linear_combination (norm := ring_nf) 2*U ℝ j*h₃ - h₂ - h₁ - ih2 + 2*(X:ℝ[X])*ih1
  | neg_add_one k ih1 ih2 =>
    have h₁ := U_add_two ℝ (j+(-k-1))
    have h₂ := U_sub_two ℝ (j-(-k-1))
    have h₃ := T_add_two ℝ (-k-1)
    linear_combination (norm := ring_nf) 2*U ℝ j*h₃ - h₂ - h₁ - ih2 + 2*(X:ℝ[X])*ih1

theorem chi_step (k l : ℕ) (x : ℝ) (h : l < k) :
    chi k x * chi (l+1) x = chi k x * chi l x + chi (k+l+1) x + chi (k-l-1) x := by
  have a := congrArg (Polynomial.eval x) (two_mul_T_eq_U_sub_U ℝ (2*(l:ℤ)))
  have b := congrArg (Polynomial.eval x) (two_T_U (2*(l:ℤ)+2) (2*(k:ℤ)))
  have e1 : 2*(k:ℤ)+(2*(l:ℤ)+2) = 2*((k+l+1:ℕ):ℤ) := by push_cast; ring
  have e2 : 2*(k:ℤ)-(2*(l:ℤ)+2) = 2*((k-l-1:ℕ):ℤ) := by omega
  have e3 : 2*(l:ℤ)+2 = 2*((l+1:ℕ):ℤ) := by push_cast; ring
  rw [e1,e2] at b
  rw [e3] at a b
  simp only [eval_mul,eval_add,eval_sub,eval_ofNat] at a b
  unfold chi
  linear_combination b - (U ℝ (2*(k:ℤ))).eval x * a

theorem chi_mul (k l : ℕ) (x : ℝ) (h : l ≤ k) :
    chi k x * chi l x = ∑ n ∈ Finset.Ico (k-l) (k+l+1), chi n x := by
  induction l with
  | zero => simp [chi]
  | succ l ih =>
    rw [chi_step k l x h,ih (by omega),
      Finset.sum_Ico_succ_top (show k-(l+1) ≤ k+(l+1) by omega),
      Finset.sum_eq_sum_Ico_succ_bot (show k-(l+1) < k+(l+1) by omega)]
    rw [show k-(l+1)+1 = k-l by omega,show k+(l+1) = k+l+1 by omega,show k-l-1 = k-(l+1) by omega]
    ring

/-- Degrees that occur in the product of the characters k and l. -/
def Tri (k l n : ℕ) : Prop := k ≤ l+n ∧ l ≤ k+n ∧ n ≤ k+l
instance (k l n : ℕ) : Decidable (Tri k l n) := by unfold Tri; infer_instance

theorem chi_product {M k l : ℕ} (hk : k ≤ M) (hl : l ≤ M) (x : ℝ) :
    chi k x * chi l x = ∑ n ∈ Finset.range (2*M+1), if Tri k l n then chi n x else 0 := by
  rw [← Finset.sum_filter]
  rcases le_total l k with h | h
  · rw [chi_mul k l x h]
    refine Finset.sum_congr (Finset.ext fun n => ?_) fun _ _ => rfl
    rw [Finset.mem_Ico,Finset.mem_filter,Finset.mem_range]
    unfold Tri
    omega
  · rw [mul_comm,chi_mul l k x h]
    refine Finset.sum_congr (Finset.ext fun n => ?_) fun _ _ => rfl
    rw [Finset.mem_Ico,Finset.mem_filter,Finset.mem_range]
    unfold Tri
    omega

def mass (M : ℕ) (b : ℕ → ℝ) := ∑ k ∈ Finset.range (M+1), b k^2

def corr (M : ℕ) (b : ℕ → ℝ) (n : ℕ) :=
  ∑ k ∈ Finset.range (M+1), ∑ l ∈ Finset.range (M+1), if Tri k l n then b k*b l else 0

/-- Multiplier of the central rotation with density (∑ b_k χ_k)² / ∑ b_k². -/
def filt (M : ℕ) (b : ℕ → ℝ) (n : ℕ) := corr M b n/((2*(n:ℝ)+1)*mass M b)

theorem square (M : ℕ) (b : ℕ → ℝ) (x : ℝ) :
    (∑ k ∈ Finset.range (M+1), b k*chi k x)^2 =
      ∑ n ∈ Finset.range (2*M+1), corr M b n*chi n x := by
  unfold corr
  simp_rw [pow_two,Finset.sum_mul_sum,Finset.sum_mul]
  rw [Finset.sum_comm' (s:=Finset.range (2*M+1)) (t:=fun _ => Finset.range (M+1))
    (t':=Finset.range (M+1)) (s':=fun _ => Finset.range (2*M+1)) (by simp [and_comm])]
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l hl => ?_
  have h := chi_product (M:=M) (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))
    (Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)) x
  rw [mul_mul_mul_comm,h,Finset.mul_sum]
  refine Finset.sum_congr rfl fun n _ => ?_
  split_ifs <;> simp

theorem corr_nonneg (M : ℕ) (b : ℕ → ℝ) {s : ℝ} (hs : s ∈ Icc (-1:ℝ) 1) :
    0 ≤ ∑ n ∈ Finset.range (2*M+1), corr M b n*P n s := by
  let c := Real.sqrt ((1+s)/2)
  have hc : 2*c^2-1 = s := by
    rw [Real.sq_sqrt (by linarith [hs.1])]; ring
  have pos : 0 ≤ ∫ t in (0:ℝ)..2*Real.pi,
      (∑ k ∈ Finset.range (M+1), b k*chi k (c*Real.cos t))^2 :=
    intervalIntegral.integral_nonneg (by positivity) fun _ _ => sq_nonneg _
  simp_rw [square] at pos
  have ints : ∀ n ∈ Finset.range (2*M+1),
      IntervalIntegrable (fun t => corr M b n*chi n (c*Real.cos t)) volume 0 (2*Real.pi) :=
    fun n _ => (continuous_const.mul ((contChi n).comp
      (by fun_prop : Continuous fun t => c*Real.cos t))).intervalIntegrable _ _
  rw [intervalIntegral.integral_finsetSum ints] at pos
  simp_rw [intervalIntegral.integral_const_mul,half,hc] at pos
  have e : ∑ n ∈ Finset.range (2*M+1), corr M b n*(2*Real.pi*P n s) =
      2*Real.pi*∑ n ∈ Finset.range (2*M+1), corr M b n*P n s := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
  rw [e] at pos
  exact nonneg_of_mul_nonneg_right pos (by positivity)

/-- The zonal density of the filtering rotation. -/
theorem density_nonneg (M : ℕ) (b : ℕ → ℝ) {s : ℝ} (hs : s ∈ Icc (-1:ℝ) 1) :
    0 ≤ ∑ n ∈ Finset.range (2*M+1), (2*(n:ℝ)+1)*filt M b n*P n s := by
  have e : ∑ n ∈ Finset.range (2*M+1), (2*(n:ℝ)+1)*filt M b n*P n s =
      (∑ n ∈ Finset.range (2*M+1), corr M b n*P n s)/mass M b := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun n _ => ?_
    have hn : 2*(n:ℝ)+1 ≠ 0 := by positivity
    unfold filt
    rw [mul_div_assoc',mul_div_mul_left _ _ hn]
    ring
  rw [e]
  exact div_nonneg (corr_nonneg M b hs) (Finset.sum_nonneg fun _ _ => sq_nonneg _)

theorem filt_zero (M : ℕ) (b : ℕ → ℝ) (h : mass M b ≠ 0) : filt M b 0 = 1 := by
  have e : corr M b 0 = mass M b := by
    unfold corr mass
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [Finset.sum_eq_single_of_mem k hk]
    · simp [Tri,pow_two]
    intro l _ hl
    rw [if_neg]
    unfold Tri
    omega
  unfold filt
  rw [e]
  simp [h]
end
end N11.TangentScore
