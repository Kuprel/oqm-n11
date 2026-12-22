import N11.Average.Basic

/-!
# Legendre polynomials averaged over a circle

For two points at angles a and b from a pole, average the degree-n
Legendre polynomial of their dot product over the relative longitude.
The result is the product of the two polar values. The proof raises the
degree by one. The difference of the two sides is then an exact
longitude derivative, so no associated Legendre functions are needed.
-/
namespace N11.TangentScore
open Filter Topology MeasureTheory Set
noncomputable section

def cross (a b t : ℝ) := Real.cos a * Real.cos b + Real.sin a * Real.sin b * Real.cos t
def crossL (a b t : ℝ) := -Real.sin a * Real.cos b + Real.cos a * Real.sin b * Real.cos t
def crossR (a b t : ℝ) := -Real.cos a * Real.sin b + Real.sin a * Real.cos b * Real.cos t
def crossB (a b t : ℝ) := Real.sin a * Real.sin b + Real.cos a * Real.cos b * Real.cos t

theorem dcrossL (a b t : ℝ) : HasDerivAt (fun x => cross x b t) (crossL a b t) a :=
  ((Real.hasDerivAt_cos a).mul_const (Real.cos b)).fun_add
    (((Real.hasDerivAt_sin a).mul_const (Real.sin b)).mul_const (Real.cos t))

theorem dcrossR (a b t : ℝ) : HasDerivAt (fun x => cross a x t) (crossR a b t) b :=
  (((Real.hasDerivAt_cos b).const_mul (Real.cos a)).fun_add
    (((Real.hasDerivAt_sin b).const_mul (Real.sin a)).mul_const (Real.cos t))).congr_deriv
      (by unfold crossR; ring)

theorem dcrossB (a b t : ℝ) : HasDerivAt (fun x => crossL a x t) (crossB a b t) b :=
  (((Real.hasDerivAt_cos b).const_mul (-Real.sin a)).fun_add
    (((Real.hasDerivAt_sin b).const_mul (Real.cos a)).mul_const (Real.cos t))).congr_deriv
      (by unfold crossB; ring)

/-- The degree-raising error is a longitude derivative. -/
def flux (n : ℕ) (a b t : ℝ) :=
  Real.sin a * Real.sin b * Real.sin t *
    (-(P n (cross a b t))*((n:ℝ)+1)⁻¹ - cross a b t * Q n (cross a b t)*(((n:ℝ)+1)⁻¹)^2)

def defect (n : ℕ) (a b t : ℝ) :=
  Real.cos a * Real.cos b * P n (cross a b t) +
    Real.cos a * Real.sin b*((n:ℝ)+1)⁻¹ * (Q n (cross a b t) * crossR a b t) +
    Real.cos b * Real.sin a*((n:ℝ)+1)⁻¹ * (Q n (cross a b t) * crossL a b t) +
    Real.sin a * Real.sin b*(((n:ℝ)+1)⁻¹)^2 *
      (R n (cross a b t) * crossR a b t * crossL a b t + Q n (cross a b t) * crossB a b t) -
    P (n+1) (cross a b t)

theorem dflux (n : ℕ) (a b t : ℝ) : HasDerivAt (flux n a b) (defect n a b t) t := by
  have ds : HasDerivAt (cross a b) (-(Real.sin a * Real.sin b * Real.sin t)) t :=
    (((Real.hasDerivAt_cos t).const_mul (Real.sin a * Real.sin b)).const_add
      (Real.cos a * Real.cos b)).congr_deriv (by ring)
  have dz := (Real.hasDerivAt_sin t).const_mul (Real.sin a * Real.sin b)
  have dp := HasDerivAt.comp (h₂:=P n) t (derivatives n (cross a b t)).1 ds
  have dq := HasDerivAt.comp (h₂:=Q n) t (derivatives n (cross a b t)).2 ds
  have h := dz.fun_mul ((dp.fun_neg.mul_const ((n:ℝ)+1)⁻¹).fun_sub
    ((ds.fun_mul dq).mul_const ((((n:ℝ)+1)⁻¹)^2)))
  refine h.congr_deriv ?_
  have e := equation n (cross a b t)
  have hi : ((n:ℝ)+1)⁻¹ * ((n:ℝ)+1) = 1 := inv_mul_cancel₀ (by positivity)
  have ha := Real.sin_sq_add_cos_sq a
  have hb := Real.sin_sq_add_cos_sq b
  have ht := Real.sin_sq_add_cos_sq t
  have hs : cross a b t = Real.cos a * Real.cos b + Real.sin a * Real.sin b * Real.cos t := rfl
  have hL : Real.sin a * crossL a b t = Real.cos a * cross a b t - Real.cos b := by
    unfold crossL cross
    linear_combination (-Real.cos b)*ha
  have hR : Real.sin b * crossR a b t = Real.cos b * cross a b t - Real.cos a := by
    unfold crossR cross
    linear_combination (-Real.cos a)*hb
  have hB : Real.sin a * Real.sin b * crossB a b t =
      (1-Real.cos a^2)*(1-Real.cos b^2) +
        Real.cos a * Real.cos b * (cross a b t - Real.cos a * Real.cos b) := by
    unfold crossB cross
    linear_combination (Real.sin b^2)*ha + (1-Real.cos a^2)*hb
  have hZ : (Real.sin a * Real.sin b * Real.sin t)^2 =
      (1-Real.cos a^2)*(1-Real.cos b^2) - (cross a b t - Real.cos a * Real.cos b)^2 := by
    unfold cross
    linear_combination (Real.sin b^2)*ha + (1-Real.cos a^2)*hb + (Real.sin a^2*Real.sin b^2)*ht
  simp only [defect,nextP,Function.comp_apply,div_eq_mul_inv]
  generalize ((n:ℝ)+1)⁻¹ = i at *
  generalize P n (cross a b t) = p at *
  generalize Q n (cross a b t) = q at *
  generalize R n (cross a b t) = r at *
  generalize crossL a b t = cL at *
  generalize crossR a b t = cR at *
  generalize crossB a b t = cB at *
  generalize cross a b t = s at *
  linear_combination (-(Real.cos a*i*q) - i^2*r*(Real.sin a*cL))*hR +
    (-(Real.cos b*i*q) - i^2*r*(Real.cos b*s-Real.cos a))*hL - i^2*q*hB +
    (i*q+i^2*(q+s*r))*hZ - i^2*(s-Real.cos a*Real.cos b)*e -
    (s-Real.cos a*Real.cos b)*p*(i*n+1)*hi + (i*p+i^2*s*q)*hs

theorem contCross : Continuous fun z : ℝ × ℝ × ℝ => cross z.1 z.2.1 z.2.2 := by
  unfold cross; fun_prop

/-- Legendre's product formula, for all angles. -/
theorem circle (n : ℕ) : ∀ a b : ℝ,
    ∫ t in (0:ℝ)..2*Real.pi, P n (cross a b t) =
      2*Real.pi*(P n (Real.cos a)*P n (Real.cos b)) := by
  induction n with
  | zero => intro a b; simp
  | succ n ih =>
    intro a b
    have cP := contP n
    have cQ := contQ n
    have cR := contR n
    have cP' := contP (n+1)
    have k0 (x y : ℝ) : Continuous fun t => cross x y t := by unfold cross; fun_prop
    have kL (x y : ℝ) : Continuous fun t => crossL x y t := by unfold crossL; fun_prop
    have kR (x y : ℝ) : Continuous fun t => crossR x y t := by unfold crossR; fun_prop
    have kB (x y : ℝ) : Continuous fun t => crossB x y t := by unfold crossB; fun_prop
    have left (x y : ℝ) : ∫ t in (0:ℝ)..2*Real.pi, Q n (cross x y t) * crossL x y t =
        2*Real.pi*(Q n (Real.cos x)*(-Real.sin x)*P n (Real.cos y)) := by
      have h := under (F:=fun x t => P n (cross x y t))
        (G:=fun x t => Q n (cross x y t) * crossL x y t)
        (by unfold cross Function.uncurry; fun_prop)
        (by unfold cross crossL Function.uncurry; fun_prop)
        (fun x t => HasDerivAt.comp (h₂:=P n) x (derivatives n _).1 (dcrossL x y t))
        0 (2*Real.pi) x
      simp_rw [ih] at h
      exact h.unique (((HasDerivAt.comp (h₂:=P n) x (derivatives n _).1
        (Real.hasDerivAt_cos x)).mul_const (P n (Real.cos y))).const_mul (2*Real.pi))
    have right (x y : ℝ) : ∫ t in (0:ℝ)..2*Real.pi, Q n (cross x y t) * crossR x y t =
        2*Real.pi*(P n (Real.cos x)*(Q n (Real.cos y)*(-Real.sin y))) := by
      have h := under (F:=fun y t => P n (cross x y t))
        (G:=fun y t => Q n (cross x y t) * crossR x y t)
        (by unfold cross Function.uncurry; fun_prop)
        (by unfold cross crossR Function.uncurry; fun_prop)
        (fun y t => HasDerivAt.comp (h₂:=P n) y (derivatives n _).1 (dcrossR x y t))
        0 (2*Real.pi) y
      simp_rw [ih] at h
      exact h.unique (((HasDerivAt.comp (h₂:=P n) y (derivatives n _).1
        (Real.hasDerivAt_cos y)).const_mul (P n (Real.cos x))).const_mul (2*Real.pi))
    have both (x y : ℝ) : ∫ t in (0:ℝ)..2*Real.pi,
        (R n (cross x y t) * crossR x y t * crossL x y t + Q n (cross x y t) * crossB x y t) =
        2*Real.pi*(Q n (Real.cos x)*(-Real.sin x)*(Q n (Real.cos y)*(-Real.sin y))) := by
      have h := under (F:=fun y t => Q n (cross x y t) * crossL x y t)
        (G:=fun y t => R n (cross x y t) * crossR x y t * crossL x y t +
          Q n (cross x y t) * crossB x y t)
        (by unfold cross crossL Function.uncurry; fun_prop)
        (by unfold cross crossL crossR crossB Function.uncurry; fun_prop)
        (fun y t => (HasDerivAt.comp (h₂:=Q n) y (derivatives n _).2 (dcrossR x y t)).fun_mul
          (dcrossB x y t)) 0 (2*Real.pi) y
      simp_rw [left] at h
      exact h.unique (((HasDerivAt.comp (h₂:=P n) y (derivatives n _).1
        (Real.hasDerivAt_cos y)).const_mul (Q n (Real.cos x)*(-Real.sin x))).const_mul (2*Real.pi))
    have cD : Continuous (defect n a b) := by
      have := k0 a b; have := kL a b; have := kR a b; have := kB a b
      unfold defect; fun_prop
    have z : ∫ t in (0:ℝ)..2*Real.pi, defect n a b t = 0 := by
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => dflux n a b t)
        (cD.intervalIntegrable _ _)]
      simp [flux]
    have i0 : IntervalIntegrable (fun t => P n (cross a b t)) volume 0 (2*Real.pi) :=
      (cP.comp (k0 a b)).intervalIntegrable _ _
    have i1 : IntervalIntegrable (fun t => P (n+1) (cross a b t)) volume 0 (2*Real.pi) :=
      (cP'.comp (k0 a b)).intervalIntegrable _ _
    have iR : IntervalIntegrable (fun t => Q n (cross a b t) * crossR a b t) volume 0 (2*Real.pi) :=
      ((cQ.comp (k0 a b)).mul (kR a b)).intervalIntegrable _ _
    have iL : IntervalIntegrable (fun t => Q n (cross a b t) * crossL a b t) volume 0 (2*Real.pi) :=
      ((cQ.comp (k0 a b)).mul (kL a b)).intervalIntegrable _ _
    have iB : IntervalIntegrable (fun t => R n (cross a b t) * crossR a b t * crossL a b t +
        Q n (cross a b t) * crossB a b t) volume 0 (2*Real.pi) :=
      ((((cR.comp (k0 a b)).mul (kR a b)).mul (kL a b)).add
        ((cQ.comp (k0 a b)).mul (kB a b))).intervalIntegrable _ _
    unfold defect at z
    rw [intervalIntegral.integral_sub ((((i0.const_mul _).add (iR.const_mul _)).add
        (iL.const_mul _)).add (iB.const_mul _)) i1,
      intervalIntegral.integral_add (((i0.const_mul _).add (iR.const_mul _)).add
        (iL.const_mul _)) (iB.const_mul _),
      intervalIntegral.integral_add ((i0.const_mul _).add (iR.const_mul _)) (iL.const_mul _),
      intervalIntegral.integral_add (i0.const_mul _) (iR.const_mul _)] at z
    simp only [intervalIntegral.integral_const_mul] at z
    rw [ih,left,right,both] at z
    rw [nextP,nextP,div_eq_mul_inv,div_eq_mul_inv]
    have ha := Real.sin_sq_add_cos_sq a
    have hb := Real.sin_sq_add_cos_sq b
    generalize ((n:ℝ)+1)⁻¹ = i at *
    have ea : Real.cos a^2-1 = -Real.sin a^2 := by linear_combination ha
    have eb : Real.cos b^2-1 = -Real.sin b^2 := by linear_combination hb
    rw [ea,eb]
    linear_combination -z
end
end N11.TangentScore
