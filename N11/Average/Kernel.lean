import N11.Average.Axis
import N11.Average.Character
import N11.Average.Surface

/-!
# Common rotations of a smoothed pair

Project a response with the degree-n Legendre kernel. Averaging a pair
over one common rotation multiplies its inner product by the Legendre
polynomial of the two settings. Invariance under rotations about the
first setting reduces this to the circle average.
-/
namespace N11.TangentScore
open GrothendieckThree Filter Topology MeasureTheory Set
noncomputable section

theorem bounded_integrable {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsFiniteMeasure μ]
    {f : α → ℝ} (mf : Measurable f) {C : ℝ} (h : ∀ x, |f x| ≤ C) : Integrable f μ :=
  (integrable_const C).mono' mf.aestronglyMeasurable (ae_of_all _ h)

theorem P_bound (n : ℕ) : ∃ C, ∀ s ∈ Icc (-1:ℝ) 1, |P n s| ≤ C :=
  isCompact_Icc.exists_bound_of_continuousOn (contP n).continuousOn

theorem dp_cont : Continuous fun p : Dir × Dir => dp p.1.val p.2.val := by
  have coe : Continuous fun x : Dir => (x.val : Vec) := continuous_subtype_val
  exact continuous_finsetSum _ fun k _ =>
    ((continuous_apply k).comp (coe.comp continuous_fst)).mul
      ((continuous_apply k).comp (coe.comp continuous_snd))

/-- Unnormalized projection to degree n. -/
def project (n : ℕ) (g : Dir → ℝ) (v : Dir) : ℝ := ∫ w, g w*P n (dp v.val w.val) ∂surface

theorem project_measurable (n : ℕ) {g : Dir → ℝ} (mg : Measurable g) :
    Measurable (project n g) := by
  have h : Measurable (Function.uncurry fun v w : Dir => g w*P n (dp v.val w.val)) :=
    (mg.comp measurable_snd).mul ((contP n).comp dp_cont).measurable
  exact h.stronglyMeasurable.integral_prod_right.measurable

theorem project_bound (n : ℕ) {g : Dir → ℝ} (hg : ∀ x, |g x| ≤ 1) :
    ∃ C, ∀ v, |project n g v| ≤ C := by
  obtain ⟨C,hC⟩ := P_bound n
  refine ⟨C,fun v => ?_⟩
  have h := norm_integral_le_of_norm_le_const (μ:=surface) (f:=fun w => g w*P n (dp v.val w.val))
    (C:=C) (ae_of_all _ fun w => by
      rw [Real.norm_eq_abs,abs_mul]
      exact (mul_le_of_le_one_left (abs_nonneg _) (hg w)).trans (hC _ (dp_bound v w)))
  simpa [project] using h

theorem law_integral (x : Dir) {φ : Dir → ℝ} (mφ : Measurable φ) :
    ∫ R, φ (act R x) ∂spinMeasure = ∫ u, φ u ∂surface := by
  rw [← law x,integral_map (act_measurable x).aemeasurable mφ.aestronglyMeasurable]

theorem project_orbit (n : ℕ) {g : Dir → ℝ} (mg : Measurable g) (hg : ∀ x, |g x| ≤ 1)
    (R : Rot) (x y : Dir) :
    ∫ t in (0:ℝ)..2*Real.pi, project n g (act R (act (spin x t) y)) =
      2*Real.pi*(P n (dp x.val y.val)*project n g (act R x)) := by
  obtain ⟨C,hC⟩ := P_bound n
  have orbit : Continuous fun t => act (spin x t) y :=
    act_cont.comp ((spin_cont x).prodMk continuous_const)
  have inv : Continuous fun w => act R⁻¹ w := act_cont.comp (Continuous.prodMk_right _)
  have m : Measurable (Function.uncurry fun (t : ℝ) (w : Dir) =>
      g w*P n (dp (act (spin x t) y).val (act R⁻¹ w).val)) :=
    (mg.comp measurable_snd).mul ((contP n).comp (dp_cont.comp
      ((orbit.comp continuous_fst).prodMk (inv.comp continuous_snd)))).measurable
  have h : Integrable (Function.uncurry fun (t : ℝ) (w : Dir) =>
      g w*P n (dp (act (spin x t) y).val (act R⁻¹ w).val))
      ((volume.restrict (Ioc 0 (2*Real.pi))).prod surface) := by
    refine bounded_integrable (C:=C) m fun p => ?_
    simp only [Function.uncurry,abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (hg _)).trans (hC _ (dp_bound _ _))
  unfold project
  simp_rw [dp_act R]
  rw [intervalIntegral.integral_of_le Real.two_pi_pos.le,integral_integral_swap h]
  simp_rw [integral_const_mul,← intervalIntegral.integral_of_le Real.two_pi_pos.le,axis_average]
  rw [← integral_const_mul,← integral_const_mul]
  exact integral_congr_ae (ae_of_all _ fun w => by ring)

/-- Averaging a pair over one common rotation. -/
theorem pair_average (n : ℕ) {f g : Dir → ℝ} (mf : Measurable f) (mg : Measurable g)
    (hf : ∀ x, |f x| ≤ 1) (hg : ∀ x, |g x| ≤ 1) (x y : Dir) :
    ∫ R, f (act R x)*project n g (act R y) ∂spinMeasure =
      P n (dp x.val y.val)*∫ u, f u*project n g u ∂surface := by
  obtain ⟨C,hC⟩ := project_bound n hg
  have mp := project_measurable n mg
  have orbit : Continuous fun t => act (spin x t) y :=
    act_cont.comp ((spin_cont x).prodMk continuous_const)
  have shift (t : ℝ) : ∫ R, f (act R x)*project n g (act R y) ∂spinMeasure =
      ∫ R, f (act R x)*project n g (act R (act (spin x t) y)) ∂spinMeasure := by
    rw [← integral_mul_right_eq_self (fun R => f (act R x)*project n g (act R y)) (spin x t)]
    simp_rw [act_mul,spin_axis]
  have m : Measurable (Function.uncurry fun (t : ℝ) (R : Rot) =>
      f (act R x)*project n g (act R (act (spin x t) y))) :=
    ((mf.comp (act_measurable x)).comp measurable_snd).mul (mp.comp (act_cont.comp
      (continuous_snd.prodMk (orbit.comp continuous_fst))).measurable)
  have h : Integrable (Function.uncurry fun (t : ℝ) (R : Rot) =>
      f (act R x)*project n g (act R (act (spin x t) y)))
      ((volume.restrict (Ioc 0 (2*Real.pi))).prod spinMeasure) := by
    refine bounded_integrable (C:=C) m fun p => ?_
    simp only [Function.uncurry,abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (hf _)).trans (hC _)
  have total : 2*Real.pi*∫ R, f (act R x)*project n g (act R y) ∂spinMeasure =
      2*Real.pi*(P n (dp x.val y.val)*∫ u, f u*project n g u ∂surface) := by
    calc
      _ = ∫ t in (0:ℝ)..2*Real.pi,
          ∫ R, f (act R x)*project n g (act R (act (spin x t) y)) ∂spinMeasure := by
        simp_rw [← shift]
        simp
      _ = _ := by
        rw [intervalIntegral.integral_of_le Real.two_pi_pos.le,integral_integral_swap h]
        simp_rw [integral_const_mul,← intervalIntegral.integral_of_le Real.two_pi_pos.le,
          project_orbit n mg hg]
        rw [← law_integral x (φ:=fun u => f u*project n g u) (mf.mul mp),
          ← integral_const_mul,← integral_const_mul]
        exact integral_congr_ae (ae_of_all _ fun R => by ring)
  exact mul_left_cancel₀ (by positivity) total

/-- Inner product of the degree-n spherical projections. -/
def mode (n : ℕ) (f g : Dir → ℝ) : ℝ :=
  (2*(n:ℝ)+1)*∫ u, ∫ w, f u*g w*P n (dp u.val w.val) ∂surface ∂surface

theorem mode_project (n : ℕ) (f g : Dir → ℝ) :
    mode n f g = (2*(n:ℝ)+1)*∫ u, f u*project n g u ∂surface := by
  unfold mode project
  simp_rw [mul_assoc (f _),integral_const_mul]

theorem not_constant {n : ℕ} (hn : 0 < n) : ∃ s ∈ Icc (-1:ℝ) 1, P n s ≠ 1 := by
  by_contra! h
  have d := (derivatives n 1).1.hasDerivWithinAt (s:=Icc (-1:ℝ) 1)
  have z : HasDerivWithinAt (P n) 0 (Icc (-1:ℝ) 1) 1 :=
    (hasDerivWithinAt_const 1 (Icc (-1:ℝ) 1) (1:ℝ)).congr h (oneP n)
  have e := (uniqueDiffOn_Icc (by norm_num : (-1:ℝ) < 1) 1 (by simp)).eq_deriv _ d z
  have eq := equation n 1
  rw [e,oneP] at eq
  have : (0:ℝ) < (n:ℝ)*(n+1) := by positivity
  linarith

theorem project_one {n : ℕ} (hn : 0 < n) (v : Dir) : project n (fun _ => 1) v = 0 := by
  have mo : Measurable fun _ : Dir => (1:ℝ) := measurable_const
  have ho : ∀ x : Dir, |(fun _ : Dir => (1:ℝ)) x| ≤ 1 := fun _ => by simp
  have mp := project_measurable n mo
  obtain ⟨s,hs,ne⟩ := not_constant hn
  let x : Dir := ⟨![0,0,1],by simp [Fin.sum_univ_succ]⟩
  let y : Dir := ⟨![Real.sqrt (1-s^2),0,s],by
    simp [Fin.sum_univ_three,Real.sq_sqrt (show 0 ≤ 1-s^2 by nlinarith [hs.1,hs.2])]⟩
  have xy : dp x.val y.val = s := by simp [dp,x,y,Fin.sum_univ_three]
  have h := pair_average n mo mo ho ho x y
  simp only [one_mul] at h
  rw [law_integral y mp,xy] at h
  have zero : ∫ u, project n (fun _ => 1) u ∂surface = 0 := by
    by_contra hz
    exact ne (mul_right_cancel₀ hz (h.symm.trans (one_mul _).symm))
  have const (R : Rot) : project n (fun _ => 1) (act R v) = project n (fun _ => 1) v := by
    unfold project
    have i := invariant R⁻¹
    simp_rw [dp_act R]
    conv_rhs => rw [← i]
    have ma : Measurable (act R⁻¹) := (act_cont.comp (Continuous.prodMk_right R⁻¹)).measurable
    have mk : Measurable fun w : Dir => (1:ℝ)*P n (dp v.val w.val) :=
      ((contP n).comp (dp_cont.comp (Continuous.prodMk_right v))).measurable.const_mul 1
    rw [integral_map ma.aemeasurable mk.aestronglyMeasurable]
  have e := law_integral v mp
  simp_rw [const] at e
  rw [zero] at e
  simpa using e

/-- A finite zonal kernel and its action on a response. -/
def kern (h : ℕ → ℝ) (N : ℕ) (s : ℝ) := ∑ n ∈ Finset.range N, (2*(n:ℝ)+1)*h n*P n s
def blur (h : ℕ → ℝ) (N : ℕ) (g : Dir → ℝ) (v : Dir) :=
  ∫ w, g w*kern h N (dp v.val w.val) ∂surface

theorem kern_cont (h : ℕ → ℝ) (N : ℕ) : Continuous (kern h N) :=
  continuous_finsetSum _ fun n _ => (contP n).const_mul _

theorem blur_eq (h : ℕ → ℝ) (N : ℕ) {g : Dir → ℝ} (mg : Measurable g) (hg : ∀ x, |g x| ≤ 1)
    (v : Dir) : blur h N g v = ∑ n ∈ Finset.range N, (2*(n:ℝ)+1)*h n*project n g v := by
  unfold blur kern project
  simp_rw [Finset.mul_sum]
  rw [integral_finsetSum]
  · refine Finset.sum_congr rfl fun n _ => ?_
    rw [← integral_const_mul]
    exact integral_congr_ae (ae_of_all _ fun w => by ring)
  intro n _
  obtain ⟨C,hC⟩ := P_bound n
  have mk : Measurable fun w : Dir => P n (dp v.val w.val) :=
    ((contP n).comp (dp_cont.comp (Continuous.prodMk_right v))).measurable
  refine bounded_integrable (C:=|(2*(n:ℝ)+1)*h n| * C) (mg.mul (mk.const_mul _)) fun w => ?_
  rw [abs_mul,abs_mul]
  exact (mul_le_of_le_one_left (by positivity) (hg w)).trans
    (mul_le_mul_of_nonneg_left (hC _ (dp_bound v w)) (abs_nonneg _))

theorem blur_measurable (h : ℕ → ℝ) (N : ℕ) {g : Dir → ℝ} (mg : Measurable g)
    (hg : ∀ x, |g x| ≤ 1) : Measurable (blur h N g) := by
  have e : blur h N g = fun v => ∑ n ∈ Finset.range N, (2*(n:ℝ)+1)*h n*project n g v :=
    funext (blur_eq h N mg hg)
  rw [e]
  exact Finset.measurable_fun_sum _ fun n _ => (project_measurable n mg).const_mul _

/-- A nonnegative normalized kernel preserves the bound on a response. -/
theorem blur_bound {h : ℕ → ℝ} {N : ℕ} (hN : 0 < N) (one : h 0 = 1)
    (pos : ∀ s ∈ Icc (-1:ℝ) 1, 0 ≤ kern h N s) {g : Dir → ℝ}
    (hg : ∀ x, |g x| ≤ 1) (v : Dir) : |blur h N g v| ≤ 1 := by
  have total : ∫ w, kern h N (dp v.val w.val) ∂surface = 1 := by
    have e := blur_eq h N (g:=fun _ => 1) measurable_const (fun _ => by simp) v
    unfold blur at e
    simp only [one_mul] at e
    rw [e,Finset.sum_eq_single_of_mem 0 (Finset.mem_range.mpr hN)]
    · simp [one,project]
    intro n _ hn
    rw [project_one (Nat.pos_of_ne_zero hn),mul_zero]
  have mk : Continuous fun w : Dir => kern h N (dp v.val w.val) :=
    (kern_cont h N).comp (dp_cont.comp (Continuous.prodMk_right v))
  obtain ⟨C,hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (kern_cont h N).continuousOn (s:=Icc (-1:ℝ) 1)
  have i : Integrable (fun w : Dir => kern h N (dp v.val w.val)) surface :=
    bounded_integrable mk.measurable fun w => hC _ (dp_bound v w)
  have b := norm_integral_le_of_norm_le i (f:=fun w => g w*kern h N (dp v.val w.val))
    (ae_of_all _ fun w => by
      rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (pos _ (dp_bound v w))]
      exact mul_le_of_le_one_left (pos _ (dp_bound v w)) (hg w))
  rwa [total] at b

theorem blur_pair (h : ℕ → ℝ) (N : ℕ) {f g : Dir → ℝ} (mf : Measurable f) (mg : Measurable g)
    (hf : ∀ x, |f x| ≤ 1) (hg : ∀ x, |g x| ≤ 1) (x y : Dir) :
    ∫ R, f (act R x)*blur h N g (act R y) ∂spinMeasure =
      ∑ n ∈ Finset.range N, h n*mode n f g*P n (dp x.val y.val) := by
  simp_rw [blur_eq h N mg hg,Finset.mul_sum]
  rw [integral_finsetSum]
  · refine Finset.sum_congr rfl fun n _ => ?_
    rw [mode_project]
    calc
      _ = ∫ R, (2*(n:ℝ)+1)*h n*(f (act R x)*project n g (act R y)) ∂spinMeasure :=
        integral_congr_ae (ae_of_all _ fun R => by ring)
      _ = _ := by rw [integral_const_mul,pair_average n mf mg hf hg]; ring
  intro n _
  obtain ⟨C,hC⟩ := project_bound n hg
  have mp := (project_measurable n mg).comp (act_measurable y)
  refine bounded_integrable (C:=|(2*(n:ℝ)+1)*h n| * C)
    ((mf.comp (act_measurable x)).mul (mp.const_mul _)) fun R => ?_
  rw [abs_mul,abs_mul]
  exact (mul_le_of_le_one_left (by positivity) (hf _)).trans
    (mul_le_mul_of_nonneg_left (hC _) (abs_nonneg _))

/-- The latitude average followed by the central rotation has a nonnegative kernel. -/
theorem latitude_nonneg (M : ℕ) (b : ℕ → ℝ) {t : ℝ} (ht : t ∈ Icc (-1:ℝ) 1) :
    ∀ s ∈ Icc (-1:ℝ) 1, 0 ≤ kern (fun n => filt M b n*P n t) (2*M+1) s := by
  intro s hs
  have mem (z : ℝ) : Real.arccos z ∈ Icc 0 Real.pi := ⟨Real.arccos_nonneg _,Real.arccos_le_pi _⟩
  have pos : 0 ≤ ∫ r in (0:ℝ)..2*Real.pi, ∑ n ∈ Finset.range (2*M+1),
      (2*(n:ℝ)+1)*filt M b n*P n (cross (Real.arccos t) (Real.arccos s) r) :=
    intervalIntegral.integral_nonneg (by positivity) fun r _ =>
      density_nonneg M b (cross_bound (mem t) (mem s) r)
  have cc : Continuous fun r => cross (Real.arccos t) (Real.arccos s) r := by
    unfold cross; fun_prop
  have ints : ∀ n ∈ Finset.range (2*M+1), IntervalIntegrable (fun r =>
      (2*(n:ℝ)+1)*filt M b n*P n (cross (Real.arccos t) (Real.arccos s) r))
        volume 0 (2*Real.pi) := fun n _ =>
    (((contP n).comp cc).const_mul _).intervalIntegrable _ _
  rw [intervalIntegral.integral_finsetSum ints] at pos
  simp_rw [intervalIntegral.integral_const_mul,circle_cos _ ht hs] at pos
  have e : ∑ n ∈ Finset.range (2*M+1), (2*(n:ℝ)+1)*filt M b n*(2*Real.pi*(P n t*P n s)) =
      2*Real.pi*kern (fun n => filt M b n*P n t) (2*M+1) s := by
    unfold kern
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
  rw [e] at pos
  exact nonneg_of_mul_nonneg_right pos (by positivity)
end
end N11.TangentScore
