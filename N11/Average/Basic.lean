import N11.LegendreModes

/-!
# Continuity and differentiation under a compact integral

Every Legendre polynomial and its first two derivatives are continuous.
A jointly continuous derivative may be taken inside an integral over a
bounded interval.
-/
namespace N11.TangentScore
open Filter Topology MeasureTheory Set
noncomputable section

theorem contP (n : ℕ) : Continuous (P n) :=
  continuous_iff_continuousAt.mpr fun t => (derivatives n t).1.continuousAt

theorem contQ (n : ℕ) : Continuous (Q n) :=
  continuous_iff_continuousAt.mpr fun t => (derivatives n t).2.continuousAt

theorem contR (n : ℕ) : Continuous (R n) := by
  induction n with
  | zero => exact continuous_const
  | succ n ih =>
    have h := contQ n
    change Continuous fun t => ((n:ℝ)+2)*Q n t + t*R n t
    fun_prop

/-- Differentiate a jointly continuous family under a compact integral. -/
theorem under {F G : ℝ → ℝ → ℝ} (hF : Continuous (Function.uncurry F))
    (hG : Continuous (Function.uncurry G))
    (d : ∀ x t, HasDerivAt (fun y => F y t) (G x t) x) (a b x : ℝ) :
    HasDerivAt (fun y => ∫ t in a..b, F y t) (∫ t in a..b, G x t) x := by
  obtain ⟨C,hC⟩ := ((isCompact_Icc (a:=x-1) (b:=x+1)).prod
    (isCompact_uIcc (a:=a) (b:=b))).exists_bound_of_continuousOn hG.continuousOn
  have sF (y : ℝ) : Continuous (F y) := hF.comp (by fun_prop : Continuous fun t => (y,t))
  have sG (y : ℝ) : Continuous (G y) := hG.comp (by fun_prop : Continuous fun t => (y,t))
  refine (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (s:=Icc (x-1) (x+1)) (bound:=fun _ => C) (Icc_mem_nhds (by linarith) (by linarith))
    (Eventually.of_forall fun y => (sF y).aestronglyMeasurable)
    ((sF x).intervalIntegrable _ _) (sG x).aestronglyMeasurable
    (ae_of_all _ fun t ht y hy => ?_) intervalIntegrable_const
    (ae_of_all _ fun t _ y _ => d y t)).2
  exact hC (y,t) ⟨hy,uIoc_subset_uIcc ht⟩

end
end N11.TangentScore
