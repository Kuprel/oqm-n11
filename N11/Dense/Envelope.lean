import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
The projection rows end at degree 1,023 and the character filter at 7,999.
The disagreement constraint still involves every odd degree. The following
estimate applies to every later term of Bonnet's recurrence.
-/
namespace N11.PolarEnvelope
noncomputable section

def energy (x a b : ℝ) := (1-x^2)*b^2 + (a-x*b)^2

theorem step (x a b c : ℝ) (n : ℕ)
    (recurrence : ((n:ℝ)+1)*c = (2*(n:ℝ)+1)*x*b - (n:ℝ)*a) :
    energy x b c ≤ energy x a b := by
  have h : ((n:ℝ)+1)*(c-x*b) = -(n:ℝ)*(a-x*b) := by linarith
  have h2 : ((n:ℝ)+1)^2*(c-x*b)^2 = (n:ℝ)^2*(a-x*b)^2 := by
    rw [← mul_pow,h,mul_pow,neg_sq]
  have h3 : (c-x*b)^2 ≤ (a-x*b)^2 := by
    apply le_of_mul_le_mul_left _ (by positivity : 0 < ((n:ℝ)+1)^2)
    rw [h2]
    exact mul_le_mul_of_nonneg_right (by nlinarith) (sq_nonneg _)
  unfold energy
  linarith

theorem envelope (p : ℕ → ℝ) {x h : ℝ} (hx : 0 < 1-x^2) (hh : 0 ≤ h)
    (recurrence : ∀ n : ℕ, ((n:ℝ)+2)*p (n+2) =
      (2*((n:ℝ)+1)+1)*x*p (n+1) - ((n:ℝ)+1)*p n)
    {m : ℕ} (initial : energy x (p m) (p (m+1)) ≤ (1-x^2)*h^2)
    (k : ℕ) (hk : m ≤ k) : |p (k+1)| ≤ h := by
  have bound : energy x (p k) (p (k+1)) ≤ (1-x^2)*h^2 := by
    induction k, hk using Nat.le_induction with
    | base => exact initial
    | succ k _ ih =>
        refine le_trans (step x (p k) (p (k+1)) (p (k+2)) (k+1) ?_) ih
        rw [Nat.cast_add,Nat.cast_one]
        linarith [recurrence k]
  unfold energy at bound
  have hs : (p (k+1))^2 ≤ h^2 := by
    apply le_of_mul_le_mul_left _ hx
    exact (le_add_of_nonneg_right (sq_nonneg _)).trans bound
  rw [abs_le]
  constructor <;> nlinarith

theorem far_cost {x y X Y : ℝ} (hx : |x| ≤ X) (hy : |y| ≤ Y) :
    1-2*x+y ≤ 1+2*X+Y := by
  linarith [(abs_le.mp hx).1, (abs_le.mp hy).2]

end
end N11.PolarEnvelope

#print axioms N11.PolarEnvelope.step
#print axioms N11.PolarEnvelope.envelope
#print axioms N11.PolarEnvelope.far_cost
