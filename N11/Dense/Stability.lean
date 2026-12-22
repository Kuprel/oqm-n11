import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Stability of one degree step for the dense N11 projection certificate

For order m at degree n use u = √(n+m), v = √(n-m), x = z_m.
At row m set a = √(n+m-1) z_{m-1}, b = √(n-m-1) z_{m+1}.
Use zero for missing neighbors. The square difference in each row
telescopes across all orders, including negative ones.
-/
namespace N11.PolarStep

open Finset
noncomputable section

def raised (t q u v x a b : ℝ) : ℝ :=
  v * (t*u*x + q*b) + u * (t*v*x - q*a)

def companion (t q u v x a b : ℝ) : ℝ :=
  u * (t*u*x + q*b) - v * (t*v*x - q*a)

def transfer (n t q a b : ℝ) : ℝ :=
  2*n*q^2*(b^2-a^2) + 4*n*t*q*a*b

theorem row {n t q u v : ℝ} (unit : t^2+q^2=1) (level : u^2+v^2=2*n)
    (x a b : ℝ) :
    raised t q u v x a b ^ 2 + companion t q u v x a b ^ 2 =
      (2*n)^2*x^2 + (transfer n t q (u*x) b - transfer n t q a (v*x)) := by
  calc
    _ = (u^2+v^2) * ((t*u*x+q*b)^2 + (t*v*x-q*a)^2) := by
      unfold raised companion
      ring
    _ = 2*n * ((t*u*x+q*b)^2 + (t*v*x-q*a)^2) := by rw [level]
    _ = 2*n * ((t^2+q^2)*(u^2+v^2)*x^2) +
        (transfer n t q (u*x) b - transfer n t q a (v*x)) := by
      unfold transfer
      ring
    _ = _ := by rw [unit,level]; ring

/-- The previous column is padded by zeros. Neighboring rows have
identical boundary terms, so the norm of the new column cannot grow. -/
theorem contraction {N : ℕ} {n t q : ℝ} (hn : 0 < n) (unit : t^2+q^2 = 1)
    (x y u v a b : ℕ → ℝ)
    (level : ∀ i < N, u i ^ 2 + v i ^ 2 = 2*n)
    (step : ∀ i < N, 2*n*y i = raised t q (u i) (v i) (x i) (a i) (b i))
    (left : ∀ i < N, a (i+1) = u i*x i)
    (right : ∀ i < N, v (i+1)*x (i+1) = b i)
    (endpoints : a 0 = 0 ∧ x 0 = 0 ∧ a N = 0 ∧ x N = 0) :
    ∑ i ∈ range N, y i ^ 2 ≤ ∑ i ∈ range N, x i ^ 2 := by
  let f : ℕ → ℝ := fun i => transfer n t q (a i) (v i*x i)
  have localBound : ∀ i < N, (2*n)^2*y i^2 ≤ (2*n)^2*x i^2+(f (i+1)-f i) := by
    intro i hi
    dsimp [f]
    rw [left i hi, right i hi, ← mul_pow, step i hi]
    exact (le_add_of_nonneg_right (sq_nonneg _)).trans_eq
      (row unit (level i hi) (x i) (a i) (b i))
  have telescope : ∀ m, ∑ i ∈ range m, (f (i+1)-f i) = f m - f 0 := by
    intro m
    induction m with
    | zero => simp
    | succ m ih => rw [sum_range_succ,ih]; ring
  have h := Finset.sum_le_sum (s := range N) (fun i hi => localBound i (mem_range.mp hi))
  rw [sum_add_distrib, telescope, ← mul_sum, ← mul_sum] at h
  obtain ⟨h₁,h₂,h₃,h₄⟩ := endpoints
  have hzero : f N - f 0 = 0 := by simp [f,transfer,h₁,h₂,h₃,h₄]
  rw [hzero,add_zero] at h
  exact le_of_mul_le_mul_left h (by positivity)

/-- Convert a uniform bound on the local residual into a cumulative bound. -/
theorem accumulate {r : ℕ → ℝ} {e : ℝ} (base : r 0 = 0)
    (next : ∀ k < 1023, r (k+1) ≤ r k + e) {m : ℕ} (hm : m ≤ 1023) :
    r m ≤ (m:ℝ)*e := by
  induction m with
  | zero => simp [base]
  | succ m ih =>
    have h := (next m hm).trans (add_le_add_left (ih (Nat.le_of_succ_le hm)) e)
    rw [Nat.cast_succ,add_mul,one_mul]
    exact h

/-- Splitting the signed operands leaves two nonnegative remainders.
The first is the low part of the cross term divided by the base,
and the second is the omitted low product. -/
theorem split_error {B x y r : ℝ} (hb : 0 < B)
    (hx : 0 ≤ x) (hxl : x < B) (hy : 0 ≤ y) (hyl : y < B)
    (hr : 0 ≤ r) (hrl : r < B) :
    0 ≤ r/B + (x*y)/(B*B) ∧ r/B + (x*y)/(B*B) < 2 := by
  constructor
  · positivity
  · have h₁ : r/B < 1 := (div_lt_one hb).mpr hrl
    have h₂ : x*y/(B*B) < 1 := (div_lt_one (mul_pos hb hb)).mpr
      (mul_lt_mul_of_le_of_lt_of_nonneg_of_pos hxl.le hyl hy hb)
    linarith

end
end N11.PolarStep
#print axioms N11.PolarStep.row
#print axioms N11.PolarStep.contraction
#print axioms N11.PolarStep.accumulate
#print axioms N11.PolarStep.split_error
