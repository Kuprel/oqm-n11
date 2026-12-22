import Mathlib

/-!
# Polygon weights and the small-moment case of N11

Index n refers to odd degree 2n+1. The functions p and q are the
energies of (f+g)/2 and (f-g)/2. The polygon estimate and coefficient
bounds come from the finite maximizations and the Legendre enclosures.
-/

namespace N11.PolygonMoment
noncomputable section
open MeasureTheory

theorem split (x y : ℝ) :
    ((x + y) / 2)^2 + ((x - y) / 2)^2 = (x^2 + y^2) / 2 ∧
    ((x + y) / 2)^2 - ((x - y) / 2)^2 = x * y := by
  constructor <;> ring

theorem averaged {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {s : Ω → ℝ} {C : ℝ}
    (hs : Integrable s μ) (bound : ∀ z, s z ≤ C) :
    (∫ z, s z ∂μ) ≤ C := by
  simpa using integral_mono hs (integrable_const C) bound

theorem compare {p q a b c : ℕ → ℝ} {E B C ε T : ℝ}
    (hp : ∀ n, 0 ≤ p n) (hq : ∀ n, 0 ≤ q n)
    (mass : HasSum (fun n => p n + q n) 1)
    (polygons : HasSum (fun n => a n * p n + b n * q n) E)
    (score : HasSum (fun n => c n * (p n - q n)) B)
    (price : E ≤ C) (small : p 0 ≤ T)
    (first : c 0 = 1) (neg : -1 ≤ b 0) (slack : 0 ≤ ε)
    (positive : 0 ≤ 1 - a 0 - ε)
    (plus : ∀ n, n ≠ 0 → c n - a n ≤ ε)
    (minus : ∀ n, n ≠ 0 → -c n - b n ≤ ε) :
    B ≤ C + ε + (1 - a 0 - ε) * T := by
  let k := 1 - a 0 - ε
  have st : HasSum (fun n : ℕ => if n = 0 then k * p 0 else 0) (k * p 0) :=
    hasSum_ite_eq 0 (k * p 0)
  have point (n : ℕ) : c n * (p n - q n) ≤
      a n * p n + b n * q n + ε * (p n + q n) + (if n = 0 then k * p 0 else 0) := by
    by_cases h : n = 0
    · subst n
      rw [if_pos rfl, first]
      unfold k
      linarith only [mul_le_mul_of_nonneg_right neg (hq 0), mul_nonneg slack (hq 0)]
    · rw [if_neg h]
      linarith only [mul_le_mul_of_nonneg_right (plus n h) (hp n),
        mul_le_mul_of_nonneg_right (minus n h) (hq n)]
  have result := hasSum_le point score ((polygons.add (mass.mul_left ε)).add st)
  unfold k at result
  linarith only [price, result, mul_le_mul_of_nonneg_left small positive]

end
end N11.PolygonMoment

#print axioms N11.PolygonMoment.split
#print axioms N11.PolygonMoment.averaged
#print axioms N11.PolygonMoment.compare
