import N11.Cells.Signs
import N11.Wide.Identity
import N11.AllDirections

/-!
# The endpoint from free cell patterns

Three numerical bounds on the explicit coefficients of one finite
mixture remain as hypotheses. Everything else is proved, including the
step to all directions.

The theorems hold for any such mixture. The certificate is the case
H = 512, N = 1024 with one index for each of its 461 pairs and 12
latitudes. Its patterns are in cells/patterns.txt.xz, not in Lean.
-/
namespace N11.TangentScore
open GrothendieckThree MeasureTheory WernerLocality Set
noncomputable section

def cellEndpoint : ℝ := 691983842665865390048915 / 10^24

theorem cell_improvement : wideEndpoint < cellEndpoint := by
  norm_num [wideEndpoint, cellEndpoint]

/-- The three inequalities that `verify_cells.py` checks for the certificate. -/
structure CellBounds (m : Mixture) : Prop where
  first : 691984116372765256466749 / (10:ℝ)^24 ≤ m.coeff 4000 rotationWeight 1
  low : ∑ k : Terms, (if degree k ≤ 2047 then |m.coeff 4000 rotationWeight (degree k)| else 0) ≤
    214100648803761501 / (10:ℝ)^24
  high : ∑ k : Terms, (if degree k ≤ 2047 then 0 else |m.coeff 4000 rotationWeight (degree k)|) ≤
    59606251062656333 / (10:ℝ)^24

theorem cell_certificate (m : Mixture) (odd : ∀ k, Odd (m.right k)) (bounds : CellBounds m) :
    ProjectorLocal (NoisyBell.state cellEndpoint) ∧ cellEndpoint ≤ projectiveVisibility ∧
      K < (1445120447:ℝ)/10^9 := by
  have pos : 0 < cellEndpoint := by norm_num [cellEndpoint]
  have split : ∑ k : Terms, |m.coeff 4000 rotationWeight (degree k)| =
      ∑ k : Terms, (if degree k ≤ 2047 then |m.coeff 4000 rotationWeight (degree k)| else 0) +
      ∑ k : Terms, (if degree k ≤ 2047 then 0 else |m.coeff 4000 rotationWeight (degree k)|) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ => by split_ifs <;> simp
  have margin : cellEndpoint + ∑ k : Terms, |m.coeff 4000 rotationWeight (degree k)| ≤
      m.coeff 4000 rotationWeight 1 := by
    rw [split]
    refine (add_le_add le_rfl (add_le_add bounds.low bounds.high)).trans (le_trans ?_ bounds.first)
    norm_num [cellEndpoint]
  obtain ⟨locality, lower⟩ := mixture_bound pos.le m odd rotationWeight rotation_mass margin
  refine ⟨locality, lower, ?_⟩
  rw [certified.1] at lower
  have le : K ≤ 1 / cellEndpoint := by
    rw [le_div_iff₀ pos, mul_comm]
    exact (le_div_iff₀ (zero_lt_one.trans_le K_bounds.1)).mp lower
  exact le.trans_lt (by norm_num [cellEndpoint])

/-- A mixture given by weights, latitudes and arbitrary cell patterns. -/
def cellMixture {ι : Type} [Fintype ι] (H N : ℕ) (weight height : ι → ℝ)
    (left right : ι → ℤ × ℤ → Bool) (nonneg : ∀ k, 0 ≤ weight k) (total : ∑ k, weight k = 1)
    (mem : ∀ k, height k ∈ Icc (-1:ℝ) 1) : Mixture where
  Index := ι
  weight := weight
  height := height
  left k := pattern H N (left k)
  right k := pattern H N (right k)
  weight_nonneg := nonneg
  weight_sum := total
  height_mem := mem
  left_measurable k := pattern_measurable H N (left k)
  right_measurable k := pattern_measurable H N (right k)
  left_bound k := pattern_bound H N (left k)
  right_bound k := pattern_bound H N (right k)

/-- The endpoint for cell patterns: one local model for all directions, from three bounds. -/
theorem pattern_certificate {ι : Type} [Fintype ι] (H N : ℕ) (weight height : ι → ℝ)
    (left right : ι → ℤ × ℤ → Bool) (nonneg : ∀ k, 0 ≤ weight k) (total : ∑ k, weight k = 1)
    (mem : ∀ k, height k ∈ Icc (-1:ℝ) 1)
    (bounds : CellBounds (cellMixture H N weight height left right nonneg total mem)) :
    (cellEndpoint ≤ projectiveVisibility ∧ K < (1445120447:ℝ)/10^9) ∧
    ∃ μ : ProbabilityMeasure AllDirections.Signs, ∀ (x y : Dir) (a b : Bool),
      (μ : Measure AllDirections.Signs).real {s | s.1 x = a ∧ s.2 y = b} =
        born (NoisyBell.state cellEndpoint) (WernerLocality.spin ∘ fun _ : Fin 1 => x)
          (WernerLocality.spin ∘ fun _ : Fin 1 => y) 0 0 a b := by
  have h := cell_certificate _ (fun k => pattern_odd H N (right k)) bounds
  exact ⟨h.2, AllDirections.born_model (by norm_num [cellEndpoint]) h.1⟩

end
end N11.TangentScore

#print axioms N11.TangentScore.pattern_odd
#print axioms N11.TangentScore.cell_improvement
#print axioms N11.TangentScore.cell_certificate
#print axioms N11.TangentScore.pattern_certificate
