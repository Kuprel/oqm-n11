import N11.Average.Signs

/-!
# Free sign patterns on a grid of cells

A cell pattern gives one sign to each cell of the open northern half
sphere, where a cell is a height band times one of 2N longitude sectors.
The southern half is minus the reflection of the northern half and the
equator gets zero. Such a function is measurable, bounded and exactly
odd, whatever the signs are.
-/
namespace N11.TangentScore
open GrothendieckThree MeasureTheory Set
noncomputable section

/-- The cell of a point: a height band out of H on [0,1) and a longitude sector out of 2N. -/
def cell (H N : ℕ) (x : Dir) : ℤ × ℤ :=
  (⌊x.val 2*H⌋, round (longitude x*N/Real.pi) % (2*N))

theorem cell_measurable (H N : ℕ) : Measurable (cell H N) := by
  have r : Measurable fun x => round (longitude x*N/Real.pi) := by
    simp only [round_eq]
    exact Int.measurable_floor.comp
      (((longitude_measurable.mul_const _).div_const _).add_const _)
  have z : Measurable fun x : Dir => x.val 2 := (measurable_pi_apply 2).comp measurable_subtype_coe
  have m : Measurable fun j : ℤ => j % (2*N) := measurable_from_top
  exact (Int.measurable_floor.comp (z.mul_const _)).prodMk (m.comp r)

/-- The sign on the northern half, with no condition on the pattern. -/
def north (H N : ℕ) (s : ℤ × ℤ → Bool) (x : Dir) : ℝ :=
  if 0 < x.val 2 then (if s (cell H N x) then 1 else -1) else 0

/-- The odd continuation to the whole sphere. -/
def pattern (H N : ℕ) (s : ℤ × ℤ → Bool) (x : Dir) : ℝ :=
  north H N s x - north H N s (act flip x)

theorem flip_flip (x : Dir) : act flip (act flip x) = x := by
  apply Subtype.ext
  funext i
  rw [flip_val, flip_val, neg_neg]

theorem north_measurable (H N : ℕ) (s : ℤ × ℤ → Bool) : Measurable (north H N s) := by
  have z : Measurable fun x : Dir => x.val 2 := (measurable_pi_apply 2).comp measurable_subtype_coe
  have b : Measurable fun c : ℤ × ℤ => if s c then (1:ℝ) else -1 := measurable_of_countable _
  exact Measurable.ite (measurableSet_lt measurable_const z) (b.comp (cell_measurable H N))
    measurable_const

theorem flip_measurable : Measurable fun x : Dir => act flip x := by
  refine Measurable.subtype_mk (measurable_pi_iff.mpr fun i => ?_)
  have e : (fun x : Dir => (act flip x).val i) = fun x : Dir => -x.val i :=
    funext fun x => flip_val x i
  exact e ▸ ((measurable_pi_apply i).comp measurable_subtype_coe).neg

theorem pattern_measurable (H N : ℕ) (s : ℤ × ℤ → Bool) : Measurable (pattern H N s) :=
  (north_measurable H N s).sub ((north_measurable H N s).comp flip_measurable)

theorem pattern_odd (H N : ℕ) (s : ℤ × ℤ → Bool) : Odd (pattern H N s) := by
  intro x
  simp only [pattern, flip_flip, neg_sub]

theorem pattern_bound (H N : ℕ) (s : ℤ × ℤ → Bool) (x : Dir) : |pattern H N s x| ≤ 1 := by
  have f : (act flip x).val 2 = -x.val 2 := flip_val x 2
  unfold pattern north
  rw [f]
  split_ifs <;> first | linarith | norm_num

end
end N11.TangentScore
