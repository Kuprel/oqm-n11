import N11.MomentVisibility

/-! Two series for projective Werner visibility. The first group audits the
scalar and algebraic steps in the spherical construction. Its geometric
hypotheses are stated in the note. The second group includes the grid
and all estimates needed for a separate rational determinant formula. -/
#print axioms N11.VisibilitySeries.det_min
#print axioms N11.VisibilitySeries.loss_bound
#print axioms N11.VisibilitySeries.enclose_det
#print axioms N11.VisibilitySeries.increasing
#print axioms N11.VisibilitySeries.remainder
#print axioms N11.VisibilitySeries.series

/-! The rational-grid determinant series does not require the geometric hypotheses. -/
#print axioms N11.BellMoments.dets_positive
#print axioms N11.BellMoments.quotient_eq
#print axioms N11.MomentVisibility.enclosure
#print axioms N11.MomentVisibility.exact_series
#print axioms N11.MomentVisibility.positive_increment
#print axioms N11.MomentVisibility.truncation
#print axioms N11.MomentVisibility.locality
#print axioms N11.MomentVisibility.endpoint
#print axioms N11.MomentVisibility.povm_upper
