import N11.ResponseMargin
import N11.HarmonicTail

/-!
# N11 proof audit

The first two theorems concern the Born probabilities of the original state.
The tangent-frame proof covers every positive Legendre degree. The final
bound still requires the response identity and coefficient estimates.
The numerical verifier and spherical projection integrals are external.
-/
#print axioms N11.WernerLocality.certified
#print axioms N11.WernerLocality.povm_le
#print axioms N11.HarmonicTail.chain
#print axioms N11.HarmonicTail.charge
#print axioms N11.HarmonicTail.propagation
#print axioms N11.HarmonicTail.step_bound
#print axioms N11.WernerBound.rounding
#print axioms N11.WernerBound.transfer
#print axioms N11.TangentScore.unit
#print axioms N11.TangentScore.central
#print axioms N11.TangentScore.variation
#print axioms N11.TangentScore.frame
#print axioms N11.TangentScore.Features.first
#print axioms N11.TangentScore.Features.mixed
#print axioms N11.TangentScore.angular_sum
#print axioms N11.TangentScore.zonal_score
#print axioms N11.TangentScore.equation
#print axioms N11.TangentScore.derivatives
#print axioms N11.TangentScore.recurrence
#print axioms N11.TangentScore.proj_gradient
#print axioms N11.TangentScore.weighted
#print axioms N11.TangentScore.raise_gram
#print axioms N11.TangentScore.gram
#print axioms N11.TangentScore.legendre_score
#print axioms N11.TangentScore.optimum
#print axioms N11.TangentScore.certificate
#print axioms N11.TangentScore.transfer
#print axioms N11.TangentScore.average_local
#print axioms N11.TangentScore.response_bound
#print axioms N11.TangentScore.improvement
#print axioms N11.TangentScore.reciprocal
#print axioms N11.TangentScore.certified_response
