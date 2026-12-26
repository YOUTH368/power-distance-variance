# Power-distance variance

A research project on the variance of powers of Euclidean distance between independent uniform points in convex or centroid-star-shaped bodies. It develops a natural parametric extension of the distance-variance problem discussed in [Stefan Steinerberger's open problems](https://faculty.washington.edu/steinerb/openproblems.pdf).

## Verification status

This release has **fifteen independently strictly replayed Lean modules (105 named axiom checks)**. These are verified ingredients, not a formal proof of the entire geometric theorem.

- PowerDistanceScalar: exact scalar derivative multiplier algebra, strict monotonicity and positivity of the leading coefficient under a positive variance premise.
- PowerDistanceComparison: actual probability pair-power variance identity (with integrability premises), conditional comparisons under stated cross-moment and energy-sign hypotheses, and normalized scalar consequence.
- PowerDistanceFactorBridge: derivative multiplier identity conditional on the two radial identities and positivity.

- IntervalPowerSigns, IntervalPowerSlope, UniformIntervalPotential: derivative signs, actual normalized uniform interval potential on squared radius, concavity for real q in [1,2] and convexity for q≥2, including continuity at zero and the boundary radius.

- PowerDistanceMeasureScaling: actual similarity scaling of pair-power moments and variance, bounded-distance integrability, positivity from separated positive-mass events. Its normalized comparison still assumes cross-energy and cross-moment comparisons.
- IntervalPotentialMixture: actual nonnegative weighted interval mixtures and Jensen under explicit integrability hypotheses.
- LayerCakeRadius: exact layer-cake/Fubini identity and potential curvature for polynomial projection densities `(1-z²)^k` (k>0), concave q∈[1,2], convex q≥2.

- PowerDistanceCosEnergy, PowerDistanceQuadraticEnergy, PowerDistanceEnergyMixture: actual product-measure signed energy signs for cosine kernels and their integrable mixtures, including squared differences and equal scalar means for the corrected kernel. These do not yet establish the Fourier representation of the distance-power kernel.

- AxialBallPowerProjection: actual finite-dimensional Haar unit-ball axial projection density and curvature.
- BallDirectionMoment: positive homogeneous directional absolute-power moment on the actual unit ball.
- RadialBallPowerPotential: actual unnormalized Haar unit-ball integral `∫ ‖√u e − y‖^q dy`, concave in squared radius u≥0 for real q∈[1,2] and convex for q≥2, all dimensions d≥2, no assumed projection law.

The probability normalization, star-body radius mixture, actual distance-power Fourier kernel representation, general-power variance comparison and sharp geometric stability steps are under development; no claim of full Lean verification, historical priority or journal acceptance is made. The project is developed with AI assistance and uses independent exact-source machine replay, not peer review. Prior p=1 work is maintained separately and not duplicated here.

Sources use MIT; proof exposition uses CC BY 4.0. Lean 4.33.1 and exact Mathlib commit pinned in this repository. With pinned external dependency libraries prepared, run replay.sh with MATHLIB_PACKAGES pointing to their directory. It verifies source and receipt hashes and recompiles each module with warnings as errors in a new clean directory.
