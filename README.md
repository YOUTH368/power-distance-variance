# Power-distance variance

A research project on the variance of powers of Euclidean distance between independent uniform points in convex or centroid-star-shaped bodies. It develops a natural parametric extension of the distance-variance problem discussed in [Stefan Steinerberger's open problems](https://faculty.washington.edu/steinerb/openproblems.pdf).

## Verification status

This initial release has **six independently strictly replayed Lean modules (46 named axiom checks)**. These are verified ingredients, not a formal proof of the entire geometric theorem.

- PowerDistanceScalar: exact scalar derivative multiplier algebra, strict monotonicity and positivity of the leading coefficient under a positive variance premise.
- PowerDistanceComparison: actual probability pair-power variance identity (with integrability premises), conditional comparisons under stated cross-moment and energy-sign hypotheses, and normalized scalar consequence.
- PowerDistanceFactorBridge: derivative multiplier identity conditional on the two radial identities and positivity.

- IntervalPowerSigns, IntervalPowerSlope, UniformIntervalPotential: derivative signs, actual normalized uniform interval potential on squared radius, concavity for real q in [1,2] and convexity for q≥2, including continuity at zero and the boundary radius.

The ambient-ball projection mixture, general-power geometric and kernel-energy steps are under development; no claim of full Lean verification, historical priority or journal acceptance is made. The project is developed with AI assistance and uses independent exact-source machine replay, not peer review. Prior p=1 work is maintained separately and not duplicated here.

Sources use MIT; proof exposition uses CC BY 4.0. Lean 4.33.1 and exact Mathlib commit pinned in this repository. With pinned external dependency libraries prepared, run replay.sh with MATHLIB_PACKAGES pointing to their directory. It verifies source and receipt hashes and recompiles each module with warnings as errors in a new clean directory.
