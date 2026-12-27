# Power-distance variance

A research project on the variance of powers of Euclidean distance between independent uniform points in convex or centroid-star-shaped bodies. It develops a natural parametric extension of the distance-variance problem discussed in [Stefan Steinerberger's open problems](https://faculty.washington.edu/steinerb/openproblems.pdf).

## Verification status

This release has **90 independently strictly replayed Lean modules (412 named axiom checks), plus 9 historical dependency modules (94 checks)**. These are verified ingredients, not a formal proof of the entire geometric theorem.

- PowerDistanceScalar: exact scalar derivative multiplier algebra, strict monotonicity and positivity of the leading coefficient under a positive variance premise.
- PowerDistanceComparison: actual probability pair-power variance identity (with integrability premises), conditional comparisons under stated cross-moment and energy-sign hypotheses, and normalized scalar consequence.
- PowerDistanceFactorBridge: derivative multiplier identity conditional on the two radial identities and positivity.

- IntervalPowerSigns, IntervalPowerSlope, UniformIntervalPotential: derivative signs, actual normalized uniform interval potential on squared radius, concavity for real q in [1,2] and convexity for q≥2, including continuity at zero and the boundary radius.

- PowerDistanceMeasureScaling: actual similarity scaling of pair-power moments and variance, bounded-distance integrability, positivity from separated positive-mass events. Its normalized comparison still assumes cross-energy and cross-moment comparisons.
- IntervalPotentialMixture: actual nonnegative weighted interval mixtures and Jensen under explicit integrability hypotheses.
- LayerCakeRadius: exact layer-cake/Fubini identity and potential curvature for polynomial projection densities `(1-z²)^k` (k>0), concave q∈[1,2], convex q≥2.

- PowerDistanceCosEnergy, PowerDistanceQuadraticEnergy, PowerDistanceEnergyMixture: actual product-measure signed energy signs for cosine kernels and their integrable mixtures, including squared differences and equal scalar means for the corrected kernel. These are foundational frequency-kernel steps.

- AxialBallPowerProjection: actual finite-dimensional Haar unit-ball axial projection density and curvature.
- BallDirectionMoment: positive homogeneous directional absolute-power moment on the actual unit ball.
- RadialBallPowerPotential: actual unnormalized Haar unit-ball integral `∫ ‖√u e − y‖^q dy`, concave in squared radius u≥0 for real q∈[1,2] and convex for q≥2, all dimensions d≥2, no assumed projection law.

- NormalizedBallPowerPotential, ScaledBallPowerPotential, PowerRadiusLawCross: actual probability-ball potential, rotation/dilation and radial-law cross-moment comparison for q∈[1,2] and 2q∈[2,4]. The cross comparator still requires a supplied radius law, positive integrable scale and four product-integrability hypotheses. Four exact historical p=1 radial-law/Jensen dependency modules are reused and separately counted.
- PowerDistanceFourierScaling, PowerDistanceFourierConvergence, PowerDistanceFourierFubini, PowerDistanceFourierEnergy: actual positive-half-line Fourier representation and scalar signed power energies. For 0<q<2 the energy of zero-mass probability differences is nonpositive, and for 2<q<4 nonnegative when the projected means agree and quadratic moments are integrable. Actual finite q moments suffice; no Fourier/Fubini premises remain. No ambient-dimensional lift claimed yet.

- ClosedStarPowerRadiusLaw: actual closed star-convex positive-volume set at the origin, contained in the unit ball, dimension≥2; true positive radial scale probability law and both cross-moment inequalities to the matching ball, with radial-law and pair-integrability premises eliminated. ConvexGeometryCore is reused historical geometry (43 checkpoints, separately counted). Not a general measurable-star-body theorem.
- PowerVolumeMatch: actual equal-volume radius and probability scaling; transfers the unit-ball variance bound with its second-moment identity to an actual geometric moment-ratio bound, assuming the unit-ball variance comparison.
- PowerDistanceEndpointEnergy: actual scalar q=2 and q=4 signed energy using equal means and finite required moments; q=2 exactly zero, q=4 equals six times the squared second-moment difference.

- PowerDistanceBallDirectionalEnergy, PowerDistanceAmbientEnergy, PowerDistanceAmbientEndpoint: actual finite dimensional (d≥2) real inner-product-space norm signed energy signs, using joint Haar directional integrability/Fubini and the scalar energy endpoints under genuine finite moment and directional equal mean conditions.
- ClosedStarPowerVariance, BoundedClosedStarPowerVariance: actual equal-volume moment-ratio bound for positive-volume bounded closed centered star-convex bodies in arbitrary finite radius, conditional only on explicit bounded-centered energy signs.

- PowerDistanceClosedStarFinal: discharges the sole signed-energy premise using genuine finite moments and zero centroids. The actual closed bounded centroid-star body theorem for d≥2 and all p∈[1,2] gives the equal-volume ball variance strengthened by the p-th power of the centered second moment ratio. It is unconditional within these precise geometric hypotheses. No equality uniqueness, arbitrary measurable star domains, shifted/mixed observables, or sharp stability claims are included in this Lean endpoint.

- TransformedPairCovariance: actual probability pair-observable mixed covariance identities and comparison for nonnegative transforms under explicit cross-moment, integrability and signed-energy hypotheses. This is the general bridge for mixtures, not an unconditional shifted-observable theorem.

- PowerDistanceGaussianFourier, PowerDistanceGaussianEnergy: actual Gaussian Fourier integral and nonnegative signed Gaussian-distance-kernel energy for every positive parameter and arbitrary probability laws on finite-dimensional real inner-product spaces, without moment or equal-mean conditions. This establishes a positive-kernel ingredient, not the shifted/mixed variance theorem.

- PowerBallVariancePositive, PowerClosedStarEquality: actual strict positivity of ball variance for all positive powers; unconditional equal-volume sphere minimum and equality iff agreement almost everywhere for bounded closed centroid-star bodies in d≥2 and p∈[1,2]. Three exact historical moment-deficit dependencies are reused and separately counted. For general star-shaped sets this does not claim literal equality of arbitrary representatives or unbounded/non-star competitors.
- PowerClosedConvexEquality: the actual pure-power minimum has equality if and only if the closed bounded positive-volume centered convex body is literally the equal-volume ball, d≥2, p∈[1,2], with no analytic hypotheses.
- TruncatedSquareSlope, TruncatedSquarePrimitive, TruncatedSquareInterval: actual convexity on u≥0 of the centered interval average of (max(|√u−y|−c,0))², for every interval half-width l>0 and c≥0. The endpoint u=0 is included; the full shifted/mixed ball kernel curvature theorem remains separate.

- IntervalTaylorTransfer: actual Bochner mixtures of centered truncated-square interval averages and affine plus/minus these mixtures give convex/concave centered interval means under explicitly provided integral representations.
- WeightedPotentialResidual and CovarianceLocalTransfer: actual equal-volume set-integral residual bound under pointwise Taylor bounds; exact local covariance coefficient and signed energy correction, explicit error and quantitative near-saturation inequalities. These are conditional analytic/scalar interfaces, not a full sharp geometric stability theorem.

- ShiftedScaleIncrement and ScaleCovarianceDifference: strict scalar scaled increments and actual covariance growth of two shifted positive powers for bounded measurable nonnegative laws with positive-measure unequal independent copies. Shifts may be zero; all positive scales and exponents. Actual geometric ball-law connection is separate.

- WeightedRadialPotentialResidual and LocalPairPotentialBridge: actual equal-volume normalized cross-integral Taylor residual from a supplied ordinary radial boundary derivative, reference radial potential identity, integrability and thin mismatch shell. The exact old slope lemma is reused. This does not as yet verify the derivative for a particular mixed transformed kernel.

- ActualLocalCovariance: exact local covariance expansion for actual pair-observable integrals under the six needed integrability conditions, including the non-discarded product error; quantitative error under explicit moment/residual bounds. No kernel sign, derivative or sharp geometric value is inferred without verification.

- PowerDistanceShiftedLaplaceGroup: actual Laplace representations and signed-energy signs for shifted single power kernels with the explicitly stated moment integrability and (for q∈(1,2)) zero shifted-square energy; reciprocal Gaussian-Laplace kernels have nonnegative energy, and reciprocal product kernels have nonnegative energy with zero squared-distance energy. This is the actual single-kernel/Stieltjes building block, not yet a mixed observable product representation.
- PairObservableMismatchEnergy: actual common-measure cancellation and quadratic bound |E|≤4Cδ² when the excess and missing laws have equal mass δ and the dominating product kernel is bounded by C and integrable. The link to normalized-set decomposition remains separate at this endpoint.

- TaylorThirdIdentity, TruncatedSquareFubini, EvenTruncatedTaylor: actual third-order integral Taylor identity for global C³ functions with zero first derivative at zero; exact even truncated-square representation on |x|≤R; actual interval/Fubini exchange under joint integrability. The full signed curvature criterion is in EvenIntervalCurvature.

- WeightedTruncatedMean: actual convexity for continuous nonnegative weights on finite truncation intervals, with compact product integrability and weighted Fubini proved rather than assumed.
- NormalizedPairMismatch: actual |E|≤4Cδ² for normalized equal-positive-finite-volume restrictions of measurable sets, δ the one-sided relative mismatch mass. Integrability and almost-everywhere kernel bound on the normalized union product are explicit hypotheses.

- EvenIntervalCurvature: actual centered-interval average of any global even C³ function, as a function of squared radius u≥0, is convex if the third derivative is nonnegative on the nonnegative half-line and concave for the opposite sign. The first derivative at zero is separately proved zero for even functions. Taylor identity, integrability, finite weighted Fubini, and Jensen are all proved. Shifted-product derivative signs and higher-dimensional transverse integration remain to be connected.

- ShiftedSliceDerivatives: actual ordinary derivatives through order three for the shifted single-power transverse slice b>0, p∈[1/2,1], and third derivative nonpositive on x≥0; the constant subtracted does not affect derivatives.
- FeynmanScalar and StieltjesScalar: actual positive scalar Feynman gamma/beta integral identity with joint integrability proved for positive inputs and exponents; actual Stieltjes scaling, convergence and positive normalization for 0<q<1. The signed mixed-product integral representation is in ShiftedMixedProductEnergy.
- RadialMomentTaylor: exact local real-power quadratic Taylor coefficient q(q−1)/2 with an arbitrary error ε(x−1)² uniformly in a sufficiently small neighborhood of 1. The relative-volume sharp law still needs its geometric and analytic integration.

- ShiftedMixedSliceSign: actual even C³ transverse slices and exact nonnegative third derivative for products of two centered shifted powers, a,b≥0, common transverse C>0, p,q∈[1/2,1], x≥0. The centered interval and full transverse ball integrations are still separate at this endpoint.

- ShiftedSliceIntervalCurvature: actual shifted single/mixed centered interval averages are concave/convex in squared radius respectively, common transverse C>0, a,b≥0, p,q∈[1/2,1], half-width l>0, with no remaining derivative or integration premise.
- AxialBallTransverse: actual product-ball Fubini and interval cross-sections, zero outside and on the transverse boundary; this module is a geometric integration bridge.
- PositiveKernelMixture and InversePowerEnergy: actual positive-mixture energy preservation with aggregate integrability, and actual inverse-power kernel energy for D²(D+c)^(-q), D=distance², 0≤q≤1, c≥0, with squared/quartic moment integrability, zero quadratic energy and nonnegative quartic energy.
- BoundedShiftedKernelSigns: actual bounded centroid-zero probability laws in d≥2 give the low signed-energy sign of the centered shifted power (a+dist²)^(p/2)−a^(p/2), a≥0, p∈[1,2], without additional moment-integrability or zero-quadratic-energy premises.
- RadialMomentIntegral and RelativeVolumeMoment: the actual probability radial density g with unit mean and explicit integrability and uniform local closeness yields |G−D/d|≤εD and G≥(4/d−4ε)δ² for 0<ε≤1/d, D=E(g−1)² and δ=E|g−1|/2, G=d/(d+2)(E g^(1+2/d)−1). Exact L1/L2 saturation residual is proved. Geometric identification and sharp upper witness still separate.

- ShiftedAxialBallCurvature and ShiftedAmbientBallCurvature: actual transverse integration and exact ambient unnormalized unit-ball Haar potentials, concave for shifted low observable and convex for mixed shifted product in squared radius, all finite-dimensional real inner-product spaces d≥2, a,b≥0, exponents α,β∈[1/2,1]. The exceptional transverse zero point and boundary are treated exactly. No curvature hypothesis remains.
- ActualBallScaleCovariance: genuine covariance for shifted positive powers of pair-distance squared on normalized positive-radius centered balls is strictly increasing in squared radius, for d≥1 and arbitrary positive exponents and nonnegative shifts. Nonconstant actual squared-distance law and unequal independent-copy event are proved.
- ShiftedProductScalar: exact FTC positive two-parameter integral representation for the scalar product of shifted powers centered at zero, with integrability and endpoints for a,b,z≥0 and α,β∈(0,1]. The actual mixed signed-energy combination is in ShiftedMixedProductEnergy.

- MixedInverseEnergy and ShiftedMixedProductEnergy: actual nonnegative signed energy of the mixed product [(a+D)^α−a^α][(b+D)^β−b^β], D=distance², a,b≥0, α,β∈[1/2,1]. Requires explicitly the six squared/quartic product integrabilities, zero signed D energy and nonnegative signed D² energy. All positive integral representations and Fubini are proved. Bounded centered law discharge is in BoundedMixedShiftedEnergy; actual global pair minimum is in ShiftedCovarianceStarMinimum.
- StarRadialVolumeMoment: genuine unit-contained closed star-shaped body with nonzero volume gives μ(K)=∫ρ^d dσ (real masses) and normalized quadratic moment (∫ρ^(d+2)dσ / μ.real K) times the unit-ball quadratic moment, where σ is the actual ball-direction probability and ρ the maximal radial segment. The exact L1 mismatch identity is in StarRadialMismatch.

- BoundedMixedShiftedEnergy: actual bounded centroid-zero probability laws in d≥2, a,b≥0 and p,q∈[1,2], have all three signed pair-energy signs (low F,G nonpositive; product FG nonnegative) with no remaining integrability or second/quartic energy assumption.
- ShiftedScaledBallCurvature: actual arbitrary positive-radius normalized-ball radial potential, continuity and exact scaling; full low concavity and mixed-product convexity in squared radius for d≥2, a,b≥0 and α,β∈[1/2,1], without residual curvature or integration assumptions.

- ObservableRadiusComparison, ObservableCovarianceDilation and ShiftedCovarianceMomentMatched: actual mixed pair cross-moment/radius-law comparison and moment-matched covariance inequality, using the now established energy and curvature signs for a,b≥0,p,q∈[1,2].
- BoundedStarRadiusLaw and **ShiftedCovarianceStarMinimum**: the actual global theorem for **arbitrary bounded closed positive-volume centroid-zero star-shaped bodies** in d≥2 and all nonnegative shifts a,b and p,q∈[1,2]. The positive-radius equal-volume centered ball minimizes the actual covariance of the two shifted distance observables; equality iff agreement almost everywhere with that ball. For bounded closed centered convex bodies, equality iff literal set equality. No unverified signed kernel, radial law or analytic curvature premise remains. This is the complete pair-covariance family; the arbitrary finite positive parameter mixture is proved in ShiftedMixtureMinimum. Sharp local stability is separate.
- StarRadialMismatch: actual unit-ball directional probability, radial volume for zero or positive masses, radial truncation under ball intersection, and exact equal-volume L1 identity ∫|ρ^d−a^d|=2μ_unit(K\B_a) for closed star sets contained in unit ball and matching ball radius 0<a≤1. The normalized relative-volume moment coefficient and upper witnesses are separate.

- ActualRelativeVolumeMoment and ActualRelativeVolumeShell: all geometric integrability, mean, relative mismatch and normalized moment identities are proved for closed unit-contained equal-volume star bodies. Under sufficiently small concentric ball-shell proximity, the actual dimensionless second-moment deficit satisfies G≥(4/d−4ε)δ², d≥1, matching ball radius 0<a≤1, 0<ε≤1/d. No radial-density closeness hypothesis remains in the shell endpoint; this is a moment lower bound, not yet the covariance sharp lower/upper theorem.
- ObservableMixture: exact variance identity for jointly measurable uniformly bounded observable families on a probability space and a finite parameter measure, expressed as the double integral of actual centered covariances. Integrability and all Fubini steps are proved, including the updated obsCov_integrable theorem; the prior one-check version is preserved in commit 3b6899ad12edbab584e1e7131803aafb66e8bc1b.

- LocalMomentIncrementControl: actual moment increment and covariance lower bound under explicit boundary residual, mismatch energy, and signed-energy hypotheses.
- ShiftedBoundaryDerivative: actual pointwise first derivative of a shifted distance power and uniform scalar domination on bounded positive-base arguments, p∈[1/2,1] in the squared-distance exponent convention. Differentiation under the ball integral remains separate.

- ShiftedMixture: actual arbitrary finite parameter measure on the compact rectangle [0,L]×[1,2] (L≥0), exact variance of the centered shifted-distance mixture as double-integrated pair covariance on a bounded pair-distance law, all joint integrability derived from measurable clipped observables and almost everywhere equality.

- **ShiftedMixtureMinimum:** the full actual global minimum and equality characterization for **every finite nonzero positive parameter measure λ on [0,L]×[1,2]**, L≥0, including non-atomic measures. For F(r)=∫[(a+r²)^(p/2)−a^(p/2)] dλ(a,p), the normalized-volume pair-distance variance is minimized by the equal-volume centered ball for any bounded closed positive-volume centroid-zero star body in d≥2. Equality iff a.e. agreement with the ball, or literal equality for closed centered convex bodies. Actual compact-mixture integrability, Fubini, covariance averaging and strict positivity for nonzero parameter mass are proved. No unresolved analytic or radial law assumptions remain.

The two sharp stability laws and saturation witnesses remain under development; no claim of full Lean verification, historical priority or journal acceptance is made. The project is developed with AI assistance and uses independent exact-source machine replay, not peer review. Some exact prior p=1 radial-law dependencies are reused with provenance clearly separated; the previous p=1 result itself is not claimed as new.

Sources use MIT; proof exposition uses CC BY 4.0. Lean 4.33.1 and exact Mathlib commit pinned in this repository. With pinned external dependency libraries prepared, run replay.sh with MATHLIB_PACKAGES pointing to their directory. It verifies source and receipt hashes and recompiles each module with warnings as errors in a new clean directory.
