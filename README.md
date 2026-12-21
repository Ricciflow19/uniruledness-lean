# Uniruledness and the sign of total scalar curvature in Lean

A Lean 4 project for the formalization of Zehao Sha and Jian Wang's
[*Uniruledness and the sign of total scalar curvature*](https://arxiv.org/html/2609.26640v1).
The two main counterexample theorems are checked on the
[`verified-formalization` branch](https://github.com/Ricciflow19/uniruledness-lean/tree/verified-formalization).

## Checked main results

- [`NormalizationFermatMainTheorem.lean`](Uniruledness/AbelianCover/NormalizationFermatMainTheorem.lean)
  contains `exists_normalizationFermat_counterexample`. In every complex
  dimension $n \geq 3$, the concrete example is a smooth, connected,
  projective scheme with the native complex product manifold, a dominant
  rational projective-line family, and a genuine smooth Riemannian metric
  of everywhere positive scalar curvature. Its Kähler cone is nonempty.
  The normalized canonical intersection is positive on every Kähler
  class. Every Kähler form determines a native smooth Riemannian metric
  with strictly negative total scalar curvature and a negative scalar point.
- [`NormalizationCoreTopologicalTheorem.lean`](Uniruledness/AbelianCover/NormalizationCoreTopologicalTheorem.lean)
  contains `normalization_core_counterexample`. The original threefold
  is simply connected, has no compatible Spin covering for any native
  continuous Riemannian metric, and admits a smooth PSC metric. Every
  Kähler form determines a native metric with negative Levi–Civita scalar
  curvature somewhere.
- [`NormalizationOneOneDimension.lean`](Uniruledness/AbelianCover/NormalizationOneOneDimension.lean)
  proves the unconditional dimension $29$ of the real degree-two
  de Rham space of type $(1,1)$.
- [`NormalizationFermatKahlerTotalScalarIdentity.lean`](Uniruledness/AbelianCover/NormalizationFermatKahlerTotalScalarIdentity.lean)
  proves the total scalar curvature identity with the canonical
  intersection, including its factor $-4\pi/(n-1)!$.
  [`NormalizationFermatKahlerRicciTrace.lean`](Uniruledness/AbelianCover/NormalizationFermatKahlerRicciTrace.lean)
  identifies the negative scalar coefficient with the real Ricci trace.
  [`NormalizationFermatNativeKahlerObstruction.lean`](Uniruledness/AbelianCover/NormalizationFermatNativeKahlerObstruction.lean)
  and [`NormalizationNativeKahlerMetricObstruction.lean`](Uniruledness/AbelianCover/NormalizationNativeKahlerMetricObstruction.lean)
  realize the Kähler forms as metrics on the actual tangent bundle and
  use the same native scalar curvature convention as the PSC construction.

The uniruledness clause uses the explicit dominant rational projective-line
family. The original canonical cube has the pulled-back Cartier correction,
and its finite pushforward is separated from the closure of the effective
pushforward cone. It also lies outside the closed real effective Weil
cone in the canonical module topology on the Weil class group. The paper
cites the general BDPP equivalence. The full geometric Chow-ring and
all-curve cone comparisons remain separate roadmap objectives.

[Actions run 50737918404](https://github.com/Ricciflow19/uniruledness-lean/actions/runs/50737918404)
at commit `e996ea80d33894606bf5a0e336a48e084f229732` completed the full
Lean build and checked the axioms of 5,220 distinct AbelianCover declarations.
The checked declarations use only `propext`, `Classical.choice`, and `Quot.sound`.
Run `lake build` and `lake env lean .github/lean-axiom-audit.lean` to reproduce the checks.

## First milestone

[The initial objective](objectives/appendix-a.md) covers the rays, maximal cones,
and determinant calculation in (35)–(36). The library also checks the feasible
facet triples and minimal nonfaces in degrees two and three. It computes the
divisor coordinates in (37) and proves that the divisor lattice modulo
characters has the stated integral basis. The twelve normalized wall
relations give the six numerical curve classes in (40). Lean checks the
strict dual inequalities of (41) over rational classes.

The paper's
[Python verifier](https://github.com/Ricciflow19/toric-3fold) provides independent
arithmetic checks. The [Appendix A.3 calculations](objectives/appendix-a-intersections.md)
derive the cubic intersection table and (43)–(44) from the numerical
relations and the normalization deg(D₂D₃D₅) = 1. Appendix A.4 includes the
nonface (0, 5), the numerical inequalities on the rational chamber, the
negative D₁ coefficient of 3L, and the two wall-curve congruences in (S3).

## The toric scheme in Appendix A

[`ToricScheme.lean`](Uniruledness/AppendixA/ToricScheme.lean) constructs the
scheme by gluing the spectra of the character monoid algebras. Each of the eight
maximal-cone charts is the spectrum of a polynomial ring in three variables.
Passing to a face localizes at a monomial. The maximal charts cover the glued
scheme, and two chart points are identified exactly when they come from the
chart of the common face. The construction works over any commutative ring.

[`BoundaryDivisors.lean`](Uniruledness/AppendixA/BoundaryDivisors.lean) constructs
the six ray boundaries as reduced closed subschemes. Over a domain, each meets
a maximal chart in a coordinate hyperplane if the chart contains its ray and
is empty there otherwise. The local equations are nonzerodivisors. A set of
boundary components has a common point precisely when their rays lie in a
common cone, so the five minimal nonfaces give empty intersections.

[`WallCurves.lean`](Uniruledness/AppendixA/WallCurves.lean) constructs the twelve
wall curves as reduced intersections of boundary divisors. Over a domain, each
curve is covered by the two adjacent affine-line charts. Their overlap is the
principal open of the affine-line coordinate. On the common face, the two
coordinates restrict to reciprocal monomials, and each wall-ray equation has
the transition exponent computed by the normalized wall relation.

[`WallDegrees.lean`](Uniruledness/AppendixA/WallDegrees.lean) computes the degree
of each restricted boundary in its two-chart Cartier presentation. The dual
frames have Laurent monomial transition on the common open. The sum of the
orders in the two coordinates is independent of the section invertible on that
open and equals the wall coefficient. Applying this to `P`, `Q`, and `H`
recovers the six numerical classes in (40).

The constants on the affine charts give the structure morphism to the spectrum
of the base ring. [`BoundaryIntersections.lean`](Uniruledness/AppendixA/BoundaryIntersections.lean)
constructs scheme-theoretic intersections using the sum of the boundary ideals.
The chart restrictions are the corresponding coordinate quotients. Over a
domain these intersections are reduced, and the two-ray intersections of the
walls recover the closed wall curves. A set of rays outside the fan has empty
scheme-theoretic intersection.

[`FixedIntersections.lean`](Uniruledness/AppendixA/FixedIntersections.lean) identifies
each maximal-cone intersection with the base scheme. The normalization
at the cone `(2, 3, 5)` has length one over a field. The arithmetic cubic agrees
with these intersections for triples of distinct boundaries and with the
restriction degrees for mixed products along the wall curves.

[`WallPairing.lean`](Uniruledness/AppendixA/WallPairing.lean) proves that the
degree of any integral boundary combination on the wall curves factors through
`P`, `Q`, and `H`. The degrees vanish on every wall precisely for character
divisors. The rational cone generated by the twelve wall classes is the
nonnegative orthant.

## The integral fan quotient and Cartier sections

[`ChowPresentation.lean`](Uniruledness/AppendixA/ChowPresentation.lean)
constructs the integral quotient by the five relations in (42), expressed
in `P, Q, H`. The reduction and matrix certificate in
[`ChowBasis.lean`](Uniruledness/AppendixA/ChowBasis.lean)
give the additive basis `1, P, Q, H, P², PH, H², P²H`.
[`ChowIntersections.lean`](Uniruledness/AppendixA/ChowIntersections.lean)
identifies the degree of multiplication with the intersection cubic and
compares it with the wall restriction degrees. The normalization
`D₂D₃D₅` is the basis element `P²H`.

[`CartierTransitions.lean`](Uniruledness/AppendixA/CartierTransitions.lean)
gives the local Cartier characters, their transition units, and the
cocycle on common faces. In
[`ToricSections.lean`](Uniruledness/AppendixA/ToricSections.lean),
compatible functions in these frames correspond to Laurent polynomials
whose weights satisfy the six divisor inequalities.
[`EffectiveDivisors.lean`](Uniruledness/AppendixA/EffectiveDivisors.lean)
uses a nonzero weight to find an effective invariant representative and
computes its class in the basis `D₀, D₁, D₃`.

[`ChartGeneration.lean`](Uniruledness/AppendixA/ChartGeneration.lean)
shows that the weaker wall inequalities are equivalent to the existence
of a generating section on every chart.
[`AdmissibilityBridges.lean`](Uniruledness/AppendixA/AdmissibilityBridges.lean)
applies the Cartier frames to `H` and `D₀`, computes the real inequalities
for the boundary and wall generators, and identifies the geometric wall
degrees in (S3).

## Cartier classes on the maximal-chart cover

Over an integral domain, [`ChartUnits.lean`](Uniruledness/AppendixA/ChartUnits.lean)
shows that a unit of a face ring is a scalar unit times a character that
vanishes on the rays of the face. In
[`CartierCocycles.lean`](Uniruledness/AppendixA/CartierCocycles.lean), the
transition exponents recover an invariant divisor and the scalar ratios
specify a change of chart frames. The quotient by changes of frame has
three integral coordinates, and tensor products add those coordinates.
See [`CartierClasses.lean`](Uniruledness/AppendixA/CartierClasses.lean).

[`ToricOpens.lean`](Uniruledness/AppendixA/ToricOpens.lean) identifies each
common face with the scheme pullback of the two maximal charts. The
empty-face chart is open and dense. The glued scheme is integral over an
integral domain.

[`CocycleSections.lean`](Uniruledness/AppendixA/CocycleSections.lean) transports
sections across changes of frame. A class that admits a nonzero section has
an effective representative supported on `D₀, D₁, D₃`. The wall degrees
are nonnegative exactly when each chart has a global section generating
the frame on that chart.
[`ToricCocycleCones.lean`](Uniruledness/AppendixA/ToricCocycleCones.lean) identifies
the corresponding real cones of chart-trivialized classes.

[`AffinePicard.lean`](Uniruledness/AppendixA/AffinePicard.lean) proves that an
invertible module on a maximal chart is free of rank one over a factorial
base. The affine module–sheaf correspondence gives a trivialization when
the global sections of a quasi-coherent sheaf form an invertible module.
[`StructureSheafUnits.lean`](Uniruledness/AppendixA/StructureSheafUnits.lean)
identifies automorphisms of the structure module with global units.
[`ToricSmooth.lean`](Uniruledness/AppendixA/ToricSmooth.lean) proves that the
structure morphism is quasi-compact and smooth of relative dimension three.

[`RestrictionUnits.lean`](Uniruledness/AppendixA/RestrictionUnits.lean) shows
that restricting a structure-module automorphism pulls back its unit.
[`ChartFrames.lean`](Uniruledness/AppendixA/ChartFrames.lean) constructs the
unit comparing two maximal-chart frames on a common face and proves the
composition law for three frames on that face.
[`ToricFrameCocycle.lean`](Uniruledness/AppendixA/ToricFrameCocycle.lean) checks
compatibility with smaller faces, giving the cocycle of a module with
maximal-chart frames. [`ToricFrameClasses.lean`](Uniruledness/AppendixA/ToricFrameClasses.lean)
shows that its three Cartier coordinates are independent of the frames.
[`AffineRankOne.lean`](Uniruledness/AppendixA/AffineRankOne.lean) checks
invertibility on a principal-open cover. The affine section comparison in
[`AffineSheafLocalization.lean`](Uniruledness/AppendixA/AffineSheafLocalization.lean)
applies that criterion to locally trivial rank-one modules.
[`ToricLineBundles.lean`](Uniruledness/AppendixA/ToricLineBundles.lean) thus
assigns Cartier coordinates to line bundles over a field and proves that
isomorphic line bundles have the same coordinates. Its transition unit
`unit i j` transports section coordinates from chart `j` to chart `i`.
[`ToricGeometricSections.lean`](Uniruledness/AppendixA/ToricGeometricSections.lean)
embeds global sections into compatible chart sections. A line bundle whose
Cartier coordinates equal those of `3L` therefore has only the zero global
section.
[`ToricSectionGluing.lean`](Uniruledness/AppendixA/ToricSectionGluing.lean)
glues every compatible family to a unique global section. Thus a geometric
line bundle has a nonzero global section exactly when its three effective
coordinates are nonnegative.
[`ToricTriviality.lean`](Uniruledness/AppendixA/ToricTriviality.lean) proves
that a geometric line bundle has zero Cartier coordinates exactly when it
is trivial. The proof glues a family of chart generators and checks the
resulting trivialization on the open cover.
[`ToricCocycleDescent.lean`](Uniruledness/AppendixA/ToricCocycleDescent.lean)
constructs the module of compatible sections for a prescribed cocycle as
the kernel of the difference of two restriction maps. Sections over any
open are the families satisfying the transition equations on that open.
Over an open contained in one maximal chart, projection to that chart
identifies these families with sections of the structure module.
Consequently the glued module has a frame on each maximal chart.
Restricting these frames to common faces recovers the prescribed
transition cocycle. A module equipped with frames on the maximal charts
is isomorphic to the module glued from its transitions.

[`ToricDescendedLineBundles.lean`](Uniruledness/AppendixA/ToricDescendedLineBundles.lean)
proves that these modules are quasi-coherent and locally free of rank one.
Over a field, the Cartier coordinates give a bijection between
geometric line-bundle isomorphism classes and integral triples.
The descended line bundle of class `3L` has only the zero global section.

[`ToricGeometricCones.lean`](Uniruledness/AppendixA/ToricGeometricCones.lean)
identifies the real cone generated by all geometric line bundles with
a nonzero section, in Cartier coordinates, with the closed cone of the
three effective boundary generators. The class `3L` lies outside that cone.
The cone of classes with global sections trivializing the maximal charts
is the nonnegative Cartier orthant.

[`ToricBoundaryLineBundle.lean`](Uniruledness/AppendixA/ToricBoundaryLineBundle.lean)
realizes the boundary class `H`. A single global section with constant
Laurent expansion trivializes it on every maximal chart that meets `D₀`.
[`ToricBoundaryLineBundleRestriction.lean`](Uniruledness/AppendixA/ToricBoundaryLineBundleRestriction.lean)
pulls back this section and trivializes `H` on the reduced boundary scheme `D₀`.

[`WallGeometricOverlap.lean`](Uniruledness/AppendixA/WallGeometricOverlap.lean)
identifies the geometric overlap of the two affine-line charts of each wall
curve with the Laurent-polynomial spectrum, using reciprocal coordinates.
[`WallCurveComparison.lean`](Uniruledness/AppendixA/WallCurveComparison.lean)
glues the chart comparisons to isomorphisms between any two wall curves
over the coefficient scheme.

[`OverlapGeneration.lean`](Uniruledness/AppendixA/OverlapGeneration.lean) uses
differences of polytope vertices to express every overlap character as a
sum of characters from the two charts. The overlap tensor map is therefore
surjective. [`ToricSeparated.lean`](Uniruledness/AppendixA/ToricSeparated.lean)
uses this map to prove separatedness of the structure morphism.

## Build

Install [Lean via Elan](https://lean-lang.org/install/) and run the following
from the repository root. The toolchain is pinned in `lean-toolchain`.

    lake exe cache get
    lake build

The numerical proofs use the Lean core library. The toric scheme construction
uses the pinned version of Mathlib.

## Collaboration

Use GitHub pull requests for Lean code and revisions to the objectives. Run
Horizon from a local workspace with this Lean repository as its single project.
For a two-person pilot, the
[v0.1.5 workspace workflow](https://github.com/frenzymath/Archon-Horizon/blob/v0.1.5/README.md)
lets each collaborator point Horizon at their own checkout. Share proof code
and decisions through pull requests. Keep local run logs and credentials
outside the shared repository.

The [v0.2 guide](https://frenzymath.github.io/Archon-Horizon/pipeline-setup/)
describes the alternative shared control plane for collaborators who want a
common dashboard and centrally scheduled runs.

## Proof organization

The Appendix A modules establish the actual toric scheme, its Cartier and
Weil divisor coordinates, intersection theory, and the required cone
inequalities. The AbelianCover modules construct the degree-27 normalization,
its canonical cube and analytic cohomology comparison, its topology, and the
product examples. The main theorem modules above collect the verified results
into the two statements from the article.

The PSC result uses a compact oriented smooth filling of the threefold,
together with the verified surgery construction, and the higher-dimensional
examples use the flat translation metrics of the Fermat powers.
