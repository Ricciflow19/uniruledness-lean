# Uniruledness and the sign of total scalar curvature in Lean

A Lean 4 project for the formalization of Zehao Sha and Jian Wang's
[*Uniruledness and the sign of total scalar curvature*](https://arxiv.org/html/2609.26640v1).
The long-term target is Theorem 1.2.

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

## Later milestones

1. Identify the toric scheme's divisor and curve cones and Chow ring with the
   numerical presentations.
   Use those identifications to prove admissibility.
2. Build the abelian cover and the cohomological splitting of Sections 2.2–2.4.
   Use them in Proposition 2.8 to transfer the intersection positivity and
   non-pseudoeffectivity to the cover.
3. Treat the Riemannian positive scalar curvature conclusion in Proposition 3.1
   and the product argument in Section 3. Assemble all three clauses of
   Theorem 1.2, including the bridge from canonical intersections to total
   scalar curvature described in the introduction.
