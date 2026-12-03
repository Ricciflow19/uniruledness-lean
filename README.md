# Uniruledness and the sign of total scalar curvature in Lean

A Lean 4 project for the formalization of Zehao Sha and Jian Wang's
[*Uniruledness and the sign of total scalar curvature*](https://arxiv.org/html/2609.26640v1).
The long-term target is Theorem 1.2.

## First milestone

[The initial objective](objectives/appendix-a.md) covers the rays, maximal cones,
and determinant calculation in (35)–(36). The library also checks the feasible
facet triples and minimal nonfaces in degrees two and three. It computes the
divisor coordinates in (37) and proves that the divisor lattice modulo
characters has the stated integral basis. The paper's
[Python verifier](https://github.com/Ricciflow19/toric-3fold) provides independent
arithmetic checks. The [Appendix A.3 calculations](objectives/appendix-a-intersections.md)
derive the cubic intersection table and (43)–(44) from the numerical
relations and the normalization deg(D₂D₃D₅) = 1. The identification with the
Chow ring of the toric variety is a separate proof dependency.

## Build

Install [Lean via Elan](https://lean-lang.org/install/) and run the following
from the repository root. The toolchain is pinned in `lean-toolchain`.

    lake build

The Lean library starts with the core library. Add a pinned Mathlib dependency
when the intersection computations need it.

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

1. Derive the wall relations and cones in Appendix A.2, connect the numerical
   presentations to the toric variety, and check the admissibility conditions
   in Appendix A.4.
2. Build the abelian cover and the cohomological splitting of Sections 2.2–2.4.
   Use them in Proposition 2.8 to transfer the intersection positivity and
   non-pseudoeffectivity to the cover.
3. Treat the Riemannian positive scalar curvature conclusion in Proposition 3.1
   and the product argument in Section 3. Assemble all three clauses of
   Theorem 1.2, including the bridge from canonical intersections to total
   scalar curvature described in the introduction.
