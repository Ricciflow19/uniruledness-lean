# Appendix A pilot — determinants of the maximal cones

[Appendix A.1 of arXiv:2609.26640v1](https://arxiv.org/html/2609.26640v1#A1.SS1)
specifies six inward normal vectors and lists eight maximal cones in
equations (35)–(36). Verify the ordered determinant list for the corresponding
matrices over the integers.

## Acceptance criteria

- Each Lean vector agrees with (35), and the triples appear in exactly the
  order given in (36). The vectors in each triple are the columns of its
  matrix.
- The theorem computes the determinant of each matrix and gives the ordered
  values `[-1, 1, 1, -1, 1, -1, 1, -1]`. The result follows from Lean's
  definitions and uses no proof placeholders or additional axioms.
- `lake build` succeeds. Use `#print axioms` on the determinant theorem and
  record the output in the pull request.

The first task starts from the list in (36). A separate task can derive that
list from the active facets of the polytope in (34). The passage from the
lattice data to a smooth projective toric variety will require a theorem about
the normal fan. Record that dependency explicitly when extending the blueprint.

As an independent arithmetic check, consult
[`verify_toric_3fold.py`](https://github.com/Ricciflow19/toric-3fold/blob/main/verify_toric_3fold.py).
