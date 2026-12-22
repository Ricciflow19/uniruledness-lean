# Appendix A.3 — degree-three intersection calculations

Formalize the numerical consequences of (37), (42), and the normalization
deg(D₂D₃D₅) = 1 in [Appendix A of arXiv:2609.26640v1](https://arxiv.org/html/2609.26640v1#A1.SS3).
Use the fan calculation and divisor-lattice maps from the Lean library. For
this milestone, state the geometric identification of these relations with
the Chow ring of the toric variety as a separate dependency.

## Acceptance criteria

- Derive the six values of H²·Dᵢ in (43) from the relations and normalization.
- Derive the polynomial in (44) and the value L·(D′)² = 2, with
  L = Kₘ + (8/3)H and D′ = D₀.
- Keep each relation, the normalization, and the computed quantities
  identifiable in the Lean statements. Verify with `lake build` and report
  the axioms of the main numerical theorems.

Use the [exact arithmetic verifier](https://github.com/Ricciflow19/toric-3fold/blob/main/verify_toric_3fold.py)
to cross-check values. The degree-three calculations should follow from the
relations rather than assume the supplied intersection table.
