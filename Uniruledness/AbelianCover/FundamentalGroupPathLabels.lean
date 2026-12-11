import Mathlib.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup

/-!
# Labels of paths after transport to a base point
-/

namespace Uniruledness.AbelianCover

open Path.Homotopic.Quotient

noncomputable section

variable {X G : Type*} [TopologicalSpace X] [Group G] {o : X}

/-- Closing a path with reference paths to the base point gives a label
in the opposite group, ordered consistently with path concatenation. -/
def fundamentalGroupPathLabel (χ : FundamentalGroup X o →* G)
    (r : ∀ a : X, Path.Homotopic.Quotient o a) {a b : X} (p : Path.Homotopic.Quotient a b) : Gᵐᵒᵖ :=
  MulOpposite.op (χ (FundamentalGroup.fromPath (((r a).trans p).trans (r b).symm)))

theorem fundamentalGroupPathLabel_refl (χ : FundamentalGroup X o →* G)
    (r : ∀ a : X, Path.Homotopic.Quotient o a) (a : X) :
    fundamentalGroupPathLabel χ r (refl a) = 1 := by
  have h : ((r a).trans (refl a)).trans (r a).symm = refl o := by simp
  rw [fundamentalGroupPathLabel, h, ← FundamentalGroup.one_def, map_one, MulOpposite.op_one]

theorem fundamentalGroupPathLabel_trans (χ : FundamentalGroup X o →* G)
    (r : ∀ a : X, Path.Homotopic.Quotient o a) {a b c : X}
    (p : Path.Homotopic.Quotient a b) (q : Path.Homotopic.Quotient b c) :
    fundamentalGroupPathLabel χ r (p.trans q) =
      fundamentalGroupPathLabel χ r p * fundamentalGroupPathLabel χ r q := by
  have hPath : ((r a).trans (p.trans q)).trans (r c).symm =
      (((r a).trans p).trans (r b).symm).trans (((r b).trans q).trans (r c).symm) := by
    calc
      _ = (r a).trans (p.trans (((r b).symm.trans (r b)).trans (q.trans (r c).symm))) := by
        simp [trans_assoc]
      _ = _ := by simp only [trans_assoc]
  simp only [fundamentalGroupPathLabel, ← MulOpposite.op_mul, ← map_mul, FundamentalGroup.mul_def,
    hPath]

end

end Uniruledness.AbelianCover
