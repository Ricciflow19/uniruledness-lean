import Uniruledness.AbelianCover.LinearBoundaryAtlas
import Mathlib.Geometry.Manifold.LocalDiffeomorph

/-! Restricting a local diffeomorphism to the smooth boundary. -/

namespace Uniruledness.AbelianCover

open Function Set Topology
open scoped ContDiff Manifold

noncomputable section

variable {E F E' F' H H' M N : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [NormedAddCommGroup F'] [NormedSpace ℝ F']
  [TopologicalSpace H] [TopologicalSpace H'] [TopologicalSpace M] [TopologicalSpace N]
  [ChartedSpace H M] [ChartedSpace H' N]
  {I : ModelWithCorners ℝ E H} {I' : ModelWithCorners ℝ E' H'}
  [IsManifold I ∞ M] [IsManifold I' ∞ N]

/-- A homeomorphism of boundaries induced by a local diffeomorphism
of the ambient manifolds is a diffeomorphism for the linear boundary
atlases. -/
def linearBoundaryDiffeomorph
    (B : LinearBoundaryCoordinates I F) (B' : LinearBoundaryCoordinates I' F')
    {f : M → N} (hf : IsLocalDiffeomorph I I' ∞ f)
    (D : I.boundary M ≃ₜ I'.boundary N)
    (hD : ∀ x : I.boundary M, (D x).1 = f x.1) :
    letI := linearBoundaryChartedSpace I B (M := M)
    letI := linearBoundaryChartedSpace I' B' (M := N)
    I.boundary M ≃ₘ^∞⟮𝓘(ℝ, F), 𝓘(ℝ, F')⟯ I'.boundary N := by
  let := linearBoundaryChartedSpace I B (M := M)
  let := linearBoundaryChartedSpace I' B' (M := N)
  let := linearBoundary_isManifold I B (M := M)
  let := linearBoundary_isManifold I' B' (M := N)
  refine { toEquiv := D.toEquiv, contMDiff_toFun := ?_, contMDiff_invFun := ?_ }
  · apply (linearBoundary_contMDiff_into_iff I' B' _ D).mpr
    have hEq : Subtype.val ∘ D = f ∘ Subtype.val := funext hD
    rw [hEq]
    exact hf.contMDiff.comp (linearBoundary_contMDiff_inclusion I B)
  · apply (linearBoundary_contMDiff_into_iff I B _ D.symm).mpr
    intro y
    obtain ⟨P, hx, hP⟩ := hf (D.symm y).1
    have hPy : P (D.symm y).1 = y.1 :=
      (hP hx).symm.trans ((hD (D.symm y)).symm.trans (congrArg Subtype.val (D.apply_symm_apply y)))
    have hy : y.1 ∈ P.target := hPy ▸ P.map_source hx
    have hInv : ContMDiffAt 𝓘(ℝ, F') I ∞ (P.symm ∘ Subtype.val) y :=
      (P.contMDiffOn_invFun.contMDiffAt (P.open_target.mem_nhds hy)).comp y
        ((linearBoundary_contMDiff_inclusion I' B') y)
    apply hInv.congr_of_eventuallyEq
    filter_upwards [(continuous_subtype_val.comp D.symm.continuous).continuousAt.eventually
      (P.open_source.eventually_mem hx)] with z hz
    change (D.symm z).1 = P.symm z.1
    have hPz : P (D.symm z).1 = z.1 :=
      (hP hz).symm.trans ((hD (D.symm z)).symm.trans (congrArg Subtype.val (D.apply_symm_apply z)))
    exact ((P.left_inv hz).symm.trans (congrArg P.symm hPz))

end

end Uniruledness.AbelianCover
