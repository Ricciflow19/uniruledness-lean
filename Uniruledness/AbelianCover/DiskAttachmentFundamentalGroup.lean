import Uniruledness.AbelianCover.ConnectedOverlapNormalClosure
import Uniruledness.AbelianCover.DiskAttachmentExteriorRetraction
import Uniruledness.AbelianCover.OpenAnnulusSphereProduct

/-! The group of a cell attachment of dimension at least
two is an inclusion quotient determined by the attaching sphere. -/

namespace Uniruledness.AbelianCover

open Function Metric Set Topology
open scoped unitInterval

noncomputable section

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace M]

private theorem pathConnectedSpace_of_homotopyEquiv
    {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] [PathConnectedSpace Y]
    (H : ContinuousMap.HomotopyEquiv X Y) : PathConnectedSpace X := by
  have hY : Nonempty Y := PathConnectedSpace.nonempty
  refine ⟨hY.map H.invFun, fun a b => ?_⟩
  obtain ⟨h⟩ := H.left_inv
  have hP := (PathConnectedSpace.joined (H.toFun a) (H.toFun b)).somePath.map H.invFun.continuous
  exact ⟨((h.evalAt a).symm.trans hP).trans (h.evalAt b)⟩

set_option maxHeartbeats 7800000 in
/-- For an attached disk with path-connected boundary, the
inclusion of the exterior induces the quotient by the
normal closure of the overlap group. Radial expansion
identifies the exterior with the original set up to homotopy. -/
theorem diskAttachment_fundamentalGroup_quotient
    {R r : ℝ} (hr₀ : 0 ≤ r) (hr : r < R)
    (L : Set M) (hClosed : IsClosed L) (hPath : IsPathConnected L)
    (e : C(closedBall (0 : E) R, M)) (hE : IsClosedEmbedding e)
    (hL : ∀ v : closedBall (0 : E) R, e v ∈ L ↔ v.val ∈ sphere 0 R)
    (hSphere : IsPathConnected (sphere (0 : E) R)) :
    let W := diskAttachmentCarrier L e
    let U := diskAttachmentExterior L e r
    let V := diskAttachmentInterior L e
    let j := overlapLeftInclusion U V
    ∃ (H : ContinuousMap.HomotopyEquiv U L)
      (Q : sphere (0 : E) R × Ioo r R ≃ₜ (U ∩ V : Set W)),
      (∀ z : L, (H.invFun z).val.val = z.val) ∧
      ∀ o : ↥(U ∩ V),
        let N := Subgroup.normalClosure (range (FundamentalGroup.map j o))
        ∃ D : (FundamentalGroup U (j o) ⧸ N) ≃* FundamentalGroup W o.val,
          ∀ g, D (QuotientGroup.mk' N g) =
            FundamentalGroup.map (⟨Subtype.val, continuous_subtype_val⟩ : C(U, W)) (j o) g := by
  let W := diskAttachmentCarrier L e
  let U := diskAttachmentExterior L e r
  let V := diskAttachmentInterior L e
  obtain ⟨hU, hV, hCover, ⟨P⟩, Q, hQ⟩ := diskAttachment_open_cover hr L hClosed e hE hL
  obtain ⟨H, hJ, hRadial⟩ := exists_diskAttachmentExterior_retraction hr₀ hr L hClosed e hE hL
  let Q' := (openAnnulusHomeomorphSphereProd (E := E) hr₀ hr).symm.trans Q
  let : PathConnectedSpace L := isPathConnected_iff_pathConnectedSpace.mp hPath
  let : PathConnectedSpace (sphere (0 : E) R) := isPathConnected_iff_pathConnectedSpace.mp hSphere
  let : PathConnectedSpace (Ioo r R) := isPathConnected_iff_pathConnectedSpace.mp
    ((convex_Ioo r R).isPathConnected (nonempty_Ioo.mpr hr))
  let : ContractibleSpace (ball (0 : E) R) := contractibleSpace_ball (hr₀.trans_lt hr)
  have hVS : IsSimplyConnected V := P.symm.toHomotopyEquiv.simplyConnectedSpace
  have hUP : IsPathConnected U :=
    isPathConnected_iff_pathConnectedSpace.mpr (pathConnectedSpace_of_homotopyEquiv H)
  have hUV : IsPathConnected (U ∩ V : Set W) :=
    isPathConnected_iff_pathConnectedSpace.mpr Q'.pathConnectedSpace
  refine ⟨H, Q', hJ, fun o => ?_⟩
  obtain ⟨D, hD⟩ := fundamentalGroup_quotient_of_openCover_simplyConnectedRight hU hV hCover hUP hUV hVS o
  let j := overlapLeftInclusion U V
  have hN := normalClosure_denseChartBasedLoops_eq_overlap_range hUV o
  let E := QuotientGroup.quotientMulEquivOfEq hN.symm
  refine ⟨E.trans D, fun g => ?_⟩
  change D (E (QuotientGroup.mk g)) = _
  rw [show E (QuotientGroup.mk g) = QuotientGroup.mk g from QuotientGroup.quotientMulEquivOfEq_mk _ _]
  exact hD g

end

end Uniruledness.AbelianCover
