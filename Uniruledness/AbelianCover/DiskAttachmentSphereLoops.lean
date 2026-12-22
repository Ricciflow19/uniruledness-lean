import Uniruledness.AbelianCover.DiskAttachmentFundamentalGroup
import Uniruledness.AbelianCover.FundamentalGroupProductModels

/-! The inclusion of the overlap of the two open sets in a
disk attachment retracts to the actual boundary attaching map. -/

namespace Uniruledness.AbelianCover

open Function Metric Set Topology
open scoped unitInterval

noncomputable section

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace M]

/-- Boundary attaching map defined by the restriction of
an embedded closed disk to its sphere. -/
def diskAttachmentBoundaryMap {R : ℝ}
    (L : Set M) (e : C(closedBall (0 : E) R, M))
    (hL : ∀ v : closedBall (0 : E) R, e v ∈ L ↔ v.val ∈ sphere 0 R) :
    C(sphere (0 : E) R, L) :=
  let D : C(sphere (0 : E) R, closedBall (0 : E) R) :=
    ⟨fun x => ⟨x.val, sphere_subset_closedBall x.property⟩, continuous_subtype_val.subtype_mk _⟩
  ⟨fun x => ⟨e (D x), (hL (D x)).mpr x.property⟩,
    (e.continuous.comp D.continuous).subtype_mk _⟩

private def sphereHomotopyEquivProdOpenInterval (S : Type*) [TopologicalSpace S]
    {r R : ℝ} (z : Ioo r R) :
    ContinuousMap.HomotopyEquiv S (S × Ioo r R) := by
  let F : C(S, S × Ioo r R) := ⟨fun x => (x, z), continuous_id.prodMk continuous_const⟩
  let G : C(S × Ioo r R, S) := ⟨Prod.fst, continuous_fst⟩
  let p (t : I × (S × Ioo r R)) : ℝ := (1 - t.1.val) * z.val + t.1.val * t.2.2.val
  have hMem (t : I × (S × Ioo r R)) : p t ∈ Ioo r R := by
    have h := convex_Ioo (𝕜 := ℝ) r R z.property t.2.2.property (sub_nonneg.mpr t.1.property.2)
      t.1.property.1 (sub_add_cancel _ _)
    exact h
  have hPC : Continuous p :=
    ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul continuous_const).add
      ((continuous_subtype_val.comp continuous_fst).mul
        (continuous_subtype_val.comp (continuous_snd.comp continuous_snd)))
  let H : C(I × (S × Ioo r R), S × Ioo r R) :=
    ⟨fun t => (t.2.1, ⟨p t, hMem t⟩), (continuous_fst.comp continuous_snd).prodMk (hPC.subtype_mk _)⟩
  refine ⟨F, G, ContinuousMap.Homotopic.refl _, ⟨⟨H, ?_, ?_⟩⟩⟩
  · intro t
    refine Prod.ext ?_ ?_
    · rfl
    · apply Subtype.ext
      change (1 - 0) * z.val + 0 * t.2.val = z.val
      ring
  · intro t
    refine Prod.ext ?_ ?_
    · rfl
    · apply Subtype.ext
      change (1 - 1) * z.val + 1 * t.2.val = t.2.val
      ring

set_option maxHeartbeats 8500000 in
/-- The attaching sphere maps into the common overlap by
choosing a radius in the open annulus. It induces an
isomorphism on fundamental groups, and radial retraction
carries it to the original attaching map. -/
theorem exists_diskAttachmentSphereLoopModel
    {R r : ℝ} (hr₀ : 0 ≤ r) (hr : r < R)
    (L : Set M) (hClosed : IsClosed L)
    (e : C(closedBall (0 : E) R, M)) (hE : IsClosedEmbedding e)
    (hL : ∀ v : closedBall (0 : E) R, e v ∈ L ↔ v.val ∈ sphere 0 R) :
    let W := diskAttachmentCarrier L e
    let U := diskAttachmentExterior L e r
    let V := diskAttachmentInterior L e
    let j := overlapLeftInclusion U V
    ∃ (H : ContinuousMap.HomotopyEquiv U L)
      (P : ContinuousMap.HomotopyEquiv (sphere (0 : E) R) (↥(U ∩ V : Set W))),
      (∀ z : L, (H.invFun z).val.val = z.val) ∧
      H.toFun.comp (j.comp P.toFun) = diskAttachmentBoundaryMap L e hL := by
  let W := diskAttachmentCarrier L e
  let U := diskAttachmentExterior L e r
  let V := diskAttachmentInterior L e
  let j := overlapLeftInclusion U V
  obtain ⟨_, _, _, _, Q, hQ⟩ := diskAttachment_open_cover hr L hClosed e hE hL
  obtain ⟨H, hJ, hHR⟩ := exists_diskAttachmentExterior_retraction hr₀ hr L hClosed e hE hL
  let ρ : Ioo r R := ⟨(r + R) / 2, by constructor <;> linarith⟩
  let A := openAnnulusHomeomorphSphereProd (E := E) hr₀ hr
  let B := (sphereHomotopyEquivProdOpenInterval (sphere (0 : E) R) ρ).trans A.symm.toHomotopyEquiv
  let P := B.trans Q.toHomotopyEquiv
  refine ⟨H, P, hJ, ?_⟩
  apply ContinuousMap.ext
  intro s
  apply Subtype.ext
  let a := A.symm (s, ρ)
  have ha : a.val = (ρ.val / R) • s.val := rfl
  have hNorm : ‖a.val‖ = ρ.val := by
    have hR := hr₀.trans_lt hr
    rw [ha, norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos (hr₀.trans_lt ρ.property.1) hR),
      mem_sphere_zero_iff_norm.mp s.property, div_mul_cancel₀ _ hR.ne']
  let v : closedBall (0 : E) R := ⟨a.val, mem_closedBall_zero_iff.mpr a.property.2.le⟩
  have hRadial : (R / ‖v.val‖) • v.val = s.val := by
    change (R / ‖a.val‖) • a.val = s.val
    rw [hNorm, ha, smul_smul, show R / ρ.val * (ρ.val / R) = 1 by
      field_simp [(hr₀.trans_lt ρ.property.1).ne', (hr₀.trans_lt hr).ne'], one_smul]
  have hComp : (j (P.toFun s)).val.val = e v := hQ a
  change (H.toFun (j (P.toFun s))).val = _
  rw [hHR _ v hComp a.property.1]
  exact congrArg e (Subtype.ext hRadial)

end

end Uniruledness.AbelianCover
