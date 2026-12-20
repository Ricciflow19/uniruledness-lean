import Uniruledness.AbelianCover.CompactEmbeddingNearestPoint
import Uniruledness.AbelianCover.SmoothRetractionSubmersion
import Uniruledness.AbelianCover.LocalDiffeomorphismOpenRange
import Uniruledness.AbelianCover.OpenSubsetLocalDiffeomorph
import Uniruledness.AbelianCover.ImmersedTangentProjection

/-! The tangent-range model of an open smooth embedding can be
transported back through its inverse. A nearest-point retraction of
the target's Euclidean embedding supplies a continuous ambient
linear operator, even when the embedding spaces have different
dimensions. -/

namespace Uniruledness.AbelianCover

open Filter Function Module Set Topology TopologicalSpace
open scoped ContDiff Manifold

noncomputable section

private abbrev J (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] := 𝓘(ℝ, V)

variable {D G X Y E F : Type*}
  [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup G] [InnerProductSpace ℝ G]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace X] [ChartedSpace D X] [IsManifold (J D) ∞ X] [Nonempty X]
  [TopologicalSpace Y] [ChartedSpace G Y] [IsManifold (J G) ∞ Y] [T2Space Y]
  [CompactSpace Y] [Nonempty Y]

set_option maxHeartbeats 10000000 in
set_option synthInstance.maxHeartbeats 500000 in
/-- Differentiating a local inverse extended by a nearest-point
retraction gives a continuous family of linear maps carrying
the target's tangent ranges injectively into the source's original
tangent ranges. -/
theorem exists_tangentRange_transfer_through_openDiffeomorph
    [FiniteDimensional ℝ G]
    (U : Opens X) (j : U → Y) (hj : IsLocalDiffeomorph (J D) (J G) ∞ j) (hInj : Injective j)
    (eX : X → E) (hX : ContMDiff (J D) (J E) ∞ eX)
    (hXImm : ∀ x, Injective (mfderiv (J D) (J E) eX x))
    (eY : Y → F) (hY : ContMDiff (J G) (J F) ∞ eY)
    (hYEmb : IsClosedEmbedding eY) (hYImm : ∀ y, Injective (mfderiv (J G) (J F) eY y)) :
    ∃ L : U → F →L[ℝ] E, Continuous L ∧
      (∀ x : U, MapsTo (L x) (mvfderiv (J G) eY (j x)).toLinearMap.range
        (mvfderiv (J D) eX x.val).toLinearMap.range) ∧
      ∀ x : U, InjOn (L x) (mvfderiv (J G) eY (j x)).toLinearMap.range := by
  classical
  let R := hj.image
  let T := IsLocalDiffeomorph.diffeomorphToOpenRange hj hInj
  let jInv (y : Y) : X := if h : y ∈ R then (T.symm ⟨y, h⟩).val else Classical.choice inferInstance
  have hInv (x : U) : jInv (j x) = x.val := by
    have hx : j x ∈ R := mem_range_self x
    change (if h : j x ∈ R then (T.symm ⟨j x, h⟩).val else _) = _
    rw [dite_eq_left hx]
    exact congrArg Subtype.val (T.symm_apply_apply x)
  have hInvSm : ContMDiffOn (J G) (J D) ∞ jInv R := by
    have hR : ContMDiff (J G) (J D) ∞ (fun y : R => jInv y.val) := by
      apply (contMDiff_subtype_val.comp T.symm.contMDiff).congr
      intro y
      change (if h : y.val ∈ R then (T.symm ⟨y.val, h⟩).val else _) = (T.symm y).val
      rw [dite_eq_left y.property]
    intro y hy
    exact ((contMDiffAt_subtype_iff (U := R) (x := ⟨y, hy⟩)).mp (hR ⟨y, hy⟩)).contMDiffWithinAt
  let e : C(Y, F) := ⟨eY, hY.continuous⟩
  let r := compactNearestPoint e
  obtain ⟨V, hV, hVRange, hRSm, _⟩ :=
    compact_immersion_nearestPoint_smooth_submersion_on_neighborhood (D := G) e hY hYEmb.injective hYImm
  have hRet (y : Y) : r (eY y) = y := compactNearestPoint_leftInverse e hYEmb.injective y
  let W := V ∩ r ⁻¹' R
  have hW : IsOpen W := hRSm.continuousOn.isOpen_inter_preimage hV R.isOpen
  let H := eX ∘ jInv ∘ r
  have hH : ContMDiffOn (J F) (J E) ∞ H W :=
    hX.comp_contMDiffOn (hInvSm.comp (hRSm.mono inter_subset_left) (fun _ hx => hx.2))
  have hIm (x : U) : eY (j x) ∈ W := ⟨hVRange (mem_range_self (j x)), by
    change r (eY (j x)) ∈ R
    rw [hRet]
    exact mem_range_self x⟩
  let L (x : U) := fderiv ℝ H (eY (j x))
  have hL : Continuous L :=
    (hH.contDiffOn.continuousOn_fderiv_of_isOpen hW (by simp)).comp_continuous
      (hY.continuous.comp hj.contMDiff.continuous) hIm
  have hFun : H ∘ (eY ∘ j) = eX ∘ (Subtype.val : U → X) := by
    funext x
    change eX (jInv (r (eY (j x)))) = eX x.val
    rw [hRet, hInv]
  have hTransfer (x : U) :
      ∃ (D₀ : TangentSpace (J D) x ≃L[ℝ] TangentSpace (J D) x.val)
        (D₁ : TangentSpace (J D) x ≃L[ℝ] TangentSpace (J G) (j x)),
        ∀ v, L x (mvfderiv (J G) eY (j x) (D₁ v)) = mvfderiv (J D) eX x.val (D₀ v) := by
    obtain ⟨D₀, hD₀⟩ := ((isLocalDiffeomorph_opensInclusion (I := J D) U) x).isInvertible_mfderiv (by simp)
    obtain ⟨D₁, hD₁⟩ := (hj x).isInvertible_mfderiv (by simp)
    have hEq := congrArg (fun (f : U → E) => mvfderiv (J D) f x) hFun
    change mfderiv (J D) (J E) (H ∘ (eY ∘ j)) x =
      mfderiv (J D) (J E) (eX ∘ (Subtype.val : U → X)) x at hEq
    rw [mfderiv_comp x ((hH.contMDiffAt (hW.mem_nhds (hIm x))).mdifferentiableAt (by simp))
          (((hY.comp hj.contMDiff) x).mdifferentiableAt (by simp)),
      mfderiv_comp x ((hY (j x)).mdifferentiableAt (by simp))
          ((hj x).contMDiffAt.mdifferentiableAt (by simp)),
      mfderiv_comp x ((hX x.val).mdifferentiableAt (by simp))
          ((contMDiff_subtype_val (U := U) (I := J D) (n := ∞) x).mdifferentiableAt (by simp)),
      ← hD₀, ← hD₁, mfderiv_eq_fderiv] at hEq
    exact ⟨D₀, D₁, fun v => DFunLike.congr_fun hEq v⟩
  refine ⟨L, hL, ?_, ?_⟩
  · intro x
    obtain ⟨D₀, D₁, hD⟩ := hTransfer x
    rintro y ⟨v, rfl⟩
    obtain ⟨w, rfl⟩ := D₁.surjective v
    exact ⟨D₀ w, (hD w).symm⟩
  · intro x
    obtain ⟨D₀, D₁, hD⟩ := hTransfer x
    rintro y ⟨v, rfl⟩ z ⟨w, rfl⟩ he
    obtain ⟨v', rfl⟩ := D₁.surjective v
    obtain ⟨w', rfl⟩ := D₁.surjective w
    have hvw := (hXImm x.val) ((hD v').symm.trans (he.trans (hD w')))
    exact congrArg (fun q => mvfderiv (J G) eY (j x) (D₁ q)) (D₀.injective hvw)

end

end Uniruledness.AbelianCover
