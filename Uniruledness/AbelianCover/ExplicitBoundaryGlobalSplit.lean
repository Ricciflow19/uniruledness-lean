import Mathlib.CategoryTheory.Limits.Shapes.Pullback.Pasting
import Uniruledness.AbelianCover.BoundaryIntegral
import Uniruledness.AbelianCover.NormalizationBoundaryBaseChange
import Uniruledness.AbelianCover.SplitCoverOverIntegralBase

/-!
# The explicit normalization splits globally over the ray-zero boundary
-/

namespace Uniruledness.AbelianCover

open AlgebraicGeometry CategoryTheory Limits Uniruledness.AppendixA

universe u

variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]

local instance : IsIntegral (toricScheme K) := toricScheme_isIntegral K

variable [CharZero (toricScheme K).functionField]

set_option maxHeartbeats 3000000 in
set_option backward.isDefEq.respectTransparency false in
/-- Each open chart of A is split by the pullback of the explicit
normalization, with identity projection on every sheet. -/
theorem hBranchBoundaryCover_chartSplit {ζ : K} (hζ : IsPrimitiveRoot ζ 3)
    {ω : (toricScheme K).functionField} (hω : IsPrimitiveRoot ω 3)
    (i : (boundaryZeroChartCover K).I₀) :
    let C := boundaryZeroChartCover K
    let a := rayBoundaryInclusion K 0
    let p := toricKummerCoverMap K (hBranchRatio K)
    let pA := pullback.fst a p
    ∃ e : pullback (C.f i) pA ≅ ∐ fun _ : ULift.{u} CoverCharacter => C.X i,
      ∀ c : ULift.{u} CoverCharacter, Sigma.ι _ c ≫ e.inv ≫
        pullback.fst (C.f i) pA = 𝟙 (C.X i) := by
  let C := boundaryZeroChartCover K
  let a := rayBoundaryInclusion K 0
  let p := toricKummerCoverMap K (hBranchRatio K)
  let pA := pullback.fst a p
  let f := maximalChartInclusion K i.val
  obtain ⟨j, _, hj⟩ := Finset.mem_image.mp i.property
  let Q := Spec (CommRingCat.of (hBranchBoundaryQuotient K j))
  let q := Spec.map (CommRingCat.ofHom (hBranchBoundaryRestriction K i.val j)) ≫ f
  obtain ⟨e₀, he₀⟩ := hBranchBoundaryChart_quotient K i.val j hj
  let b : Q ≅ C.X i := e₀ ≪≫ pullbackSymmetry f a
  have hb : b.hom ≫ C.f i ≫ a = q := by
    change e₀.hom ≫ (pullbackSymmetry f a).hom ≫ pullback.fst a f ≫ a = _
    rw [pullbackSymmetry_hom_comp_fst_assoc, ← pullback.condition, ← Category.assoc, he₀]
  obtain ⟨e, he⟩ := hBranchNormalization_boundarySplit_ambient K i.val j hj hζ hω
  let I := ULift.{u} CoverCharacter
  let F : I → Scheme.{u} := fun _ => Q
  let G : I → Scheme.{u} := fun _ => C.X i
  let v : (∐ F) ≅ ∐ G :=
    { hom := Sigma.desc (fun c => b.hom ≫ Sigma.ι G c)
      inv := Sigma.desc (fun c => b.inv ≫ Sigma.ι F c)
      hom_inv_id := by
        apply Sigma.hom_ext
        intro c
        simp only [Category.assoc, Sigma.ι_comp_desc, Sigma.ι_comp_desc_assoc,
          Iso.hom_inv_id_assoc, Category.comp_id]
      inv_hom_id := by
        apply Sigma.hom_ext
        intro c
        simp only [Category.assoc, Sigma.ι_comp_desc, Sigma.ι_comp_desc_assoc,
          Iso.inv_hom_id_assoc, Category.comp_id] }
  have wSq : IsPullback (pullback.fst q p ≫ b.hom) (pullback.snd q p) (C.f i ≫ a) p :=
    (IsPullback.of_hasPullback q p).of_iso (Iso.refl _) b (Iso.refl _) (Iso.refl _)
      (by simp) (by simp) (by simpa only [Iso.refl_hom, Category.comp_id] using hb.symm) (by simp)
  let w := wSq.isoPullback
  let V := pullbackRightPullbackFstIso a p (C.f i)
  have hW : w.hom ≫ pullback.fst (C.f i ≫ a) p = pullback.fst q p ≫ b.hom :=
    wSq.isoPullback_hom_fst
  have hV : V.inv ≫ pullback.fst (C.f i) pA = pullback.fst (C.f i ≫ a) p :=
    pullbackRightPullbackFstIso_inv_fst a p (C.f i)
  refine ⟨V ≪≫ w.symm ≪≫ e ≪≫ v, ?_⟩
  intro c
  change Sigma.ι G c ≫ v.inv ≫ e.inv ≫ w.hom ≫ V.inv ≫ pullback.fst (C.f i) pA = _
  calc
    _ = b.inv ≫ (Sigma.ι F c ≫ e.inv ≫ pullback.fst q p) ≫ b.hom := by
      simp only [v, Sigma.ι_comp_desc_assoc, Category.assoc, hV, hW]
    _ = 𝟙 _ := by
      rw [he c, Category.id_comp, b.inv_hom_id]

set_option maxHeartbeats 3000000 in
set_option backward.isDefEq.respectTransparency false in
/-- The pullback of the actual degree-27 normalization to A is the
coproduct of 27 copies of A, each mapping isomorphically to A. -/
theorem hBranchNormalization_boundaryGlobalSplit {ζ : K} (hζ : IsPrimitiveRoot ζ 3)
    {ω : (toricScheme K).functionField} (hω : IsPrimitiveRoot ω 3) :
    let A := rayBoundary K 0
    let a := rayBoundaryInclusion K 0
    let p := toricKummerCoverMap K (hBranchRatio K)
    ∃ e : pullback a p ≅ ∐ fun _ : ULift.{u} CoverCharacter => A,
      ∀ c : ULift.{u} CoverCharacter, Sigma.ι _ c ≫ e.inv ≫ pullback.fst a p = 𝟙 A := by
  classical
  let A := rayBoundary K 0
  let a := rayBoundaryInclusion K 0
  let p := toricKummerCoverMap K (hBranchRatio K)
  let pA := pullback.fst a p
  let C := boundaryZeroChartCover K
  let _ : IsIntegral A := rayZeroBoundary_isIntegral K
  let _ : IsFinite p := toricKummerCoverMap_isFinite K _
  let _ : IsFinite pA := inferInstanceAs (IsFinite (pullback.fst a p))
  obtain ⟨x, hx⟩ := rayZeroBoundary_exists_commonChartPoint K
  have hCharts (i : C.I₀) : Nonempty (C.X i) := by
    have h : x ∈ Set.range (pullback.fst a (maximalChartInclusion K i.val)) := by
      rw [Scheme.Pullback.range_fst]
      exact hx i.val i.property
    obtain ⟨y, _⟩ := h
    exact ⟨y⟩
  choose e he using fun i => hBranchBoundaryCover_chartSplit K hζ hω i
  exact splitCover_of_integral_openCover pA (ULift.{u} CoverCharacter) C hCharts e he

end Uniruledness.AbelianCover
