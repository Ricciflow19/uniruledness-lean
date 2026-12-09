import Uniruledness.AbelianCover.ExplicitBoundaryGlobalSplit

/-!
# The étale boundary cover and its disjoint closed sheets
-/

namespace Uniruledness.AbelianCover

open AlgebraicGeometry CategoryTheory Limits Uniruledness.AppendixA

universe u

variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]

local instance : IsIntegral (toricScheme K) := toricScheme_isIntegral K

variable [CharZero (toricScheme K).functionField]

set_option maxHeartbeats 2400000 in
set_option backward.isDefEq.respectTransparency false in
/-- The pullback of the explicit cover to A is étale, as witnessed by
the identity maps on its 27 disjoint sheets. -/
theorem hBranchNormalization_boundaryCover_etale {ζ : K} (hζ : IsPrimitiveRoot ζ 3)
    {ω : (toricScheme K).functionField} (hω : IsPrimitiveRoot ω 3) :
    Etale (pullback.fst (rayBoundaryInclusion K 0) (toricKummerCoverMap K (hBranchRatio K))) := by
  let A := rayBoundary K 0
  let a := rayBoundaryInclusion K 0
  let p := toricKummerCoverMap K (hBranchRatio K)
  let pA := pullback.fst a p
  let F : ULift.{u} CoverCharacter → Scheme.{u} := fun _ => A
  obtain ⟨e, he⟩ := hBranchNormalization_boundaryGlobalSplit K hζ hω
  have hEtale : Etale (e.inv ≫ pA) := by
    apply (IsZariskiLocalAtSource.iff_of_openCover (P := @Etale.{u}) (sigmaOpenCover F)).mpr
    intro c
    change Etale (Sigma.ι F c ≫ e.inv ≫ pA)
    rw [he c]
    infer_instance
  let _ : Etale (e.inv ≫ pA) := hEtale
  change Etale pA
  rw [← e.hom_inv_id_assoc pA]
  infer_instance

set_option maxHeartbeats 2400000 in
set_option backward.isDefEq.respectTransparency false in
/-- The sheets over A give disjoint closed copies of A in the total cover. -/
theorem hBranchNormalization_boundaryClosedSheets {ζ : K} (hζ : IsPrimitiveRoot ζ 3)
    {ω : (toricScheme K).functionField} (hω : IsPrimitiveRoot ω 3) :
    let A := rayBoundary K 0
    let Z := toricKummerCover K (hBranchRatio K)
    let p := toricKummerCoverMap K (hBranchRatio K)
    ∃ s : ULift.{u} CoverCharacter → (A ⟶ Z),
      (∀ c, IsClosedImmersion (s c)) ∧
      (∀ c, s c ≫ p = rayBoundaryInclusion K 0) ∧
      Pairwise (fun c c' => Disjoint (Set.range (s c)) (Set.range (s c'))) := by
  let A := rayBoundary K 0
  let a := rayBoundaryInclusion K 0
  let p := toricKummerCoverMap K (hBranchRatio K)
  let pA := pullback.fst a p
  let iA := pullback.snd a p
  let I := ULift.{u} CoverCharacter
  let F : I → Scheme.{u} := fun _ => A
  let _ : IsClosedImmersion a := rayBoundaryInclusion_isClosedImmersion K 0
  let _ : IsClosedImmersion iA := inferInstanceAs (IsClosedImmersion (pullback.snd a p))
  let _ : IsFinite p := toricKummerCoverMap_isFinite K _
  let _ : IsFinite pA := inferInstanceAs (IsFinite (pullback.fst a p))
  obtain ⟨e, he⟩ := hBranchNormalization_boundaryGlobalSplit K hζ hω
  let t (c : I) := Sigma.ι F c ≫ e.inv
  let s (c : I) := t c ≫ iA
  have ht (c : I) : t c ≫ pA = 𝟙 A := by
    change (Sigma.ι F c ≫ e.inv) ≫ pA = 𝟙 A
    rw [Category.assoc]
    exact he c
  refine ⟨s, ?_, ?_, ?_⟩
  · intro c
    let _ : IsClosedImmersion (t c ≫ pA) := (ht c).symm ▸ inferInstanceAs (IsClosedImmersion (𝟙 A))
    let _ : IsClosedImmersion (t c) := IsClosedImmersion.of_comp (t c) pA
    exact inferInstanceAs (IsClosedImmersion (t c ≫ iA))
  · intro c
    change (t c ≫ iA) ≫ p = a
    rw [Category.assoc, show iA ≫ p = pA ≫ a from pullback.condition.symm, ← Category.assoc,
      ht, Category.id_comp]
  · intro c c' hcc'
    refine Set.disjoint_iff_forall_ne.mpr ?_
    rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩ hEq
    have huv : t c x = t c' y := iA.isClosedEmbedding.injective hEq
    have hXY : Sigma.ι F c x = Sigma.ι F c' y :=
      e.inv.isOpenEmbedding.injective huv
    have hSigma : (⟨c, x⟩ : Σ g, F g) = ⟨c', y⟩ :=
      (sigmaMk F).injective (by simpa only [sigmaMk_mk] using hXY)
    exact hcc' (congrArg Sigma.fst hSigma)

end Uniruledness.AbelianCover
