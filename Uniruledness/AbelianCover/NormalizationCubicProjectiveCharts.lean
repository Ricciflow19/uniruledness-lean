import Uniruledness.AbelianCover.NormalizationGlobalProjectiveEmbedding

/-!
# Compatibility of every transverse cubic chart with global branch coordinates
-/

namespace Uniruledness.AbelianCover

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Uniruledness.AppendixA

noncomputable section

universe u

variable (K : Type u) [Field K] [CharZero K]

local instance cubicProjectiveBaseIntegral : IsIntegral (toricScheme K) := toricScheme_isIntegral K

private abbrev X := toricScheme K
variable [CharZero (X K).functionField]
private abbrev Z := toricKummerCover K (hBranchRatio K)
private abbrev n := toricKummerCoverMap K (hBranchRatio K)
private abbrev L := KummerField (hBranchRatio K)
private abbrev d := extensionToNormalization (X K) (L K)
private abbrev p := branchProjectiveStructureMap K

set_option maxRecDepth 3072 in
set_option maxHeartbeats 17000000 in
set_option backward.isDefEq.respectTransparency false in
/-- On each transverse affine chart the global branch projective map
is represented by the three cubic radical coordinates and the chosen denominator. -/
theorem ExplicitBranchTransverseChart.has_compatibleGlobalCubicSpecChart_withGenericPoint
    {i : MaximalChart} (C : ExplicitBranchTransverseChart K i)
    {ζ : (X K).functionField} (hζ : IsPrimitiveRoot ζ 3)
    (f : Z K ⟶ branchProjectiveSpace K) (hf : f ≫ p K = n K ≫ toricStructureMap K)
    (hGeneric : d K ≫ f = hBranchNormalization_genericProjectivePoint K hζ) :
    letI := C.chartOpenImmersion
    letI := C.ground
    let U := C.chart ''ᵁ ⊤
    let V := n K ⁻¹ᵁ U
    let B := BranchCubicQuotient (C.branchSections ∘ C.perm)
    ∃ e : V.toScheme ≅ Spec (CommRingCat.of B),
      e.hom ≫ Spec.map (CommRingCat.ofHom (algebraMap C.ring B)) ≫ C.chart = V.ι ≫ n K ∧
      e.hom ≫ branchCubicToProjective K C.ring C.branchSections C.perm = V.ι ≫ f ∧
      Spec.map (CommRingCat.ofHom (C.genericCubicEvaluation K hζ)) ≫ e.inv ≫ V.ι = d K := by
  letI := C.chartOpenImmersion
  letI := C.ground
  let U := C.chart ''ᵁ ⊤
  let V := n K ⁻¹ᵁ U
  let B := BranchCubicQuotient (C.branchSections ∘ C.perm)
  let g := branchCubicToProjective K C.ring C.branchSections C.perm
  let b := Spec.map (CommRingCat.ofHom (algebraMap C.ring B))
  let k := Spec.map (CommRingCat.ofHom (algebraMap K C.ring))
  let a := Spec.map (CommRingCat.ofHom (C.genericCubicEvaluation K hζ))
  obtain ⟨e, he, hG⟩ := C.has_genericCubicSpecChart K hζ
  have hB : e.hom ≫ b ≫ C.chart = V.ι ≫ n K := he.trans (morphismRestrict_ι (n K) U)
  have hg : g ≫ p K = b ≫ k := by
    obtain ⟨j, _, hF, hS⟩ := branchCubicQuotient_projectiveProductClosedImmersion
      K C.ring C.branchSections C.perm C.denominator C.denominator_eq
    change j ≫ pullback.fst k (p K) = b at hF
    change j ≫ pullback.snd k (p K) = g at hS
    rw [← hS, Category.assoc, ← pullback.condition, ← Category.assoc, hF]
  have hEq : (e.hom ≫ g) ≫ p K = (V.ι ≫ f) ≫ p K := by
    rw [Category.assoc, hg, Category.assoc, hf]
    rw [show k = C.chart ≫ toricStructureMap K from C.overGround.symm, ← Category.assoc b,
      ← Category.assoc e.hom, hB, Category.assoc]
  have hAff : IsAffineOpen U := by
    change IsAffineOpen (C.chart ''ᵁ ⊤)
    rw [C.chart.image_top_eq_opensRange]
    exact isAffineOpen_opensRange C.chart
  letI : Nonempty U := by
    obtain ⟨x⟩ := C.sourceNonempty
    refine ⟨⟨C.chart x, ?_⟩⟩
    change C.chart x ∈ C.chart ''ᵁ ⊤
    rw [C.chart.image_top_eq_opensRange]
    exact ⟨x, rfl⟩
  letI : IsDominant (d K) := extensionToNormalization_isDominant_of_affine (X K) (L K) U hAff
  letI : IsReduced V.toScheme := isReduced_of_isOpenImmersion V.ι
  letI : IsSeparated (p K) := by
    unfold p branchProjectiveStructureMap
    infer_instance
  let t := a ≫ e.inv
  have hT : t ≫ V.ι = d K := by
    change (a ≫ e.inv) ≫ V.ι = _
    rw [Category.assoc]
    exact hG
  letI : IsDominant (t ≫ V.ι) := hT.symm ▸ inferInstanceAs (IsDominant (d K))
  letI : IsDominant t := IsDominant.of_comp_of_isOpenImmersion t V.ι
  refine ⟨e, hB, ext_of_isDominant_of_isSeparated (p K) hEq t ?_, hG⟩
  calc
    t ≫ (e.hom ≫ g) = a ≫ g := by simp only [t, Category.assoc, Iso.inv_hom_id_assoc]
    _ = hBranchNormalization_genericProjectivePoint K hζ := C.genericCubicEvaluation_toProjective K hζ
    _ = t ≫ (V.ι ≫ f) := by rw [← Category.assoc, hT, hGeneric]

/-- The compatible cubic chart with its base and projective maps. -/
theorem ExplicitBranchTransverseChart.has_compatibleGlobalCubicSpecChart
    {i : MaximalChart} (C : ExplicitBranchTransverseChart K i)
    {ζ : (X K).functionField} (hζ : IsPrimitiveRoot ζ 3)
    (f : Z K ⟶ branchProjectiveSpace K) (hf : f ≫ p K = n K ≫ toricStructureMap K)
    (hGeneric : d K ≫ f = hBranchNormalization_genericProjectivePoint K hζ) :
    letI := C.chartOpenImmersion
    letI := C.ground
    let U := C.chart ''ᵁ ⊤
    let V := n K ⁻¹ᵁ U
    let B := BranchCubicQuotient (C.branchSections ∘ C.perm)
    ∃ e : V.toScheme ≅ Spec (CommRingCat.of B),
      e.hom ≫ Spec.map (CommRingCat.ofHom (algebraMap C.ring B)) ≫ C.chart = V.ι ≫ n K ∧
      e.hom ≫ branchCubicToProjective K C.ring C.branchSections C.perm = V.ι ≫ f := by
  obtain ⟨e, hBase, hProj, _⟩ :=
    C.has_compatibleGlobalCubicSpecChart_withGenericPoint K hζ f hf hGeneric
  exact ⟨e, hBase, hProj⟩

end

end Uniruledness.AbelianCover
