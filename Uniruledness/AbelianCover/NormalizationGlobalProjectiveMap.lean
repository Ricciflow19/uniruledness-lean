import Uniruledness.AbelianCover.SeparatedCoverGluing
import Uniruledness.AbelianCover.TransverseCubicProjectivePoint

/-!
# The global map of the normalization to the space of branch coordinates
-/

namespace Uniruledness.AbelianCover

open AlgebraicGeometry CategoryTheory Limits TopologicalSpace Uniruledness.AppendixA

noncomputable section

universe u

variable (K : Type u) [Field K] [CharZero K]

local instance globalProjectiveBaseIntegral : IsIntegral (toricScheme K) := toricScheme_isIntegral K

private abbrev X := toricScheme K
private abbrev F := (X K).functionField

variable [CharZero (F K)]

private abbrev L := KummerField (hBranchRatio K)
private abbrev Z := toricKummerCover K (hBranchRatio K)
private abbrev n := toricKummerCoverMap K (hBranchRatio K)
private abbrev p := branchProjectiveStructureMap K

set_option maxRecDepth 3072 in
set_option maxHeartbeats 16000000 in
set_option backward.isDefEq.respectTransparency false in
/-- The transverse projective-coordinate maps glue over the ground field.
At every base point the glued map is the projective projection of the
closed local product model. -/
theorem hBranchNormalization_has_globalProjectiveMap_withGenericPoint
    {ζ : F K} (hζ : IsPrimitiveRoot ζ 3) :
    ∃ f : Z K ⟶ branchProjectiveSpace K,
      f ≫ p K = n K ≫ toricStructureMap K ∧
      extensionToNormalization (X K) (L K) ≫ f = hBranchNormalization_genericProjectivePoint K hζ ∧
      ∀ x : X K, ∃ (i : MaximalChart) (C : ExplicitBranchTransverseChart K i),
        letI := C.chartOpenImmersion
        letI := C.ground
        let U := C.chart ''ᵁ ⊤
        let V := n K ⁻¹ᵁ U
        let k := Spec.map (CommRingCat.ofHom (algebraMap K C.ring))
        x ∈ U ∧ ∃ j : V.toScheme ⟶ pullback k (p K),
          IsClosedImmersion j ∧ j ≫ pullback.fst k (p K) ≫ C.chart = V.ι ≫ n K ∧
          j ≫ pullback.snd k (p K) = V.ι ≫ f := by
  classical
  have h (x : X K) : ∃ (i : MaximalChart) (C : ExplicitBranchTransverseChart K i),
      letI := C.chartOpenImmersion
      x ∈ C.chart ''ᵁ ⊤ := by
    obtain ⟨i, q, rfl⟩ := hBranchPolynomialCharts_cover K x
    obtain ⟨C, hC⟩ := hBranchNormalization_transverse_neighbourhood K i q hζ
    exact ⟨i, C, hC⟩
  choose i C hC using h
  let U (x : X K) : (X K).Opens := by
    letI := (C x).chartOpenImmersion
    exact (C x).chart ''ᵁ ⊤
  let V (x : X K) := n K ⁻¹ᵁ U x
  let k (x : X K) : Spec (C x).ring ⟶ Spec (CommRingCat.of K) := by
    letI := (C x).ground
    exact Spec.map (CommRingCat.ofHom (algebraMap K (C x).ring))
  let D := Spec (CommRingCat.of (L K))
  let d : D ⟶ Z K := extensionToNormalization (X K) (L K)
  let a : D ⟶ branchProjectiveSpace K := hBranchNormalization_genericProjectivePoint K hζ
  have hLocal (x : X K) :
      ∃ (d' : D ⟶ (V x).toScheme) (j : (V x).toScheme ⟶ pullback (k x) (p K)),
        IsClosedImmersion j ∧ d' ≫ (V x).ι = d ∧
        j ≫ pullback.fst (k x) (p K) ≫ (C x).chart = (V x).ι ≫ n K ∧
        d' ≫ j ≫ pullback.snd (k x) (p K) = a :=
    ExplicitBranchTransverseChart.has_projectiveProductModel_withGenericPoint K (C x) hζ
  choose di j hJ hd hF hA using hLocal
  have hCover : IsOpenCover U := by
    apply top_unique
    intro x _
    exact TopologicalSpace.Opens.mem_iSup.mpr ⟨x, hC x⟩
  let O : (Z K).OpenCover := (Z K).openCoverOfIsOpenCover V (hCover.comap (n K).base.hom)
  let f (x : X K) : (V x).toScheme ⟶ branchProjectiveSpace K := j x ≫ pullback.snd (k x) (p K)
  have hBase (x : X K) :
      f x ≫ p K = (V x).ι ≫ n K ≫ toricStructureMap K := by
    calc
      f x ≫ p K = j x ≫ pullback.fst (k x) (p K) ≫ k x := by
        rw [show f x = j x ≫ pullback.snd (k x) (p K) from rfl, Category.assoc,
          ← pullback.condition]
      _ = j x ≫ pullback.fst (k x) (p K) ≫ (C x).chart ≫ toricStructureMap K := by
        rw [show (C x).chart ≫ toricStructureMap K = k x from (C x).overGround]
      _ = (V x).ι ≫ n K ≫ toricStructureMap K := by
        rw [← Category.assoc (pullback.fst (k x) (p K)), ← Category.assoc (j x), hF x, Category.assoc]
  have hGeneric : d ≫ (n K ≫ toricStructureMap K) = a ≫ p K := by
    let x : X K := Classical.choice (inferInstance : Nonempty (X K))
    rw [← hd x, Category.assoc, ← hBase x, ← Category.assoc]
    have h : di x ≫ f x = a := hA x
    rw [h]
  letI : IsSeparated (p K) := by
    unfold p branchProjectiveStructureMap
    infer_instance
  letI : IsDominant d := by
    let x : X K := Classical.choice (inferInstance : Nonempty (X K))
    letI := (C x).chartOpenImmersion
    letI : Nonempty (U x) := ⟨⟨x, hC x⟩⟩
    have hU : IsAffineOpen (U x) := by
      change IsAffineOpen ((C x).chart ''ᵁ ⊤)
      rw [(C x).chart.image_top_eq_opensRange]
      exact isAffineOpen_opensRange (C x).chart
    exact extensionToNormalization_isDominant_of_affine (X K) (L K) (U x) hU
  obtain ⟨g, ⟨hg, hG⟩, _⟩ := glueOver_of_dominant (n K ≫ toricStructureMap K)
    (p K) O d a hGeneric di hd f hBase hA
  refine ⟨g, hg, ?_, fun x => ⟨i x, C x, hC x, j x, hJ x, hF x, (hG x).symm⟩⟩
  let x : X K := Classical.choice (inferInstance : Nonempty (X K))
  change d ≫ g = a
  rw [← hd x, Category.assoc]
  exact (congrArg (fun m => di x ≫ m) (hG x)).trans (hA x)

/-- The global branch projective map is the second projection of
closed transverse chart models over an open cover of the base. -/
theorem hBranchNormalization_has_globalProjectiveMap {ζ : F K} (hζ : IsPrimitiveRoot ζ 3) :
    ∃ f : Z K ⟶ branchProjectiveSpace K,
      f ≫ p K = n K ≫ toricStructureMap K ∧
      ∀ x : X K, ∃ (i : MaximalChart) (C : ExplicitBranchTransverseChart K i),
        letI := C.chartOpenImmersion
        letI := C.ground
        let U := C.chart ''ᵁ ⊤
        let V := n K ⁻¹ᵁ U
        let k := Spec.map (CommRingCat.ofHom (algebraMap K C.ring))
        x ∈ U ∧ ∃ j : V.toScheme ⟶ pullback k (p K),
          IsClosedImmersion j ∧ j ≫ pullback.fst k (p K) ≫ C.chart = V.ι ≫ n K ∧
          j ≫ pullback.snd k (p K) = V.ι ≫ f := by
  obtain ⟨f, hf, _, h⟩ := hBranchNormalization_has_globalProjectiveMap_withGenericPoint K hζ
  exact ⟨f, hf, h⟩

end

end Uniruledness.AbelianCover
