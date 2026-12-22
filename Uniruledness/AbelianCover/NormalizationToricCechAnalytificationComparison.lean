import Uniruledness.AbelianCover.NormalizationToricCechAnalytificationOnBaseSurjective

/-!
# Identifying the base-cover comparison with normalization analytification
-/

namespace Uniruledness.AbelianCover

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace Uniruledness.AppendixA

noncomputable section

local instance toricAnalytificationComparisonIntegral : IsIntegral (toricScheme ℂ) := toricScheme_isIntegral ℂ
local instance toricAnalytificationComparisonCharZero : CharZero (toricScheme ℂ).functionField :=
  hBranchToricFunctionField_charZero ℂ

private abbrev X := toricKummerCover ℂ (hBranchRatio ℂ)
private abbrev n := toricKummerCoverMap ℂ (hBranchRatio ℂ)
private abbrev S := TopCat.ofHom ⟨normalizationComplexPointSupport, normalizationComplexPointSupport_continuous⟩
private abbrev f := normalizationComplexProjectionTopCat
private abbrev F := normalizationAnalyticCotangentSheaf.obj
private abbrev R := schemeCotangentPresheaf ℂ (n ≫ toricStructureMap ℂ)
private abbrev Q := normalizationAnalyticCotangentOnZariskiOpens
private abbrev U := toricCechChartOpen ℂ
private abbrev W := toricAnalyticVertexOpen
private abbrev N (i : MaximalChart) := n ⁻¹ᵁ U i
private abbrev E (i : MaximalChart) := normalizationToricAnalyticOpen i

private theorem cover_eq : f.frameHom ∘ W = E :=
  funext fun i => (normalizationToricAnalyticOpen_eq_vertexPreimage i).symm

private theorem coverPreimageAffine (i : MaximalChart) : IsAffineOpen (N i) := by
  have h := toricCechIntersection_isAffine ℂ {i} (by simp)
  rw [Finset.inf_singleton] at h
  exact h.preimage n

private abbrev a := modulePresheafCechChangeOpenLattice n.base.frameHom R U
private abbrev b := normalizationCotangentCechAnalytification N coverPreimageAffine
private abbrev c := modulePresheafCechChangeOpenLattice S.frameHom F N
private abbrev y := modulePresheafCechChangeOpenLattice f.frameHom F W

private def k : modulePresheafCechComplex F (f.frameHom ∘ W) ⟶ modulePresheafCechComplex F E :=
  eqToHom (congrArg (modulePresheafCechComplex F) cover_eq)

private theorem frameHom_intersection {X Y : Type} [CompleteLattice X] [CompleteLattice Y]
    (m : FrameHom X Y) (J : Finset MaximalChart) (V : MaximalChart → X) :
    m (J.inf V) = J.inf (m ∘ V) := by
  induction J using Finset.induction_on with
  | empty => simp
  | insert i J hi ih => simp [Finset.inf_insert, ih]

set_option backward.isDefEq.respectTransparency false in
private theorem sectionCongr_trans {L : Type} [CompleteLattice L]
    (P : Lᵒᵖ ⥤ ModuleCat ℂ) {X Y Z : L} (e₁ : X = Y) (e₂ : Y = Z) (ω : P.obj (op X)) :
    modulePresheafSectionCongr P e₂ (modulePresheafSectionCongr P e₁ ω) =
      modulePresheafSectionCongr P (e₁.trans e₂) ω := by
  subst Y Z
  rfl

set_option backward.isDefEq.respectTransparency false in
private theorem affineAnalytification_congr {X₁ X₂ : X.Opens} (e : X₁ = X₂)
    (h₁ : IsAffineOpen X₁) (h₂ : IsAffineOpen X₂) (ω : R.obj (op X₁)) :
    normalizationAffineCotangentSection h₂ (modulePresheafSectionCongr R e ω) =
      modulePresheafSectionCongr F (congrArg normalizationComplexOpen e) (normalizationAffineCotangentSection h₁ ω) := by
  subst X₂
  rfl

set_option backward.isDefEq.respectTransparency false in
private theorem coverTransport_one {L : Type} [CompleteLattice L] (P : Lᵒᵖ ⥤ ModuleCat ℂ)
    {V₁ V₂ : MaximalChart → L} (e : V₁ = V₂)
    (x : ModulePresheafCechOne P V₁) (i j : MaximalChart) :
    (eqToHom (congrArg (modulePresheafCechComplex P) e)).τ₂ x i j =
      modulePresheafSectionCongr P (congrArg (fun V => ({i, j} : Finset MaximalChart).inf V) e) (x i j) := by
  subst V₂
  rfl

set_option maxRecDepth 3072 in
set_option maxHeartbeats 16000000 in
set_option backward.isDefEq.respectTransparency false in
private theorem comparison_one :
    (a ≫ b ≫ c).τ₂ = (normalizationToricCechAnalytificationOnBase ≫ y ≫ k).τ₂ := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro ω
  funext i j
  let J : Finset MaximalChart := {i, j}
  let hJ : J.Nonempty := ⟨i, by simp [J]⟩
  let e₁ := schemePreimage_cechInf n U J
  let e₂ : S.frameHom (J.inf N) = J.inf E := frameHom_intersection S.frameHom J N
  let e₃ := normalizationToricCechAnalyticIntersection_eq J
  let e₄ : f.frameHom (J.inf W) = J.inf (f.frameHom ∘ W) := frameHom_intersection f.frameHom J W
  let e₅ := congrArg (fun V => J.inf V) cover_eq
  let h₁ := (toricCechIntersection_isAffine ℂ J hJ).preimage n
  have h₂ : IsAffineOpen (J.inf N) := e₁ ▸ h₁
  have hPre : a.τ₂ ω i j = modulePresheafSectionCongr R e₁ (ω i j) := rfl
  let ω' := normalizationAffineCotangentSection h₁ (ω i j)
  change modulePresheafSectionCongr F e₂ (normalizationAffineCotangentSection h₂ (a.τ₂ ω i j)) =
    k.τ₂ (y.τ₂ (normalizationToricCechAnalytificationOnBase.τ₂ ω)) i j
  have hBase : y.τ₂ (normalizationToricCechAnalytificationOnBase.τ₂ ω) i j =
      modulePresheafSectionCongr F e₄ (modulePresheafSectionCongr F e₃ ω') := rfl
  let η := y.τ₂ (normalizationToricCechAnalytificationOnBase.τ₂ ω)
  have hK : k.τ₂ η i j = modulePresheafSectionCongr F e₅ (η i j) :=
    coverTransport_one F cover_eq η i j
  let left := congrArg (modulePresheafSectionCongr F e₂)
    ((congrArg (normalizationAffineCotangentSection h₂) hPre).trans
      (affineAnalytification_congr e₁ h₁ h₂ (ω i j)))
  let right := hK.trans (congrArg (modulePresheafSectionCongr F e₅) hBase)
  exact left.trans ((sectionCongr_trans F (congrArg normalizationComplexOpen e₁) e₂ ω').trans
    (((congrArg (modulePresheafSectionCongr F e₅) (sectionCongr_trans F e₃ e₄ ω')).trans
      (sectionCongr_trans F (e₃.trans e₄) e₅ ω')).symm.trans right.symm))

set_option maxRecDepth 3072 in
set_option maxHeartbeats 18500000 in
set_option backward.isDefEq.respectTransparency false in
/-- Every holomorphic cotangent Čech class on the actual normalization's
toric preimage cover has a regular algebraic representative. -/
theorem normalizationToricPreimageCechAnalytification_surjective :
    Function.Surjective normalizationToricPreimageCechAnalytification := by
  have hy : Function.Surjective (modulePresheafCechHOneMap y) := by
    change Function.Surjective (modulePresheafCechHOneChangeOpenLattice f.frameHom F W)
    rw [← modulePresheafCechHOneChangeOpenLatticeEquiv_toLinearMap]
    exact (modulePresheafCechHOneChangeOpenLatticeEquiv f.frameHom F W).surjective
  have hk : Function.Surjective (modulePresheafCechHOneMap k) := by
    have h (V : MaximalChart → Opens normalizationComplexPoints) (e : f.frameHom ∘ W = V) :
        Function.Surjective (modulePresheafCechHOneMap (eqToHom (congrArg (modulePresheafCechComplex F) e))) := by
      subst V
      change Function.Surjective (modulePresheafCechHOneMap (𝟙 (modulePresheafCechComplex F (f.frameHom ∘ W))))
      rw [modulePresheafCechHOneMap_id]
      exact Function.surjective_id
    exact h E cover_eq
  have hc : Function.Injective (modulePresheafCechHOneMap c) := by
    change Function.Injective (modulePresheafCechHOneChangeOpenLattice S.frameHom F N)
    rw [← modulePresheafCechHOneChangeOpenLatticeEquiv_toLinearMap]
    exact (modulePresheafCechHOneChangeOpenLatticeEquiv S.frameHom F N).injective
  have he := modulePresheafCechHOneMap_eq_of_one_eq _ _ comparison_one
  intro q
  obtain ⟨x, hx⟩ := (hk.comp (hy.comp normalizationToricCechAnalytificationOnBase_surjective))
    (modulePresheafCechHOneMap c q)
  refine ⟨modulePresheafCechHOneMap a x, hc ?_⟩
  have hMap : normalizationToricPreimageCechAnalytification = modulePresheafCechHOneMap b := rfl
  rw [hMap]
  have h := DFunLike.congr_fun he x
  simp only [modulePresheafCechHOneMap_comp] at h
  exact h.trans hx

end

end Uniruledness.AbelianCover
