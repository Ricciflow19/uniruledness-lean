import Uniruledness.AbelianCover.CotangentCechComplex
import Uniruledness.AbelianCover.NormalizationCotangentDeck

/-!
# Maps on the affine cotangent Čech complex
-/

namespace Uniruledness.AbelianCover

open AlgebraicGeometry CategoryTheory Opposite Uniruledness.AppendixA

universe u

noncomputable section

variable {K : Type u} [CommRing K] {L₀ : Type u} [CompleteLattice L₀]
variable {Index : Type} [DecidableEq Index]
variable {P Q : L₀ᵒᵖ ⥤ ModuleCat.{u} K} (α : P ⟶ Q) (U : Index → L₀)

private abbrev cechComponentMap (J : Finset Index) :
    ModulePresheafCechSection P U J →ₗ[K] ModulePresheafCechSection Q U J :=
  (α.app (op (J.inf U))).hom

private theorem modulePresheafCechMap_restrict {J T : Finset Index} (h : J ⊆ T)
    (x : ModulePresheafCechSection P U J) :
    modulePresheafCechRes Q U h (cechComponentMap α U J x) =
      cechComponentMap α U T (modulePresheafCechRes P U h x) := by
  let i : op (J.inf U) ⟶ op (T.inf U) :=
    (homOfLE (Finset.le_inf fun _ hi => Finset.inf_le (h hi))).op
  exact congrArg (fun m => m x) (α.naturality i).symm

set_option maxHeartbeats 3000000 in
set_option backward.isDefEq.respectTransparency false in
/-- Maps on nonempty intersections that commute with restrictions
induce a cochain map, without requiring a map over any other opens. -/
def modulePresheafCechMapBetweenCovers
    {L₁ : Type u} [CompleteLattice L₁] {Q₁ : L₁ᵒᵖ ⥤ ModuleCat.{u} K} (V : Index → L₁)
    (part : ∀ J : Finset Index, J.Nonempty →
      ModulePresheafCechSection P U J →ₗ[K] ModulePresheafCechSection Q₁ V J)
    (hPart : ∀ {J T : Finset Index} (h : J ⊆ T) (hJ : J.Nonempty) (hT : T.Nonempty)
      (y : ModulePresheafCechSection P U J),
      modulePresheafCechRes Q₁ V h (part J hJ y) =
        part T hT (modulePresheafCechRes P U h y)) :
    modulePresheafCechComplex P U ⟶ modulePresheafCechComplex Q₁ V where
  τ₁ := ModuleCat.ofHom (show ModulePresheafCechZero P U →ₗ[K] ModulePresheafCechZero Q₁ V from
    { toFun := fun c i => part {i} (by simp) (c i)
      map_add' := fun c b => funext fun i => (part {i} (by simp)).map_add (c i) (b i)
      map_smul' := fun r c => funext fun i => (part {i} (by simp)).map_smul r (c i) })
  τ₂ := ModuleCat.ofHom (show ModulePresheafCechOne P U →ₗ[K] ModulePresheafCechOne Q₁ V from
    { toFun := fun c i j => part {i, j} (by simp) (c i j)
      map_add' := fun c b => funext fun i => funext fun j => (part {i, j} (by simp)).map_add (c i j) (b i j)
      map_smul' := fun r c => funext fun i => funext fun j => (part {i, j} (by simp)).map_smul r (c i j) })
  τ₃ := ModuleCat.ofHom (show ModulePresheafCechTwo P U →ₗ[K] ModulePresheafCechTwo Q₁ V from
    { toFun := fun c i j k => part {i, j, k} (by simp) (c i j k)
      map_add' := fun c b => funext fun i => funext fun j => funext fun k =>
        (part {i, j, k} (by simp)).map_add (c i j k) (b i j k)
      map_smul' := fun r c => funext fun i => funext fun j => funext fun k =>
        (part {i, j, k} (by simp)).map_smul r (c i j k) })
  comm₁₂ := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro c
    funext i j
    let T : Finset Index := {i, j}
    let hi : ({i} : Finset Index) ⊆ T := by simp [T]
    let hj : ({j} : Finset Index) ⊆ T := by simp [T]
    change modulePresheafCechRes Q₁ V hj (part {j} (by simp) (c j)) -
      modulePresheafCechRes Q₁ V hi (part {i} (by simp) (c i)) =
        part T (by simp [T]) (modulePresheafCechRes P U hj (c j) - modulePresheafCechRes P U hi (c i))
    rw [map_sub, hPart hj (by simp) (by simp [T]), hPart hi (by simp) (by simp [T])]
  comm₂₃ := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro c
    funext i j k
    let T : Finset Index := {i, j, k}
    let hjk : ({j, k} : Finset Index) ⊆ T := by simp [T]
    let hik : ({i, k} : Finset Index) ⊆ T := by simp [T]
    let hij : ({i, j} : Finset Index) ⊆ T := by simp [T]
    change modulePresheafCechRes Q₁ V hjk (part {j, k} (by simp) (c j k)) -
      modulePresheafCechRes Q₁ V hik (part {i, k} (by simp) (c i k)) +
      modulePresheafCechRes Q₁ V hij (part {i, j} (by simp) (c i j)) =
        part T (by simp [T]) (modulePresheafCechRes P U hjk (c j k) -
          modulePresheafCechRes P U hik (c i k) + modulePresheafCechRes P U hij (c i j))
    rw [map_add, map_sub, hPart hjk (by simp) (by simp [T]), hPart hik (by simp) (by simp [T]),
      hPart hij (by simp) (by simp [T])]

/-- A comparison on the nonempty intersections of a single cover. -/
def modulePresheafCechMapOnCover
    (part : ∀ J : Finset Index, J.Nonempty →
      ModulePresheafCechSection P U J →ₗ[K] ModulePresheafCechSection Q U J)
    (hPart : ∀ {J T : Finset Index} (h : J ⊆ T) (hJ : J.Nonempty) (hT : T.Nonempty)
      (y : ModulePresheafCechSection P U J),
      modulePresheafCechRes Q U h (part J hJ y) =
        part T hT (modulePresheafCechRes P U h y)) :
    modulePresheafCechComplex P U ⟶ modulePresheafCechComplex Q U :=
  modulePresheafCechMapBetweenCovers U U part hPart

/-- A presheaf map induces a map of the affine Čech complexes through degree two. -/
def modulePresheafCechMap : modulePresheafCechComplex P U ⟶ modulePresheafCechComplex Q U :=
  modulePresheafCechMapOnCover U (fun J _ => cechComponentMap α U J)
    (fun h _ _ x => modulePresheafCechMap_restrict α U h x)

variable (K) (X : Scheme.{u}) [IsIntegral X] (L : Type u) [Field L] [Algebra X.functionField L]
variable (f : X ⟶ Spec (CommRingCat.of K))

/-- For a cover indexed by base opens, deck pullback acts on the Čech
complex of relative differentials on their preimages. -/
def normalizationCotangentCechDeck (σ : L ≃ₐ[X.functionField] L) (U : MaximalChart → X.Opens) :=
  modulePresheafCechMap (normalizationCotangentOverBaseDeck K X L f σ) U

end

end Uniruledness.AbelianCover
