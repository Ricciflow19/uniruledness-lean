import Uniruledness.AbelianCover.CotangentCechComplex
import Uniruledness.AbelianCover.NormalizationCotangentDeck

/-!
# Maps on the affine cotangent Čech complex
-/

namespace Uniruledness.AbelianCover

open AlgebraicGeometry CategoryTheory Opposite Uniruledness.AppendixA

universe u

noncomputable section

variable {K : Type u} [CommRing K] {X : Scheme.{u}}
variable {P Q : X.Opensᵒᵖ ⥤ ModuleCat.{u} K} (α : P ⟶ Q) (U : MaximalChart → X.Opens)

private abbrev cechComponentMap (J : Finset MaximalChart) :
    ModulePresheafCechSection P U J →ₗ[K] ModulePresheafCechSection Q U J :=
  (α.app (op (J.inf U))).hom

private theorem modulePresheafCechMap_restrict {J T : Finset MaximalChart} (h : J ⊆ T)
    (x : ModulePresheafCechSection P U J) :
    modulePresheafCechRes Q U h (cechComponentMap α U J x) =
      cechComponentMap α U T (modulePresheafCechRes P U h x) := by
  let i : op (J.inf U) ⟶ op (T.inf U) :=
    (homOfLE (Finset.le_inf fun _ hi => Finset.inf_le (h hi))).op
  exact congrArg (fun m => m x) (α.naturality i).symm

set_option maxHeartbeats 3000000 in
set_option backward.isDefEq.respectTransparency false in
/-- A presheaf map induces a map of the affine Čech complexes through
degree two. -/
def modulePresheafCechMap : modulePresheafCechComplex P U ⟶ modulePresheafCechComplex Q U where
  τ₁ := ModuleCat.ofHom (show ModulePresheafCechZero P U →ₗ[K] ModulePresheafCechZero Q U from
    { toFun := fun c i => cechComponentMap α U {i} (c i)
      map_add' := fun c b => funext fun i => (cechComponentMap α U {i}).map_add (c i) (b i)
      map_smul' := fun r c => funext fun i => (cechComponentMap α U {i}).map_smul r (c i) })
  τ₂ := ModuleCat.ofHom (show ModulePresheafCechOne P U →ₗ[K] ModulePresheafCechOne Q U from
    { toFun := fun c i j => cechComponentMap α U {i, j} (c i j)
      map_add' := fun c b => funext fun i => funext fun j => (cechComponentMap α U {i, j}).map_add (c i j) (b i j)
      map_smul' := fun r c => funext fun i => funext fun j => (cechComponentMap α U {i, j}).map_smul r (c i j) })
  τ₃ := ModuleCat.ofHom (show ModulePresheafCechTwo P U →ₗ[K] ModulePresheafCechTwo Q U from
    { toFun := fun c i j k => cechComponentMap α U {i, j, k} (c i j k)
      map_add' := fun c b => funext fun i => funext fun j => funext fun k =>
        (cechComponentMap α U {i, j, k}).map_add (c i j k) (b i j k)
      map_smul' := fun r c => funext fun i => funext fun j => funext fun k =>
        (cechComponentMap α U {i, j, k}).map_smul r (c i j k) })
  comm₁₂ := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro c
    funext i j
    let T : Finset MaximalChart := {i, j}
    let hi : ({i} : Finset MaximalChart) ⊆ T := by simp [T]
    let hj : ({j} : Finset MaximalChart) ⊆ T := by simp [T]
    change modulePresheafCechRes Q U hj (cechComponentMap α U {j} (c j)) -
      modulePresheafCechRes Q U hi (cechComponentMap α U {i} (c i)) =
        cechComponentMap α U T (modulePresheafCechRes P U hj (c j) - modulePresheafCechRes P U hi (c i))
    rw [map_sub, modulePresheafCechMap_restrict α U hj, modulePresheafCechMap_restrict α U hi]
  comm₂₃ := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro c
    funext i j k
    let T : Finset MaximalChart := {i, j, k}
    let hjk : ({j, k} : Finset MaximalChart) ⊆ T := by simp [T]
    let hik : ({i, k} : Finset MaximalChart) ⊆ T := by simp [T]
    let hij : ({i, j} : Finset MaximalChart) ⊆ T := by simp [T]
    change modulePresheafCechRes Q U hjk (cechComponentMap α U {j, k} (c j k)) -
      modulePresheafCechRes Q U hik (cechComponentMap α U {i, k} (c i k)) +
      modulePresheafCechRes Q U hij (cechComponentMap α U {i, j} (c i j)) =
        cechComponentMap α U T (modulePresheafCechRes P U hjk (c j k) -
          modulePresheafCechRes P U hik (c i k) + modulePresheafCechRes P U hij (c i j))
    rw [map_add, map_sub, modulePresheafCechMap_restrict α U hjk, modulePresheafCechMap_restrict α U hik,
      modulePresheafCechMap_restrict α U hij]

variable (K X) [IsIntegral X] (L : Type u) [Field L] [Algebra X.functionField L]
variable (f : X ⟶ Spec (CommRingCat.of K))

/-- For a cover indexed by base opens, deck pullback acts on the Čech
complex of relative differentials on their preimages. -/
def normalizationCotangentCechDeck (σ : L ≃ₐ[X.functionField] L) (U : MaximalChart → X.Opens) :=
  modulePresheafCechMap (normalizationCotangentOverBaseDeck K X L f σ) U

end

end Uniruledness.AbelianCover
