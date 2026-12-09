import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.Tactic.Abel
import Uniruledness.AbelianCover.SchemeCotangentPresheaf
import Uniruledness.AbelianCover.ExplicitNormalizationCechCoordinates

/-!
# The first affine Čech complex of the actual cotangent section rings
-/

namespace Uniruledness.AbelianCover

open AlgebraicGeometry CategoryTheory Opposite Uniruledness.AppendixA

universe u

noncomputable section

variable {K : Type u} [CommRing K] {X : Scheme.{u}}
variable (P : X.Opensᵒᵖ ⥤ ModuleCat.{u} K) (U : MaximalChart → X.Opens)

private theorem moduleCechOpen_le {J T : Finset MaximalChart} (h : J ⊆ T) :
    T.inf U ≤ J.inf U :=
  Finset.le_inf fun i hi => Finset.inf_le (h hi)

abbrev ModulePresheafCechSection (J : Finset MaximalChart) := P.obj (op (J.inf U))

abbrev ModulePresheafCechZero := ∀ i : MaximalChart, ModulePresheafCechSection P U {i}
abbrev ModulePresheafCechOne := ∀ i j : MaximalChart, ModulePresheafCechSection P U {i, j}
abbrev ModulePresheafCechTwo := ∀ i j k : MaximalChart, ModulePresheafCechSection P U {i, j, k}

def modulePresheafCechRes {J T : Finset MaximalChart} (h : J ⊆ T) :
    ModulePresheafCechSection P U J →ₗ[K] ModulePresheafCechSection P U T :=
  (P.map (homOfLE (moduleCechOpen_le U h)).op).hom

private theorem modulePresheafCechRes_comp {J T V : Finset MaximalChart} (h : J ⊆ T) (g : T ⊆ V)
    (x : ModulePresheafCechSection P U J) :
    modulePresheafCechRes P U g (modulePresheafCechRes P U h x) =
      modulePresheafCechRes P U (h.trans g) x := by
  change (P.map (homOfLE (moduleCechOpen_le U g)).op)
      ((P.map (homOfLE (moduleCechOpen_le U h)).op) x) = _
  rw [← ConcreteCategory.comp_apply, ← Functor.map_comp] <;> rfl

def modulePresheafCechDifferentialZero :
    ModulePresheafCechZero P U →ₗ[K] ModulePresheafCechOne P U :=
  LinearMap.pi fun i => LinearMap.pi fun j =>
    (modulePresheafCechRes P U (show ({j} : Finset MaximalChart) ⊆ {i, j} by simp)).comp
        (LinearMap.proj j) -
      (modulePresheafCechRes P U (show ({i} : Finset MaximalChart) ⊆ {i, j} by simp)).comp
        (LinearMap.proj i)

private def modulePresheafCechOneEval (i j : MaximalChart) :
    ModulePresheafCechOne P U →ₗ[K] ModulePresheafCechSection P U {i, j} where
  toFun c := c i j
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private theorem modulePresheafCechOneEval_apply (i j : MaximalChart)
    (c : ModulePresheafCechOne P U) :
    modulePresheafCechOneEval P U i j c = c i j := rfl

def modulePresheafCechDifferentialOne :
    ModulePresheafCechOne P U →ₗ[K] ModulePresheafCechTwo P U :=
  LinearMap.pi fun i => LinearMap.pi fun j => LinearMap.pi fun k =>
    (modulePresheafCechRes P U (show ({j, k} : Finset MaximalChart) ⊆ {i, j, k} by simp)).comp
        (modulePresheafCechOneEval P U j k) -
      (modulePresheafCechRes P U (show ({i, k} : Finset MaximalChart) ⊆ {i, j, k} by simp)).comp
        (modulePresheafCechOneEval P U i k) +
      (modulePresheafCechRes P U (show ({i, j} : Finset MaximalChart) ⊆ {i, j, k} by simp)).comp
        (modulePresheafCechOneEval P U i j)

set_option maxHeartbeats 2200000 in
theorem modulePresheafCechDifferentialOne_comp_zero :
    (modulePresheafCechDifferentialOne P U).comp (modulePresheafCechDifferentialZero P U) = 0 := by
  apply LinearMap.ext
  intro c
  funext i j k
  simp only [modulePresheafCechDifferentialOne, modulePresheafCechDifferentialZero,
    LinearMap.pi_apply, LinearMap.comp_apply, LinearMap.proj_apply, LinearMap.sub_apply,
    LinearMap.add_apply, LinearMap.zero_apply, Pi.sub_apply, Pi.add_apply, Pi.zero_apply,
    modulePresheafCechOneEval_apply, map_sub, modulePresheafCechRes_comp]
  abel

/-- The first three affine Čech cochain modules with their differentials. -/
def modulePresheafCechComplex : ShortComplex (ModuleCat.{u} K) :=
  ShortComplex.mk (ModuleCat.ofHom (modulePresheafCechDifferentialZero P U))
    (ModuleCat.ofHom (modulePresheafCechDifferentialOne P U)) (by
      apply ModuleCat.hom_ext
      exact modulePresheafCechDifferentialOne_comp_zero P U)

end

noncomputable section

variable (K : Type u) [Field K] [CharZero K]

local instance normalizationCotangentBaseIntegral : IsIntegral (toricScheme K) := toricScheme_isIntegral K

variable [CharZero (toricScheme K).functionField]

/-- The complex of actual relative Kähler differentials on the eight
preimage charts and their affine intersections. -/
def normalizationCotangentCechComplex : ShortComplex (ModuleCat.{u} K) :=
  let f := toricKummerCoverMap K (hBranchRatio K)
  modulePresheafCechComplex (schemeCotangentPresheaf K (f ≫ toricStructureMap K))
    (fun i => f ⁻¹ᵁ toricCechChartOpen K i)

end

end Uniruledness.AbelianCover
