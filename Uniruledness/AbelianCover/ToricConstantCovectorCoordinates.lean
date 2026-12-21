import Uniruledness.AbelianCover.ToricAnalyticLogRay

/-!
# Three coordinates for the constant logarithmic toric cotangent cocycles
-/

namespace Uniruledness.AbelianCover

open Uniruledness.AppendixA

noncomputable section

private abbrev V := Fin 3 → ℂ
private abbrev Edges := MaximalChart → MaximalChart → V

/-- A constant logarithmic edge cocycle is additive on triples and
has zero residue on each ray shared by its two charts. -/
def toricConstantCovectorCycles : Submodule ℂ Edges where
  carrier := {c | (∀ i j l, c i l = c i j + c j l) ∧
    ∀ i j a, a ∈ cechCommonRays {i,j} → toricAnalyticLogRay a (c i j) = 0}
  zero_mem' := by simp
  add_mem' {c b} hc hb := by
    refine ⟨?_,?_⟩
    · intro i j l
      change c i l + b i l = c i j + b i j + (c j l + b j l)
      rw [hc.1 i j l,hb.1 i j l]
      abel
    · intro i j a ha
      change toricAnalyticLogRay a (c i j + b i j) = 0
      rw [map_add,hc.2 i j a ha,hb.2 i j a ha,add_zero]
  smul_mem' r c hc := by
    refine ⟨?_,?_⟩
    · intro i j l
      change r • c i l = r • c i j + r • c j l
      rw [hc.1 i j l,smul_add]
    · intro i j a ha
      change toricAnalyticLogRay a (r • c i j) = 0
      rw [map_smul,hc.2 i j a ha,smul_zero]

private abbrev rayChart (a : Fin 6) := (exists_maximalChart_ray a).choose

private theorem rayChart_mem (a : Fin 6) : a ∈ chartFacets (rayChart a) :=
  (exists_maximalChart_ray a).choose_spec

private def rayCoordinates (a : Fin 6) : toricConstantCovectorCycles →ₗ[ℂ] ℂ where
  toFun c := toricAnalyticLogRay a (c.val 0 (rayChart a))
  map_add' _ _ := map_add _ _ _
  map_smul' r c := by
    change toricAnalyticLogRay a (r • c.val 0 (rayChart a)) = r • toricAnalyticLogRay a (c.val 0 (rayChart a))
    exact map_smul _ _ _

set_option backward.isDefEq.respectTransparency false in
private theorem rayCoordinates_eq (c : toricConstantCovectorCycles) (i : MaximalChart) (a : Fin 6)
    (ha : a ∈ chartFacets i) :
    rayCoordinates a c = toricAnalyticLogRay a (c.val 0 i) := by
  have hmem : a ∈ cechCommonRays {i,rayChart a} := by
    rw [mem_cechCommonRays]
    intro j hj
    simp only [Finset.mem_insert,Finset.mem_singleton] at hj
    rcases hj with rfl | rfl
    · exact ha
    · exact rayChart_mem a
  have h := c.property.1 0 i (rayChart a)
  change toricAnalyticLogRay a (c.val 0 (rayChart a)) = _
  rw [h,map_add,c.property.2 i (rayChart a) a hmem,add_zero]

private theorem rayCoordinates_zero_of_chartZero (c : toricConstantCovectorCycles) (a : Fin 6)
    (ha : a ∈ chartFacets 0) : rayCoordinates a c = 0 := by
  have h := c.property.1 0 0 0
  have hz : c.val 0 0 = 0 := by
    change c.val 0 0 = c.val 0 0 + c.val 0 0 at h
    exact add_left_cancel (h.symm.trans (add_zero _).symm)
  rw [rayCoordinates_eq c 0 a ha,hz,map_zero]

/-- The three rays outside the initial vertex give all constant
logarithmic cocycle coordinates. -/
def toricConstantCovectorCoordinates : toricConstantCovectorCycles →ₗ[ℂ] V :=
  LinearMap.pi fun k => rayCoordinates (![0,1,4] k)

theorem toricRayEvaluation_injective (i : MaximalChart) :
    Function.Injective (fun v : V => fun k => toricAnalyticLogRay (chartFacet i k) v) := by
  let F : V →ₗ[ℂ] V := LinearMap.pi (fun k => (toricAnalyticLogRay (chartFacet i k)).toLinearMap)
  change Function.Injective F
  apply LinearMap.injective_iff_surjective.mpr
  intro v
  refine ⟨toricAnalyticLogCoordinates i 1 v,?_⟩
  funext k
  change toricAnalyticLogRay (chartFacet i k) (toricAnalyticLogCoordinates i 1 v) = v k
  rw [toricAnalyticLogRay_logCoordinates,Pi.one_apply,one_mul]

set_option maxHeartbeats 2500000 in
/-- The three coordinates detect every constant cocycle on the actual
toric fan. -/
theorem toricConstantCovectorCoordinates_injective :
    Function.Injective toricConstantCovectorCoordinates := by
  apply LinearMap.ker_eq_bot.mp
  apply le_antisymm _ bot_le
  intro c hc
  have hZero : toricConstantCovectorCoordinates c = 0 := LinearMap.mem_ker.mp hc
  have hR (a : Fin 6) : rayCoordinates a c = 0 := by
    have h₀ := congrFun hZero (0 : Fin 3)
    have h₁ := congrFun hZero (1 : Fin 3)
    have h₂ := congrFun hZero (2 : Fin 3)
    change rayCoordinates 0 c = 0 at h₀
    change rayCoordinates 1 c = 0 at h₁
    change rayCoordinates 4 c = 0 at h₂
    fin_cases a
    · exact h₀
    · exact h₁
    · exact rayCoordinates_zero_of_chartZero c _ (by decide)
    · exact rayCoordinates_zero_of_chartZero c _ (by decide)
    · exact h₂
    · exact rayCoordinates_zero_of_chartZero c _ (by decide)
  have hV (i : MaximalChart) : c.val 0 i = 0 := by
    apply toricRayEvaluation_injective i
    funext k
    change toricAnalyticLogRay (chartFacet i k) (c.val 0 i) = toricAnalyticLogRay (chartFacet i k) 0
    rw [map_zero,← rayCoordinates_eq c i (chartFacet i k) (Finset.mem_image.mpr ⟨k,Finset.mem_univ _,rfl⟩),hR]
  change c = 0
  apply Subtype.ext
  funext i j
  have h := c.property.1 0 i j
  rw [hV j,hV i,zero_add] at h
  exact h.symm

end
end Uniruledness.AbelianCover
