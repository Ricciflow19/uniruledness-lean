import Uniruledness.AbelianCover.ToricUntwistedLaurentCocycle
import Uniruledness.AbelianCover.ToricCotangentVertexSections
import Uniruledness.AbelianCover.CotangentCechFamilyDecomposition

/-!
# First analytic cotangent Čech cohomology on the toric vertex cover
-/

namespace Uniruledness.AbelianCover

open CategoryTheory Opposite Set TopologicalSpace Uniruledness.AppendixA

noncomputable section

private abbrev V := Fin 3 → ℂ
private abbrev Ω := V →L[ℂ] ℂ
private abbrev C := toricComplexVertexChart
private abbrev U := toricAnalyticVertexOpen
private abbrev P := holomorphicCotangentPresheaf C
private abbrev d := toricTrivialCotangentDivisor
private abbrev overlap (i : MaximalChart) (J : Finset MaximalChart) :=
  puncturedCoordinates (toricCechPuncturedCoordinates i J)
private abbrev Cycles := (modulePresheafCechDifferentialOne P U).ker
private abbrev Boundaries := cechOneBoundaries (modulePresheafCechDifferentialZero P U)
  (modulePresheafCechDifferentialOne P U) (modulePresheafCech_square P U)

private theorem edge_add (a b : ModulePresheafCechOne P U) (i j : MaximalChart) :
    EqOn (toricCotangentEdgeCoordinates (a+b) i j)
      (toricCotangentEdgeCoordinates a i j + toricCotangentEdgeCoordinates b i j) (overlap i {i,j}) := by
  intro x hx
  have hD : x ∈ cotangentChartDomain C (({i,j} : Finset MaximalChart).inf U) i :=
    (Set.ext_iff.mp (toricCotangentChartDomain_eq i {i,j}) x).mpr hx
  have h (z : ModulePresheafCechOne P U) :
      toricCotangentEdgeCoordinates z i j x = (z i j).val i ⟨x,hD⟩ :=
    holomorphicCotangentCoordinates_apply C _ _ i x hD
  calc
    toricCotangentEdgeCoordinates (a+b) i j x = ((a+b) i j).val i ⟨x,hD⟩ := h _
    _ = (a i j).val i ⟨x,hD⟩ + (b i j).val i ⟨x,hD⟩ := rfl
    _ = (toricCotangentEdgeCoordinates a i j + toricCotangentEdgeCoordinates b i j) x :=
      (congrArg₂ (· + ·) (h a) (h b)).symm

private theorem edge_smul (a : ModulePresheafCechOne P U) (r : ℂ) (i j : MaximalChart) :
    EqOn (toricCotangentEdgeCoordinates (r • a) i j)
      (r • toricCotangentEdgeCoordinates a i j) (overlap i {i,j}) := by
  intro x hx
  have hD : x ∈ cotangentChartDomain C (({i,j} : Finset MaximalChart).inf U) i :=
    (Set.ext_iff.mp (toricCotangentChartDomain_eq i {i,j}) x).mpr hx
  have h (z : ModulePresheafCechOne P U) :
      toricCotangentEdgeCoordinates z i j x = (z i j).val i ⟨x,hD⟩ :=
    holomorphicCotangentCoordinates_apply C _ _ i x hD
  calc
    toricCotangentEdgeCoordinates (r • a) i j x = ((r • a) i j).val i ⟨x,hD⟩ := h _
    _ = r • (a i j).val i ⟨x,hD⟩ := rfl
    _ = (r • toricCotangentEdgeCoordinates a i j) x := (congrArg (r • ·) (h a)).symm

set_option maxRecDepth 4096 in
set_option maxHeartbeats 10000000 in
set_option backward.isDefEq.respectTransparency false in
private def cyclesToConstants : Cycles →ₗ[ℂ] toricConstantCovectorCycles where
  toFun b := ⟨fun i j => toricUntwistedCovectorConstant i (toricCotangentEdgeCoordinates b.val i j),
    toricUntwistedCovectorConstant_cycles (toricCotangentEdgeCoordinates b.val)
      (toricCotangentEdgeCoordinates_differentiableOn b.val) (toricCotangentEdgeCoordinates_closed b.val b.property)⟩
  map_add' a b := by
    apply Subtype.ext
    funext i j
    change toricUntwistedCovectorConstant i (toricCotangentEdgeCoordinates (a.val+b.val) i j) =
      toricUntwistedCovectorConstant i (toricCotangentEdgeCoordinates a.val i j) +
        toricUntwistedCovectorConstant i (toricCotangentEdgeCoordinates b.val i j)
    exact (toricUntwistedCovectorConstant_congr i {i,j} (edge_add a.val b.val i j)).trans
      (toricUntwistedCovectorConstant_add i {i,j} (toricCotangentEdgeCoordinates_differentiableOn a.val i j)
        (toricCotangentEdgeCoordinates_differentiableOn b.val i j))
  map_smul' r a := by
    apply Subtype.ext
    funext i j
    change toricUntwistedCovectorConstant i (toricCotangentEdgeCoordinates (r • a.val) i j) =
      r • toricUntwistedCovectorConstant i (toricCotangentEdgeCoordinates a.val i j)
    exact (toricUntwistedCovectorConstant_congr i {i,j} (edge_smul a.val r i j)).trans
      (toricUntwistedCovectorConstant_smul i {i,j} (toricCotangentEdgeCoordinates_differentiableOn a.val i j) r)

private def vertexCoordinates (a : ModulePresheafCechZero P U) (i : MaximalChart) : V → Ω :=
  toricCotangentCechCoordinates {i} (a i) i

private theorem vertexCoordinates_entire (a : ModulePresheafCechZero P U) (i : MaximalChart) :
    Differentiable ℂ (vertexCoordinates a i) := by
  apply differentiableOn_univ.mp
  have h := toricCotangentCechCoordinates_differentiableOn {i} (a i) i
  change DifferentiableOn ℂ (vertexCoordinates a i) (puncturedCoordinates (toricCechPuncturedCoordinates i {i})) at h
  rwa [toricCechPuncturedCoordinates_singleton,show puncturedCoordinates (∅ : Finset (Fin 3)) = univ by
    ext x; simp [puncturedCoordinates]] at h

set_option maxHeartbeats 8000000 in
set_option backward.isDefEq.respectTransparency false in
private theorem differentialZero_coordinates (a : ModulePresheafCechZero P U) (i j : MaximalChart) :
    EqOn (toricCotangentEdgeCoordinates (modulePresheafCechDifferentialZero P U a) i j)
      (toricAnalyticCovectorCechDZero d (vertexCoordinates a) i j) (overlap i {i,j}) := by
  intro x hx
  let J : Finset MaximalChart := {i,j}
  have hD : x ∈ cotangentChartDomain C (J.inf U) i :=
    (Set.ext_iff.mp (toricCotangentChartDomain_eq i J) x).mpr hx
  let r (k : MaximalChart) (hk : k ∈ J) := modulePresheafCechRes P U
    (show ({k} : Finset MaximalChart) ⊆ J by simpa using hk) (a k)
  have hR (k : MaximalChart) (hk : k ∈ J) :
      (r k hk).val i ⟨x,hD⟩ = toricCotangentCechCoordinates {k} (a k) i x := by
    have hK : ({k} : Finset MaximalChart) ⊆ J := by simpa using hk
    rw [← toricCotangentCechCoordinates_restrict hK (a k) i x hx]
    exact (holomorphicCotangentCoordinates_apply C _ _ i x hD).symm
  unfold toricCotangentEdgeCoordinates toricCotangentCechCoordinates
  rw [holomorphicCotangentCoordinates_apply C _ _ i x hD]
  change (r j (by simp [J])).val i ⟨x,hD⟩ - (r i (by simp [J])).val i ⟨x,hD⟩ = _
  rw [hR j (by simp [J]),hR i (by simp [J]),
    toricCotangentCechCoordinates_transport {j} (a j) i j (by simp) x (toricCechPuncturedCoordinates_mono i (by simp [J]) hx)]
  rfl

set_option maxHeartbeats 8000000 in
set_option backward.isDefEq.respectTransparency false in
private theorem cyclesToConstants_zero_boundary (a : ModulePresheafCechZero P U) :
    cyclesToConstants (Boundaries a) = 0 := by
  apply Subtype.ext
  funext i j
  change toricUntwistedCovectorConstant i (toricCotangentEdgeCoordinates (modulePresheafCechDifferentialZero P U a) i j) = 0
  exact (toricUntwistedCovectorConstant_congr i {i,j} (differentialZero_coordinates a i j)).trans
    (toricUntwistedCovectorConstant_boundary (vertexCoordinates a) (vertexCoordinates_entire a) i j)

set_option maxHeartbeats 8000000 in
set_option backward.isDefEq.respectTransparency false in
/-- The constant Laurent term descends to analytic cotangent
Čech cohomology. -/
def toricCotangentCechConstantMap :
    ModulePresheafCechHOne P U →ₗ[ℂ] toricConstantCovectorCycles :=
  Boundaries.range.liftQ cyclesToConstants (by
    rintro _ ⟨a,rfl⟩
    exact LinearMap.mem_ker.mpr (cyclesToConstants_zero_boundary a))

set_option maxRecDepth 4096 in
set_option maxHeartbeats 13000000 in
set_option backward.isDefEq.respectTransparency false in
theorem toricCotangentCechConstantMap_injective :
    Function.Injective toricCotangentCechConstantMap := by
  apply LinearMap.ker_eq_bot.mp
  apply le_antisymm _ bot_le
  intro q hq
  obtain ⟨b,rfl⟩ := Boundaries.range.mkQ_surjective q
  have hZero : cyclesToConstants b = 0 := LinearMap.mem_ker.mp hq
  have hConst (i j : MaximalChart) :
      toricUntwistedCovectorConstant i (toricCotangentEdgeCoordinates b.val i j) = 0 :=
    congrFun (congrFun (congrArg Subtype.val hZero) i) j
  obtain ⟨p,hp,hBd⟩ := toricUntwistedCovectorConstant_exists_boundary (toricCotangentEdgeCoordinates b.val)
    (toricCotangentEdgeCoordinates_differentiableOn b.val)
    (toricCotangentEdgeCoordinates_closed b.val b.property) hConst
  obtain ⟨a, ha⟩ := toricCotangentCech_exists_boundary_of_covectors b.val p hp hBd
  change (Submodule.Quotient.mk b : ModulePresheafCechHOne P U) = 0
  apply (Submodule.Quotient.mk_eq_zero Boundaries.range).mpr
  exact ⟨a,Subtype.ext ha⟩

/-- The three constant Laurent coordinates faithfully encode the
actual analytic cotangent Čech group of the toric seed. -/
def toricCotangentCechHOneCoordinates : ModulePresheafCechHOne P U →ₗ[ℂ] V :=
  toricConstantCovectorCoordinates.comp toricCotangentCechConstantMap

theorem toricCotangentCechHOneCoordinates_injective :
    Function.Injective toricCotangentCechHOneCoordinates :=
  toricConstantCovectorCoordinates_injective.comp toricCotangentCechConstantMap_injective

end
end Uniruledness.AbelianCover
