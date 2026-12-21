import Uniruledness.AbelianCover.ToricAnalyticCotangentCechCoordinates

/-!
# Holomorphic vertex covectors and actual cotangent Čech boundaries
-/

namespace Uniruledness.AbelianCover

open CategoryTheory Opposite Set TopologicalSpace Uniruledness.AppendixA

noncomputable section

private abbrev V := Fin 3 → ℂ
private abbrev Ω := V →L[ℂ] ℂ
private abbrev C := toricComplexVertexChart
private abbrev U := toricAnalyticVertexOpen
private abbrev P := holomorphicCotangentPresheaf C
private abbrev overlap (i : MaximalChart) (J : Finset MaximalChart) :=
  puncturedCoordinates (toricCechPuncturedCoordinates i J)
private abbrev d := toricTrivialCotangentDivisor
private abbrev T (i j : MaximalChart) (p : V → Ω) := toricAnalyticTransportCovector d i j p

set_option maxHeartbeats 6500000 in
set_option backward.isDefEq.respectTransparency false in
/-- A section on an intersection is determined by its covector
coefficients in any one of its containing vertex charts. -/
theorem toricCotangentCechCoordinates_injective_on (J : Finset MaximalChart) (i : MaximalChart)
    (hi : i ∈ J) (a b : ModulePresheafCechSection P U J)
    (h : EqOn (toricCotangentCechCoordinates J a i) (toricCotangentCechCoordinates J b i) (overlap i J)) :
    a = b := by
  apply Subtype.ext
  funext k x
  have hx : x.val ∈ overlap k J :=
    (Set.ext_iff.mp (toricCotangentChartDomain_eq k J) x.val).mp x.property
  have hK := (toricAnalyticVertexCoordinates_spec k i J hi hx).2.2
  have hEq : toricCotangentCechCoordinates J a k x.val = toricCotangentCechCoordinates J b k x.val := by
    rw [toricCotangentCechCoordinates_transport J a k i hi _ hx,
      toricCotangentCechCoordinates_transport J b k i hi _ hx]
    unfold toricAnalyticTransportCovector
    rw [h hK]
  simpa only [toricCotangentCechCoordinates,holomorphicCotangentCoordinates_apply C _ _ k x.val x.property] using hEq

set_option maxRecDepth 4096 in
set_option maxHeartbeats 10000000 in
set_option backward.isDefEq.respectTransparency false in
/-- An arbitrary entire holomorphic covector of a vertex chart
is a genuine cotangent section on its analytic vertex open. -/
def toricCotangentVertexSection (j : MaximalChart) (p : V → Ω) (hp : Differentiable ℂ p) :
    ModulePresheafCechSection P U {j} := by
  apply holomorphicCotangentSectionOfCoefficients C (({j} : Finset MaximalChart).inf U) (fun i => T i j p)
  · intro i
    rw [toricCotangentChartDomain_eq]
    exact toricAnalyticTransportCovector_differentiableOn d i j {j} (by simp) hp.differentiableOn
  · intro i k x hx hk
    let J : Finset MaximalChart := {i,k,j}
    have hxJ : x ∈ overlap i J := by
      apply (toricComplexVertexMap_mem_analyticCech_intersection i J x).mp
      have hJ : toricComplexVertexMap i x ∈ U j := by
        have h := hx.2
        change toricComplexVertexMap i x ∈ (({j} : Finset MaximalChart).inf U) at h
        rwa [Finset.inf_singleton] at h
      have hI : toricComplexVertexMap i x ∈ U i := by
        change toricComplexVertexMap i x ∈ (C i).source
        rw [toricComplexVertexChart_source]
        exact mem_range_self _
      have hK : toricComplexVertexMap i x ∈ U k := hk
      simpa only [J,Finset.inf_insert,Finset.inf_singleton,Opens.mem_inf] using And.intro hI (And.intro hK hJ)
    have h := toricAnalyticTransportCovector_cocycle d i k j J (by simp [J]) (by simp [J]) p hxJ
    rw [toricTrivialCotangent_transport_eq i k J (by simp [J]) _ x hxJ] at h
    exact h.symm

set_option maxHeartbeats 6000000 in
set_option backward.isDefEq.respectTransparency false in
theorem toricCotangentVertexSection_coordinates (j : MaximalChart) (p : V → Ω)
    (hp : Differentiable ℂ p) (i : MaximalChart) (x : V) (hx : x ∈ overlap i {j}) :
    toricCotangentCechCoordinates {j} (toricCotangentVertexSection j p hp) i x = T i j p x := by
  have hD : x ∈ cotangentChartDomain C (({j} : Finset MaximalChart).inf U) i :=
    (toricCotangentChartDomain_eq i {j}).symm ▸ hx
  rw [toricCotangentCechCoordinates,holomorphicCotangentCoordinates_apply C _ _ i x hD]
  rfl

set_option maxHeartbeats 4500000 in
set_option backward.isDefEq.respectTransparency false in
private theorem transport_self (i : MaximalChart) (p : V → Ω) (x : V) :
    T i i p x = p x := by
  have hx : x ∈ overlap i {i} := by simp [toricCechPuncturedCoordinates_singleton,puncturedCoordinates]
  change toricAnalyticTransportCovector toricTrivialCotangentDivisor i i p x = p x
  rw [toricTrivialCotangent_transport_eq i i {i} (by simp) p x hx]
  have hF : (((C i).symm.trans (C i)) : V → V) = id := by
    funext z
    exact (C i).right_inv (by rw [toricComplexVertexChart_target_univ]; trivial)
  rw [hF,fderiv_id,ContinuousLinearMap.comp_id]
  rfl

set_option maxHeartbeats 8500000 in
set_option backward.isDefEq.respectTransparency false in
/-- A family of holomorphic vertex covectors whose ordinary analytic
coboundary is the given edge cocycle produces an actual Čech boundary. -/
theorem toricCotangentCech_exists_boundary_of_covectors (b : ModulePresheafCechOne P U)
    (p : MaximalChart → V → Ω) (hp : ∀ i, Differentiable ℂ (p i))
    (h : ∀ i j, EqOn (toricCotangentEdgeCoordinates b i j)
      (toricAnalyticCovectorCechDZero d p i j) (overlap i {i,j})) :
    ∃ a : ModulePresheafCechZero P U, modulePresheafCechDifferentialZero P U a = b := by
  let a : ModulePresheafCechZero P U := fun i => toricCotangentVertexSection i (p i) (hp i)
  refine ⟨a,?_⟩
  funext i j
  apply toricCotangentCechCoordinates_injective_on {i,j} i (by simp)
  intro x hx
  let J : Finset MaximalChart := {i,j}
  have hxD : x ∈ cotangentChartDomain C (J.inf U) i := (toricCotangentChartDomain_eq i J).symm ▸ hx
  have hρ (k : MaximalChart) (hk : k ∈ J) :
      toricCotangentCechCoordinates J
        (modulePresheafCechRes P U (show ({k} : Finset MaximalChart) ⊆ J by simpa using hk) (a k)) i x =
        T i k (p k) x := by
    have hK : ({k} : Finset MaximalChart) ⊆ J := by simpa using hk
    rw [toricCotangentCechCoordinates_restrict hK (a k) i x hx]
    exact toricCotangentVertexSection_coordinates k (p k) (hp k) i x (toricCechPuncturedCoordinates_mono i hK hx)
  rw [toricCotangentCechCoordinates,holomorphicCotangentCoordinates_apply C _ _ i x hxD]
  change (modulePresheafCechRes P U (show ({j} : Finset MaximalChart) ⊆ J by simp [J]) (a j)).val i ⟨x,hxD⟩ -
    (modulePresheafCechRes P U (show ({i} : Finset MaximalChart) ⊆ J by simp [J]) (a i)).val i ⟨x,hxD⟩ = _
  rw [← holomorphicCotangentCoordinates_apply C _ _ i x hxD,← holomorphicCotangentCoordinates_apply C _ _ i x hxD]
  change toricCotangentCechCoordinates J _ i x - toricCotangentCechCoordinates J _ i x = _
  rw [hρ j (by simp [J]),hρ i (by simp [J]),transport_self]
  exact (h i j hx).symm

end
end Uniruledness.AbelianCover
