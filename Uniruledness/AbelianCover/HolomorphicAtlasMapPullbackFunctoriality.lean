import Uniruledness.AbelianCover.HolomorphicAtlasFormPullback

/-!
# Functoriality of degree-two de Rham pullback in holomorphic atlases
-/

namespace Uniruledness.AbelianCover

open Filter Set ContinuousAlternatingMap
open scoped Topology

noncomputable section

variable {M N P E F G I J K : Type*}
  [TopologicalSpace M] [TopologicalSpace N] [TopologicalSpace P]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace ℂ F] [IsScalarTower ℝ ℂ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedSpace ℂ G] [IsScalarTower ℝ ℂ G]

private abbrev transitionDerivative {X T L : Type*} [TopologicalSpace X]
    [NormedAddCommGroup T] [NormedSpace ℂ T] (c : L → OpenPartialHomeomorph X T) :=
  fun i j x => fderiv ℂ ((c i).symm.trans (c j)) x

variable {c : I → OpenPartialHomeomorph M E} {d : J → OpenPartialHomeomorph N F}
  {e : K → OpenPartialHomeomorph P G} {φ : M → N} {ψ : N → P}

private theorem HolomorphicAtlasMap.chartMap_comp_eventuallyEq
    (hφ : HolomorphicAtlasMap c d φ) (i : I) (j : J) (k : K) (x : E)
    (hx : x ∈ (c i).target) (hj : φ ((c i).symm x) ∈ (d j).source) :
    e k ∘ (ψ ∘ φ) ∘ (c i).symm =ᶠ[𝓝 x]
      (e k ∘ ψ ∘ (d j).symm) ∘ (d j ∘ φ ∘ (c i).symm) := by
  have hC := hφ.continuous.continuousAt.comp ((c i).symm.continuousAt hx)
  filter_upwards [hC.eventually ((d j).open_source.eventually_mem hj)] with y hy
  exact congrArg (e k ∘ ψ) ((d j).left_inv hy).symm

set_option maxHeartbeats 7000000 in
set_option backward.isDefEq.respectTransparency false in
/-- The composition of two holomorphic atlas maps is holomorphic. -/
theorem HolomorphicAtlasMap.comp
    (hψ : HolomorphicAtlasMap d e ψ) (hφ : HolomorphicAtlasMap c d φ)
    (s : N → J) (hs : ∀ p, p ∈ (d (s p)).source) :
    HolomorphicAtlasMap c e (ψ ∘ φ) := by
  refine ⟨hψ.continuous.comp hφ.continuous, fun i k x hx hk => ?_⟩
  let p := φ ((c i).symm x)
  let j := s p
  let T := d j ∘ φ ∘ (c i).symm
  have hj : p ∈ (d j).source := hs p
  have hy : T x ∈ (d j).target := (d j).map_source hj
  have hI : (d j).symm (T x) = p := (d j).left_inv hj
  have hk' : ψ ((d j).symm (T x)) ∈ (e k).source := by
    rw [hI]
    exact hk
  exact ((hψ.analyticAt j k (T x) hy hk').comp (hφ.analyticAt i j x hx hj)).congr
    (HolomorphicAtlasMap.chartMap_comp_eventuallyEq hφ i j k x hx hj).symm

set_option maxHeartbeats 13000000 in
set_option backward.isDefEq.respectTransparency false in
/-- In the source chart, successive pullbacks agree with the pullback
of the composite at all points of its target. -/
theorem HolomorphicAtlasMap.chartFormPullback_comp {n : ℕ}
    (hψ : HolomorphicAtlasMap d e ψ) (hφ : HolomorphicAtlasMap c d φ)
    {s : N → J} (hs : ∀ p, p ∈ (d (s p)).source)
    {t : P → K} (ht : ∀ p, p ∈ (e (t p)).source)
    (η : K → G → G [⋀^Fin n]→L[ℝ] ℝ)
    (i : I) (x : E) (hx : x ∈ (c i).target) :
    HolomorphicAtlasMap.chartFormPullback c d φ s (HolomorphicAtlasMap.chartFormPullback d e ψ t η) i x =
      HolomorphicAtlasMap.chartFormPullback c e (ψ ∘ φ) t η i x := by
  let p := φ ((c i).symm x)
  let j := s p
  let k := t (ψ p)
  let T := d j ∘ φ ∘ (c i).symm
  let S := e k ∘ ψ ∘ (d j).symm
  let A := e k ∘ (ψ ∘ φ) ∘ (c i).symm
  have hj : p ∈ (d j).source := hs p
  have hInv : (d j).symm (T x) = p := (d j).left_inv hj
  have hk : ψ ((d j).symm (T x)) ∈ (e k).source := by
    rw [hInv]
    exact ht _
  have hT := (hφ.analyticAt i j x hx hj).differentiableAt.restrictScalars ℝ
  have hS := (hψ.analyticAt j k (T x) ((d j).map_source hj) hk).differentiableAt.restrictScalars ℝ
  have hNear := HolomorphicAtlasMap.chartMap_comp_eventuallyEq (e := e) (ψ := ψ) hφ i j k x hx hj
  have hAt : A x = S (T x) := hNear.eq_of_nhds
  have hD : fderiv ℝ A x = (fderiv ℝ S (T x)).comp (fderiv ℝ T x) :=
    (hNear.fderiv_eq (𝕜 := ℝ)).trans (fderiv_comp x hS hT)
  have hK : t (ψ ((d j).symm (T x))) = k := congrArg (t ∘ ψ) hInv
  change (HolomorphicAtlasMap.chartFormPullback d e ψ t η j (T x)).compContinuousLinearMap
    (fderiv ℝ T x) = (η k (A x)).compContinuousLinearMap (fderiv ℝ A x)
  unfold HolomorphicAtlasMap.chartFormPullback
  rw [hK]
  change ((η k (S (T x))).compContinuousLinearMap (fderiv ℝ S (T x))).compContinuousLinearMap
    (fderiv ℝ T x) = (η k (A x)).compContinuousLinearMap (fderiv ℝ A x)
  rw [hAt, hD]
  rfl

variable [CompleteSpace E] [CompleteSpace F] [CompleteSpace G]
variable (hc : ∀ i j x, x ∈ ((c i).symm.trans (c j)).source →
  AnalyticAt ℂ ((c i).symm.trans (c j)) x)
  (hd : ∀ i j x, x ∈ ((d i).symm.trans (d j)).source →
  AnalyticAt ℂ ((d i).symm.trans (d j)) x)
  (he : ∀ i j x, x ∈ ((e i).symm.trans (e j)).source →
  AnalyticAt ℂ ((e i).symm.trans (e j)) x)

set_option maxHeartbeats 16000000 in
set_option backward.isDefEq.respectTransparency false in
/-- Degree-two de Rham pullback is contravariantly functorial. -/
theorem HolomorphicAtlasMap.deRhamTwoPullback_comp
    (hψ : HolomorphicAtlasMap d e ψ) (hφ : HolomorphicAtlasMap c d φ)
    {s : N → J} (hs : ∀ p, p ∈ (d (s p)).source)
    {t : P → K} (ht : ∀ p, p ∈ (e (t p)).source) :
    (hφ.deRhamTwoPullback hc hd hs).comp (hψ.deRhamTwoPullback hd he ht) =
      (hψ.comp hφ s hs).deRhamTwoPullback hc he ht := by
  apply LinearMap.ext
  intro x
  refine Quotient.inductionOn x fun η => ?_
  apply (atlasDeRhamTwo_classes_eq_iff c (transitionDerivative c) _ _).mpr
  refine ⟨0, fun i z hz => ?_⟩
  change HolomorphicAtlasMap.chartFormPullback c d φ s (HolomorphicAtlasMap.chartFormPullback d e ψ t η.val) i z -
    HolomorphicAtlasMap.chartFormPullback c e (ψ ∘ φ) t η.val i z = extDeriv (0 : E → E [⋀^Fin 1]→L[ℝ] ℝ) z
  rw [HolomorphicAtlasMap.chartFormPullback_comp hψ hφ hs ht η.val i z hz, sub_self, chartForm_extDeriv_zero]

set_option maxHeartbeats 11500000 in
set_option backward.isDefEq.respectTransparency false in
/-- The identity map acts trivially on degree-two de Rham classes. -/
theorem HolomorphicAtlasMap.deRhamTwoPullback_id
    (hId : HolomorphicAtlasMap c c id) {s : M → I}
    (hs : ∀ p, p ∈ (c (s p)).source) :
    hId.deRhamTwoPullback hc hc hs = LinearMap.id := by
  apply LinearMap.ext
  intro x
  refine Quotient.inductionOn x fun η => ?_
  apply (atlasDeRhamTwo_classes_eq_iff c (transitionDerivative c) _ _).mpr
  refine ⟨0, fun i z hz => ?_⟩
  let T := c i ∘ id ∘ (c i).symm
  have hT : T =ᶠ[𝓝 z] id :=
    ((c i).open_target.eventually_mem hz).mono (fun _ hy => (c i).right_inv hy)
  have h := hId.chartFormPullback_eventuallyEq hc hs η.property.1 i i z hz ((c i).map_target hz)
  have hVal : HolomorphicAtlasMap.chartFormPullback c c id s η.val i z = η.val i z := by
    calc
      _ = (η.val i (T z)).compContinuousLinearMap (fderiv ℝ T z) := h.eq_of_nhds
      _ = _ := by rw [hT.eq_of_nhds, hT.fderiv_eq, fderiv_id]; rfl
  change HolomorphicAtlasMap.chartFormPullback c c id s η.val i z - η.val i z =
    extDeriv (0 : E → E [⋀^Fin 1]→L[ℝ] ℝ) z
  rw [hVal, sub_self, chartForm_extDeriv_zero]

set_option maxHeartbeats 9300000 in
set_option backward.isDefEq.respectTransparency false in
/-- A constant map acts by zero in degree two. -/
theorem HolomorphicAtlasMap.deRhamTwoPullback_const
    (q : N) (hConst : HolomorphicAtlasMap c d (fun _ => q))
    {s : N → J} (hs : ∀ p, p ∈ (d (s p)).source) :
    hConst.deRhamTwoPullback hc hd hs = 0 := by
  apply LinearMap.ext
  intro x
  refine Quotient.inductionOn x fun η => ?_
  apply (atlasDeRhamTwo_classes_eq_iff c (transitionDerivative c) _ _).mpr
  refine ⟨0, fun i z hz => ?_⟩
  change HolomorphicAtlasMap.chartFormPullback c d (fun _ => q) s η.val i z - 0 =
    extDeriv (0 : E → E [⋀^Fin 1]→L[ℝ] ℝ) z
  rw [sub_zero, chartForm_extDeriv_zero]
  change (η.val (s q) ((d (s q)) q)).compContinuousLinearMap (fderiv ℝ (fun _ : E => (d (s q)) q) z) = 0
  have hD : fderiv ℝ (fun _ : E => (d (s q)) q) z = 0 := (hasFDerivAt_const _ _).fderiv
  rw [hD]
  ext v
  simp [compContinuousLinearMap_apply]

end

end Uniruledness.AbelianCover
