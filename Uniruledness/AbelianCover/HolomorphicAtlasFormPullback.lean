import Uniruledness.AbelianCover.HolomorphicAtlasChartMap
import Uniruledness.AbelianCover.RealOneOneChartClasses
import Mathlib.Analysis.Analytic.CPolynomial

/-!
# Pullback of compatible real forms by holomorphic maps
-/

namespace Uniruledness.AbelianCover

open Filter Set ContinuousAlternatingMap
open scoped ContDiff Topology

noncomputable section

private abbrev Form (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] (n : ℕ) :=
  E [⋀^Fin n]→L[ℝ] ℝ

private abbrev transitionDerivative {M E I : Type*} [TopologicalSpace M]
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    (c : I → OpenPartialHomeomorph M E) (i j : I) (x : E) :=
  fderiv ℂ ((c i).symm.trans (c j)) x

section Pullback

variable {M N E F I J : Type*} [TopologicalSpace M] [TopologicalSpace N]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace ℂ F] [IsScalarTower ℝ ℂ F] [CompleteSpace F]

variable {c : I → OpenPartialHomeomorph M E} {d : J → OpenPartialHomeomorph N F}
  {φ : M → N} {s : N → J} (hφ : HolomorphicAtlasMap c d φ)
  (hC : ∀ i j, ∀ x ∈ ((c i).symm.trans (c j)).source, AnalyticAt ℂ ((c i).symm.trans (c j)) x)
  (hT : ∀ i j, ∀ x ∈ ((d i).symm.trans (d j)).source, AnalyticAt ℂ ((d i).symm.trans (d j)) x)
  (hs : ∀ p, p ∈ (d (s p)).source)

/-- Compute a pullback in the target chart chosen at the image
point of the given source chart coordinate. -/
def HolomorphicAtlasMap.chartFormPullback {n : ℕ}
    (c : I → OpenPartialHomeomorph M E) (d : J → OpenPartialHomeomorph N F) (φ : M → N) (s : N → J)
    (η : J → F → Form F n) (i : I) (x : E) : Form E n :=
  let j := s (φ ((c i).symm x))
  let P := d j ∘ φ ∘ (c i).symm
  (η j (P x)).compContinuousLinearMap (fderiv ℝ P x)

include hφ hT hs

omit [CompleteSpace F] in
set_option maxHeartbeats 8000000 in
set_option backward.isDefEq.respectTransparency false in
/-- Near any point in a source chart the pullback can be expressed
using one fixed target chart throughout the neighborhood. -/
theorem HolomorphicAtlasMap.chartFormPullback_eventuallyEq {n : ℕ}
    {η : J → F → Form F n} (hη : η ∈ smoothCompatibleChartForms d (transitionDerivative d) n)
    (i : I) (j : J) (x : E) (hx : x ∈ (c i).target) (hj : φ ((c i).symm x) ∈ (d j).source) :
    let P := d j ∘ φ ∘ (c i).symm
    HolomorphicAtlasMap.chartFormPullback c d φ s η i =ᶠ[𝓝 x]
      fun y => (η j (P y)).compContinuousLinearMap (fderiv ℝ P y) := by
  have hp : ContinuousAt (φ ∘ (c i).symm) x :=
    hφ.continuous.continuousAt.comp ((c i).symm.continuousAt hx)
  filter_upwards [(c i).open_target.eventually_mem hx, hp.eventually ((d j).open_source.eventually_mem hj)] with y hy hJ
  exact hφ.pullback_eq_of_target hT hη i (s (φ ((c i).symm y))) j y hy (hs _) hJ

set_option maxHeartbeats 11000000 in
set_option backward.isDefEq.respectTransparency false in
/-- Pullback by a holomorphic map is linear on smooth compatible
chart forms of each degree. -/
def HolomorphicAtlasMap.chartFormPullbackLinear (n : ℕ) :
    smoothCompatibleChartForms d (transitionDerivative d) n →ₗ[ℝ]
      smoothCompatibleChartForms c (transitionDerivative c) n where
  toFun η := ⟨HolomorphicAtlasMap.chartFormPullback c d φ s η.val, by
    refine ⟨?_, ?_⟩
    · intro i x hx
      let j := s (φ ((c i).symm x))
      let P := d j ∘ φ ∘ (c i).symm
      have hj : φ ((c i).symm x) ∈ (d j).source := hs _
      have hPR : ContDiffAt ℝ ∞ P x :=
        ((hφ.analyticAt i j x hx hj).contDiffAt : ContDiffAt ℂ ∞ P x).restrict_scalars ℝ
      have hDP : ContDiffAt ℝ ∞ (fderiv ℝ P) x := hPR.fderiv_right (by simp)
      have hO : ContDiffAt ℝ ∞ (η.val j ∘ P) x :=
        ((smoothCompatibleChartForms_smooth η.property j).contDiffAt
          ((d j).open_target.mem_nhds ((d j).map_source hj))).comp x hPR
      have hC : ContDiff ℝ ∞ (compContinuousLinearMapCLM :
          (E →L[ℝ] F) → (Form F n →L[ℝ] Form E n)) := by
        rw [← contDiffOn_univ]
        exact (cpolynomialOn_compContinuousLinearMapCLM _).contDiffOn
      have hF : ContDiffAt ℝ ∞
          (fun y => (η.val j (P y)).compContinuousLinearMap (fderiv ℝ P y)) x :=
        (hC.contDiffAt.comp x hDP).clm_apply hO
      exact (hF.congr_of_eventuallyEq
        (HolomorphicAtlasMap.chartFormPullback_eventuallyEq hφ hT hs η.property i j x hx hj)).contDiffWithinAt
    · intro i j x hx
      let T := (c i).symm.trans (c j)
      let p := φ ((c i).symm x)
      let k := s p
      have hSource : x ∈ (c i).target ∧ (c i).symm x ∈ (c j).source := hx
      have hInv : (c j).symm (T x) = (c i).symm x := (c j).left_inv hSource.2
      have hK : s (φ ((c j).symm (T x))) = k := congrArg (s ∘ φ) hInv
      change (η.val k ((d k ∘ φ ∘ (c i).symm) x)).compContinuousLinearMap
          (fderiv ℝ (d k ∘ φ ∘ (c i).symm) x) =
        (HolomorphicAtlasMap.chartFormPullback c d φ s η.val j (T x)).compContinuousLinearMap
          ((fderiv ℂ T x).restrictScalars ℝ)
      unfold HolomorphicAtlasMap.chartFormPullback
      rw [hK]
      exact hφ.pullback_eq_of_source hC (η.val k) i j k x hx (hs p)⟩
  map_add' α β := by
    apply Subtype.ext
    funext i x
    exact map_add (compContinuousLinearMapₗ _) _ _
  map_smul' r α := by
    apply Subtype.ext
    funext i x
    exact map_smul (compContinuousLinearMapₗ _) r _

set_option maxHeartbeats 9000000 in
set_option backward.isDefEq.respectTransparency false in
/-- Taking the exterior derivative of a holomorphic pullback agrees
locally with taking the pullback of the exterior derivative. -/
theorem HolomorphicAtlasMap.chartFormPullback_extDeriv {n : ℕ}
    {η : J → F → Form F n} (hη : η ∈ smoothCompatibleChartForms d (transitionDerivative d) n)
    (i : I) (j : J) (x : E) (hx : x ∈ (c i).target) (hj : φ ((c i).symm x) ∈ (d j).source) :
    let P := d j ∘ φ ∘ (c i).symm
    extDeriv (HolomorphicAtlasMap.chartFormPullback c d φ s η i) x =
      (extDeriv (η j) (P x)).compContinuousLinearMap (fderiv ℝ P x) := by
  let P := d j ∘ φ ∘ (c i).symm
  have hNear := HolomorphicAtlasMap.chartFormPullback_eventuallyEq hφ hT hs hη i j x hx hj
  have hPR : ContDiffAt ℝ 2 P x :=
    ((hφ.analyticAt i j x hx hj).contDiffAt : ContDiffAt ℂ 2 P x).restrict_scalars ℝ
  have hO := ((smoothCompatibleChartForms_smooth hη j).contDiffAt
    ((d j).open_target.mem_nhds ((d j).map_source hj))).differentiableAt (by simp)
  rw [hNear.extDeriv_eq]
  exact extDeriv_pullback hO hPR (by simp)

set_option maxHeartbeats 10000000 in
set_option backward.isDefEq.respectTransparency false in
/-- Pullback sends compatible closed two-forms to compatible closed two-forms. -/
def HolomorphicAtlasMap.closedChartTwoFormsPullback :
    closedChartTwoForms d (transitionDerivative d) →ₗ[ℝ] closedChartTwoForms c (transitionDerivative c) where
  toFun η := ⟨HolomorphicAtlasMap.chartFormPullback c d φ s η.val, by
    refine ⟨(HolomorphicAtlasMap.chartFormPullbackLinear hφ hC hT hs 2 ⟨η.val, η.property.1⟩).property, ?_⟩
    intro i x hx
    let j := s (φ ((c i).symm x))
    let P := d j ∘ φ ∘ (c i).symm
    have hj : φ ((c i).symm x) ∈ (d j).source := hs _
    rw [HolomorphicAtlasMap.chartFormPullback_extDeriv hφ hT hs η.property.1 i j x hx hj]
    change (extDeriv (η.val j) (P x)).compContinuousLinearMap (fderiv ℝ P x) = 0
    rw [closedChartTwoForms_closed η j (P x) ((d j).map_source hj)]
    exact map_zero (compContinuousLinearMapₗ _)⟩
  map_add' α β := by
    apply Subtype.ext
    funext i x
    exact map_add (compContinuousLinearMapₗ _) _ _
  map_smul' r α := by
    apply Subtype.ext
    funext i x
    exact map_smul (compContinuousLinearMapₗ _) r _

set_option maxHeartbeats 10000000 in
set_option backward.isDefEq.respectTransparency false in
private theorem HolomorphicAtlasMap.closedChartTwoFormsPullback_mem_exact
    {η : closedChartTwoForms d (transitionDerivative d)} (hη : η ∈ exactChartTwoForms d (transitionDerivative d)) :
    HolomorphicAtlasMap.closedChartTwoFormsPullback hφ hC hT hs η ∈ exactChartTwoForms c (transitionDerivative c) := by
  obtain ⟨θ, hθ⟩ := hη
  refine ⟨HolomorphicAtlasMap.chartFormPullbackLinear hφ hC hT hs 1 θ, ?_⟩
  intro i x hx
  let j := s (φ ((c i).symm x))
  let P := d j ∘ φ ∘ (c i).symm
  have hj : φ ((c i).symm x) ∈ (d j).source := hs _
  change (η.val j (P x)).compContinuousLinearMap (fderiv ℝ P x) =
    extDeriv (HolomorphicAtlasMap.chartFormPullback c d φ s θ.val i) x
  rw [HolomorphicAtlasMap.chartFormPullback_extDeriv hφ hT hs θ.property i j x hx hj,
    hθ j (P x) ((d j).map_source hj)]

set_option maxHeartbeats 10000000 in
set_option backward.isDefEq.respectTransparency false in
/-- Pullback of a holomorphic map on real atlas de Rham classes of degree two. -/
def HolomorphicAtlasMap.deRhamTwoPullback :
    AtlasDeRhamTwo d (transitionDerivative d) →ₗ[ℝ] AtlasDeRhamTwo c (transitionDerivative c) := by
  let D := exactChartTwoForms d (transitionDerivative d)
  let P := HolomorphicAtlasMap.closedChartTwoFormsPullback hφ hC hT hs
  let Pq (a : AtlasDeRhamTwo d (transitionDerivative d)) : AtlasDeRhamTwo c (transitionDerivative c) :=
    Quotient.liftOn a (fun η => Submodule.Quotient.mk (P η)) fun η ξ h => by
      have hD : η - ξ ∈ D := (Submodule.quotientRel_def (R := ℝ) D (x := η) (y := ξ)).mp h
      have hSub : P (η - ξ) = P η - P ξ := by
        apply Subtype.ext
        funext i x
        rfl
      rw [Submodule.Quotient.eq, ← hSub]
      exact HolomorphicAtlasMap.closedChartTwoFormsPullback_mem_exact hφ hC hT hs hD
  refine ⟨⟨Pq, ?_⟩, ?_⟩
  · intro a b
    refine Quotient.inductionOn a fun η => Quotient.inductionOn b fun ξ => ?_
    change (Submodule.Quotient.mk (P (η + ξ)) : AtlasDeRhamTwo c (transitionDerivative c)) =
      Submodule.Quotient.mk (P η) + Submodule.Quotient.mk (P ξ)
    rw [P.map_add]
    rfl
  · intro r a
    refine Quotient.inductionOn a fun η => ?_
    change (Submodule.Quotient.mk (P (r • η)) : AtlasDeRhamTwo c (transitionDerivative c)) =
      r • Submodule.Quotient.mk (P η)
    rw [P.map_smul]
    rfl

set_option maxHeartbeats 10000000 in
set_option backward.isDefEq.respectTransparency false in
/-- A holomorphic immersion pulls back Kähler classes to Kähler classes. -/
theorem HolomorphicAtlasMap.deRhamTwoPullback_mem_kahler
    (hImm : ∀ i j x, x ∈ (c i).target → φ ((c i).symm x) ∈ (d j).source →
      Function.Injective (fderiv ℂ (d j ∘ φ ∘ (c i).symm) x))
    {a : AtlasDeRhamTwo d (transitionDerivative d)} (ha : a ∈ kahlerChartClasses d (transitionDerivative d)) :
    HolomorphicAtlasMap.deRhamTwoPullback hφ hC hT hs a ∈ kahlerChartClasses c (transitionDerivative c) := by
  obtain ⟨η, hη, hPos, rfl⟩ := ha
  refine ⟨HolomorphicAtlasMap.closedChartTwoFormsPullback hφ hC hT hs η, ?_, ?_, rfl⟩
  · intro i x hx v w
    let j := s (φ ((c i).symm x))
    let P := d j ∘ φ ∘ (c i).symm
    let L := fderiv ℂ P x
    have hj : φ ((c i).symm x) ∈ (d j).source := hs _
    have hp : P x ∈ (d j).target := (d j).map_source hj
    have hD : fderiv ℝ P x = L.restrictScalars ℝ :=
      (hφ.analyticAt i j x hx hj).differentiableAt.fderiv_restrictScalars ℝ
    change (η.val j (P x)).compContinuousLinearMap (fderiv ℝ P x) ![Complex.I • v, Complex.I • w] =
      (η.val j (P x)).compContinuousLinearMap (fderiv ℝ P x) ![v, w]
    rw [hD]
    have hL (v w : E) : (fun k : Fin 2 => L (![v, w] k)) = ![L v, L w] := by
      funext k
      fin_cases k <;> rfl
    change η.val j (P x) (fun k => L (![Complex.I • v, Complex.I • w] k)) =
      η.val j (P x) (fun k => L (![v, w] k))
    rw [hL, hL, L.map_smul, L.map_smul]
    exact hη j (P x) hp (L v) (L w)
  · intro i x hx
    let j := s (φ ((c i).symm x))
    let P := d j ∘ φ ∘ (c i).symm
    have hj : φ ((c i).symm x) ∈ (d j).source := hs _
    change PositiveOnComplexLines ((η.val j (P x)).compContinuousLinearMap (fderiv ℝ P x))
    rw [(hφ.analyticAt i j x hx hj).differentiableAt.fderiv_restrictScalars ℝ]
    exact positiveOnComplexLines_pullback (hPos j _ ((d j).map_source hj)) _ (hImm i j x hx hj)


end Pullback

section Endomorphism

variable {M E I : Type*} [TopologicalSpace M] [NormedAddCommGroup E]
  [NormedSpace ℝ E] [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E] [CompleteSpace E]
  {c : I → OpenPartialHomeomorph M E} {φ : M → M} {s : M → I}
  (hφ : HolomorphicAtlasChartMap c φ)
  (hT : ∀ i j, ∀ x ∈ ((c i).symm.trans (c j)).source, AnalyticAt ℂ ((c i).symm.trans (c j)) x)
  (hs : ∀ p, p ∈ (c (s p)).source)

/-- Pullback in a single atlas is the endomorphism case of the general construction. -/
def atlasChartFormPullback {n : ℕ} (c : I → OpenPartialHomeomorph M E) (φ : M → M) (s : M → I)
    (η : I → E → Form E n) (i : I) (x : E) : Form E n :=
  HolomorphicAtlasMap.chartFormPullback c c φ s η i x

include hφ hT hs in
omit [CompleteSpace E] in
theorem atlasChartFormPullback_eventuallyEq {n : ℕ}
    {η : I → E → Form E n} (hη : η ∈ smoothCompatibleChartForms c (transitionDerivative c) n)
    (i j : I) (x : E) (hx : x ∈ (c i).target) (hj : φ ((c i).symm x) ∈ (c j).source) :
    let P := c j ∘ φ ∘ (c i).symm
    atlasChartFormPullback c φ s η i =ᶠ[𝓝 x]
      fun y => (η j (P y)).compContinuousLinearMap (fderiv ℝ P y) :=
  HolomorphicAtlasMap.chartFormPullback_eventuallyEq hφ hT hs hη i j x hx hj

abbrev atlasChartFormPullbackLinear (n : ℕ) :=
  HolomorphicAtlasMap.chartFormPullbackLinear hφ hT hT hs n

include hφ hT hs in
theorem atlasChartFormPullback_extDeriv {n : ℕ}
    {η : I → E → Form E n} (hη : η ∈ smoothCompatibleChartForms c (transitionDerivative c) n)
    (i j : I) (x : E) (hx : x ∈ (c i).target) (hj : φ ((c i).symm x) ∈ (c j).source) :
    let P := c j ∘ φ ∘ (c i).symm
    extDeriv (atlasChartFormPullback c φ s η i) x =
      (extDeriv (η j) (P x)).compContinuousLinearMap (fderiv ℝ P x) :=
  HolomorphicAtlasMap.chartFormPullback_extDeriv hφ hT hs hη i j x hx hj

/-- Pullback of closed two-forms by a holomorphic self-map. -/
def atlasClosedChartTwoFormsPullback :=
  HolomorphicAtlasMap.closedChartTwoFormsPullback hφ hT hT hs

/-- Pullback on real de Rham classes by a holomorphic self-map. -/
def atlasDeRhamTwoPullback := HolomorphicAtlasMap.deRhamTwoPullback hφ hT hT hs

/-- A holomorphic self-immersion pulls back Kähler classes to Kähler classes. -/
theorem atlasDeRhamTwoPullback_mem_kahler
    (hImm : ∀ i j x, x ∈ (c i).target → φ ((c i).symm x) ∈ (c j).source →
      Function.Injective (fderiv ℂ (c j ∘ φ ∘ (c i).symm) x))
    {a : AtlasDeRhamTwo c (transitionDerivative c)} (ha : a ∈ kahlerChartClasses c (transitionDerivative c)) :
    atlasDeRhamTwoPullback hφ hT hs a ∈ kahlerChartClasses c (transitionDerivative c) :=
  HolomorphicAtlasMap.deRhamTwoPullback_mem_kahler hφ hT hT hs hImm ha

end Endomorphism

end

end Uniruledness.AbelianCover
