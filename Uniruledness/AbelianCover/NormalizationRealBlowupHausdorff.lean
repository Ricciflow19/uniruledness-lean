import Uniruledness.AbelianCover.NormalizationRealBlowupTopology

/-!
# Separating distinct points of the actual cylinder resolution
-/

namespace Uniruledness.AbelianCover

open Bundle Function Filter Set Topology Uniruledness.AppendixA
open scoped Topology LinearAlgebra.Projectivization

noncomputable section

private abbrev F := normalizationRealPoints
private abbrev U := Fin 3 → ℝ
private abbrev V := Fin 4 → ℝ
private abbrev B := ℝ × (U × U)
private abbrev H := RealNormalBlowupHalfSpace
private abbrev Y := NormalizationComplexCylinder
private abbrev O := ↥normalizationComplexCylinderFreeOrbit
private abbrev Q := NormalizationComplexCylinderOrbit
private abbrev X := NormalizationRealCylinderBlowup
private abbrev N := NormalizationRealNormalProjectiveBundle
private abbrev P := ↥(realProjectivePoints (Fin 4))
private abbrev Z := normalizationRealNormalProjectiveCore

local instance realBlowupHausdorffFiberNonempty : Nonempty P := ⟨realProjectiveCoordinateMap 0 0⟩
local instance realBlowupHausdorffComplexT2 : T2Space (ℙ ℂ (Fin 4 → ℂ)) :=
  complexProjectivization_t2Space (Fin 4)

private def representative (y : O) : Y :=
  (normalizationComplexCylinderOrbitProjection_surjective y.val).choose

private theorem representative_orbit (y : O) :
    normalizationComplexCylinderOrbitProjection (representative y) = y.val :=
  (normalizationComplexCylinderOrbitProjection_surjective y.val).choose_spec

/-- The projective normal direction in one fixed base chart.
Outside that chart's actual patch its value is immaterial. -/
def normalizationRealBlowupDirection (p : F) : X → P := by
  classical
  exact Sum.elim (fun y =>
    let v := (normalizationComplexCylinderReflectionChart p (representative y)).2
    if h : v ≠ 0 then realProjectivePoint v h else realProjectiveCoordinateMap 0 0)
    (fun z => ((Z.localTriv p) z).2)

theorem normalizationRealBlowupDirection_inr (p : F) (z : N) :
    normalizationRealBlowupDirection p (Sum.inr z) = ((Z.localTriv p) z).2 := rfl

/-- Projective direction does not depend on the choice of representative
of a free orbit contained in the original reflection chart. -/
theorem normalizationRealBlowupDirection_inl (p : F) (y : O) (x : Y)
    (hy : y.val = normalizationComplexCylinderOrbitProjection x)
    (hx : x ∈ (normalizationComplexCylinderReflectionChart p).source)
    (hn : (normalizationComplexCylinderReflectionChart p x).2 ≠ 0) :
    normalizationRealBlowupDirection p (Sum.inl y) =
      realProjectivePoint (normalizationComplexCylinderReflectionChart p x).2 hn := by
  classical
  let e := normalizationComplexCylinderReflectionChart p
  have hEq : normalizationComplexCylinderOrbitProjection x =
      normalizationComplexCylinderOrbitProjection (representative y) :=
    hy.symm.trans (representative_orbit y).symm
  have hRep := (involutionOrbitMap_eq_iff normalizationComplexCylinderReflection
    normalizationComplexCylinderReflection_involutive x (representative y)).mp hEq
  unfold normalizationRealBlowupDirection
  change (if h : (e (representative y)).2 ≠ 0 then realProjectivePoint (e (representative y)).2 h
    else realProjectiveCoordinateMap 0 0) = _
  rcases hRep with hRep | hRep
  · rw [hRep]
    have hn' : (e x).2 ≠ 0 := hn
    rw [dite_eq_left hn']
  · have hNormal := congrArg Prod.snd (normalizationComplexCylinderReflectionChart_reflection p x hx).2
    have hNZ : (e (representative y)).2 ≠ 0 := by
      rw [hRep, hNormal]
      exact neg_ne_zero.mpr hn
    rw [dite_eq_left hNZ]
    apply (realProjectivePoint_eq_iff _ _ _ _).mpr
    refine ⟨-1, ?_⟩
    rw [neg_one_smul, hRep, hNormal]

/-- On every pivot chart belonging to the fixed base chart, the direction
map is the ordinary continuous inverse affine projective chart. -/
theorem normalizationRealBlowupDirection_param (p : F) (i : Fin 4)
    (w : normalizationRealBlowupParamDomain p i) :
    normalizationRealBlowupDirection p (normalizationRealBlowupParam p i w) =
      (realProjectiveThreeChart i).symm w.val.2.2 := by
  by_cases hr : w.val.1 = 0
  · rw [normalizationRealBlowupParam_zero p i w hr, normalizationRealBlowupDirection_inr,
      normalizationRealBlowupExceptional_trivialization p i w.val w.property hr]
  · obtain ⟨y, hy, hY⟩ := normalizationRealBlowupParam_nonzero p i w hr
    let x := normalizationRealBlowupRepresentative p i w.val
    have hC := normalizationRealBlowupRepresentative_chart p i w.val w.property
    have hSrc := normalizationRealBlowupRepresentative_mem_source p i w.val w.property
    have hN : (normalizationComplexCylinderReflectionChart p x).2 ≠ 0 := by
      change (normalizationComplexCylinderReflectionChart p (normalizationRealBlowupRepresentative p i w.val)).2 ≠ 0
      rw [hC]
      exact smul_ne_zero hr (realProjectiveThreeLift_ne_zero i w.val.2.2)
    rw [hy, normalizationRealBlowupDirection_inl p y x hY hSrc hN, realProjectiveThreeChart_symm]
    apply (realProjectivePoint_eq_iff _ _ _ _).mpr
    refine ⟨w.val.1, ?_⟩
    change _ = (normalizationComplexCylinderReflectionChart p (normalizationRealBlowupRepresentative p i w.val)).2
    rw [hC]
    rfl

theorem normalizationRealBlowupDirection_continuousOn_chart (p : F) (i : Fin 4) :
    ContinuousOn (normalizationRealBlowupDirection p) (normalizationRealBlowupChart p i).source := by
  let c := normalizationRealBlowupChart p i
  let a (x : X) := (c x).val.2.2
  have hA : ContinuousOn a c.source :=
    (continuous_snd.comp (continuous_snd.comp continuous_subtype_val)).comp_continuousOn c.continuousOn
  have hF : ContinuousOn (fun x : X => (realProjectiveThreeChart i).symm (a x)) c.source :=
    (realProjectiveThreeChart i).symm.continuousOn.comp hA (fun x _ => by simp)
  apply hF.congr
  intro x hx
  let w := c x
  have hw : w ∈ c.target := c.map_source hx
  have hParam := (normalizationRealBlowupPartialChart_symm p i w hw).symm.trans (c.left_inv hx)
  rw [← hParam, normalizationRealBlowupDirection_param]
  change _ = (realProjectiveThreeChart i).symm
    (normalizationRealBlowupPartialChart p i (normalizationRealBlowupParam p i ⟨w.val, hw⟩)).val.2.2
  rw [normalizationRealBlowupPartialChart_apply_param]

/-- An open direction neighborhood over the chosen base chart. -/
def normalizationRealBlowupDirectionOpen (p : F) (S : Set P) : Set X :=
  ⋃ i : Fin 4, (normalizationRealBlowupChart p i).source ∩ normalizationRealBlowupDirection p ⁻¹' S

theorem normalizationRealBlowupDirectionOpen_isOpen (p : F) (S : Set P) (hS : IsOpen S) :
    IsOpen (normalizationRealBlowupDirectionOpen p S) :=
  isOpen_iUnion (fun i => (normalizationRealBlowupDirection_continuousOn_chart p i).isOpen_inter_preimage
    (normalizationRealBlowupChart p i).open_source hS)

theorem normalizationRealBlowupDirectionOpen_mem_exceptional (p : F) (z : N) (S : Set P)
    (hp : z.proj ∈ (normalizationRealReflectionChart p).fixedChart.source)
    (hz : ((Z.localTriv p) z).2 ∈ S) :
    (Sum.inr z : X) ∈ normalizationRealBlowupDirectionOpen p S := by
  obtain ⟨i, hi⟩ := realProjectiveThreeChart_cover ((Z.localTriv p) z).2
  exact mem_iUnion.mpr ⟨i, (normalizationRealBlowupExceptional_mem_chart_iff p i z).mpr ⟨hp, hi⟩, hz⟩

/-- The blow-up is Hausdorff. Blow-down separates points with different
base orbits. Distinct points of the same exceptional fiber are
separated by their honest projective directions. -/
theorem normalizationRealBlowup_t2Space : T2Space X := by
  letI := normalizationComplexCylinderOrbit_compactHausdorff.2
  constructor
  intro x y hxy
  by_cases h : normalizationRealBlowupDown x = normalizationRealBlowupDown y
  · cases x with
    | inl a =>
      cases y with
      | inl b => exact (hxy (congrArg Sum.inl (Subtype.ext h))).elim
      | inr b =>
        have he : a.val = normalizationRealCylinderFixedOrbit b.proj := h
        exact (a.property ⟨b.proj, he.symm⟩).elim
    | inr a =>
      cases y with
      | inl b =>
        have he : normalizationRealCylinderFixedOrbit a.proj = b.val := h
        exact (b.property ⟨a.proj, he⟩).elim
      | inr b =>
        have hProj : a.proj = b.proj := normalizationRealCylinderFixedOrbit_injective h
        let p := a.proj
        have ha : a.proj ∈ (normalizationRealReflectionChart p).fixedChart.source :=
          (normalizationRealReflectionChart p).fixedChart_center_mem
        have hb : b.proj ∈ (normalizationRealReflectionChart p).fixedChart.source := hProj ▸ ha
        have hDist : ((Z.localTriv p) a).2 ≠ ((Z.localTriv p) b).2 := by
          intro hFiber
          have hPair : Z.localTriv p a = Z.localTriv p b :=
            Prod.ext (((Z.localTriv p).proj_toFun a ha).trans
              (hProj.trans ((Z.localTriv p).proj_toFun b hb).symm)) hFiber
          exact hxy (congrArg Sum.inr ((Z.localTriv p).toOpenPartialHomeomorph.injOn ha hb hPair))
        obtain ⟨S, T, hS, hT, hA, hB, hD⟩ := t2_separation hDist
        refine ⟨normalizationRealBlowupDirectionOpen p S, normalizationRealBlowupDirectionOpen p T,
          normalizationRealBlowupDirectionOpen_isOpen p S hS, normalizationRealBlowupDirectionOpen_isOpen p T hT,
          normalizationRealBlowupDirectionOpen_mem_exceptional p a S ha hA,
          normalizationRealBlowupDirectionOpen_mem_exceptional p b T hb hB, ?_⟩
        apply Set.disjoint_left.mpr
        intro z hz hz'
        obtain ⟨i, hi⟩ := mem_iUnion.mp hz
        obtain ⟨j, hj⟩ := mem_iUnion.mp hz'
        exact Set.disjoint_left.mp hD hi.2 hj.2
  · obtain ⟨S, T, hS, hT, hX, hY, hD⟩ := t2_separation h
    refine ⟨normalizationRealBlowupDown ⁻¹' S, normalizationRealBlowupDown ⁻¹' T,
      hS.preimage normalizationRealBlowupDown_continuous, hT.preimage normalizationRealBlowupDown_continuous,
      hX, hY, ?_⟩
    exact Set.disjoint_left.mpr (fun _ hz hz' => Set.disjoint_left.mp hD hz hz')

end

end Uniruledness.AbelianCover
