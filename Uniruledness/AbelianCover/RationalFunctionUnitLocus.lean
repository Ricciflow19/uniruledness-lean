import Uniruledness.AbelianCover.SchemeLocalSpectrumOrders
import Uniruledness.AppendixA.AffineChartRegularFunctions

/-!
# Rational-function units at codimension-one points
-/

namespace Uniruledness.AbelianCover

open AlgebraicGeometry CategoryTheory Order TopologicalSpace Uniruledness.AppendixA

noncomputable section

universe u

variable {X : Scheme.{u}} [IsIntegral X]

/-- A rational function is a unit at a point when it is represented by
an invertible element of the actual local ring at that point. -/
def rationalFunctionUnitAt (v : X.functionField) (x : X) : Prop :=
  ∃ u : (X.presheaf.stalk x)ˣ, algebraMap (X.presheaf.stalk x) X.functionField u = v

set_option maxHeartbeats 10000000 in
set_option backward.isDefEq.respectTransparency false in
/-- On an affine chart, a regular numerator and denominator avoiding
the point's prime represent a rational function which is a local unit. -/
theorem affineChart_fraction_unitAt {A : CommRingCat.{u}}
    (f : Spec A ⟶ X) [IsOpenImmersion f] [Nonempty (Spec A)]
    (p : Spec A) (a b : A) (ha : a ∉ p.asIdeal) (hb : b ∉ p.asIdeal) :
    rationalFunctionUnitAt (affineChartFunctionFieldMap f a / affineChartFunctionFieldMap f b) (f p) := by
  have hx : f p ∈ f ''ᵁ ⊤ := ⟨p,trivial,rfl⟩
  let g := affineChartStalkMap f hx
  have hUnit (z : A) (hz : z ∉ p.asIdeal) : IsUnit (g z) := by
    have hg : f.stalkMap p (g z) = StructureSheaf.toStalk A p z :=
      congrArg (fun k : A ⟶ (Spec A).presheaf.stalk p => k z)
        (affineChartStalkMap_comp_stalkMap f p hx)
    have hLoc : IsUnit (StructureSheaf.toStalk A p z) := by
      letI : Algebra A ((Spec A).presheaf.stalk p) := StructureSheaf.stalkAlgebra A p
      letI : IsLocalization.AtPrime ((Spec A).presheaf.stalk p) p.asIdeal :=
        StructureSheaf.IsLocalization.to_stalk A p
      exact IsLocalization.map_units ((Spec A).presheaf.stalk p) (⟨z,hz⟩ : p.asIdeal.primeCompl)
    exact (isUnit_map_iff (f.stalkMap p).hom _).mp (hg.symm ▸ hLoc)
  let u := (hUnit a ha).unit
  let v := (hUnit b hb).unit
  let R := X.presheaf.stalk (f p)
  refine ⟨u / v,?_⟩
  change algebraMap R X.functionField ((u/v : Rˣ) : R) = _
  have hu : algebraMap R X.functionField (u : R) = affineChartFunctionFieldMap f a := by
    rw [(hUnit a ha).unit_spec]
    exact affineChartStalkMap_functionField f hx a
  have hv : algebraMap R X.functionField (v : R) = affineChartFunctionFieldMap f b := by
    rw [(hUnit b hb).unit_spec]
    exact affineChartStalkMap_functionField f hx b
  have hMap : Units.map (algebraMap R X.functionField).toMonoidHom (u/v) =
      Units.map (algebraMap R X.functionField).toMonoidHom u /
        Units.map (algebraMap R X.functionField).toMonoidHom v := map_div _ _ _
  have h := congrArg (fun w : X.functionFieldˣ => (w : X.functionField)) hMap
  simp only [Units.val_div_eq_div_val] at h
  change algebraMap R X.functionField ((u/v : Rˣ) : R) =
      algebraMap R X.functionField (u : R) / algebraMap R X.functionField (v : R) at h
  rw [hu,hv] at h
  exact h

variable [IsNoetherian X]

set_option maxHeartbeats 10000000 in
set_option backward.isDefEq.respectTransparency false in
/-- In any affine open of a noetherian integral scheme, the
codimension-one points at which a nonzero rational function fails to
be a unit form a finite set. -/
theorem affineOpen_rationalFunction_nonunit_finite
    (U : X.Opens) (hU : IsAffineOpen U) (v : X.functionField) (hv : v ≠ 0) :
    {x : X | x ∈ U ∧ coheight x = 1 ∧ ¬rationalFunctionUnitAt v x}.Finite := by
  classical
  by_cases hNonempty : Nonempty U
  · letI : Nonempty U := hNonempty
    let A := Γ(X,U)
    let f := hU.fromSpec
    letI : IsNoetherianRing A := IsLocallyNoetherian.component_noetherian ⟨U,hU⟩
    letI : IsDomain A := inferInstance
    letI : Nonempty (Spec A) := by
      obtain ⟨x,hx⟩ := hNonempty
      change x ∈ (U : Set X) at hx
      rw [← hU.range_fromSpec] at hx
      obtain ⟨p,hp⟩ := hx
      exact ⟨p⟩
    letI : Algebra A X.functionField := (affineChartFunctionFieldMap f).hom.toAlgebra
    letI : IsFractionRing A X.functionField := affineChartFunctionFieldMap_isFractionRing f
    obtain ⟨a,b,hb,hv'⟩ := IsFractionRing.div_surjective A v
    have hb0 : b ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp hb
    have ha0 : a ≠ 0 := by
      intro ha
      rw [ha,map_zero,zero_div] at hv'
      exact hv hv'.symm
    let T := heightOnePrimesContaining a ha0 ∪ heightOnePrimesContaining b hb0
    apply ((T.finite_toSet).image f).subset
    intro x hx
    obtain ⟨hxU,hx1,hxBad⟩ := hx
    change x ∈ (U : Set X) at hxU
    rw [← hU.range_fromSpec] at hxU
    obtain ⟨p,rfl⟩ := hxU
    have hp1 : p.asIdeal.height = 1 :=
      (idealHeight_eq_coheight A p).trans ((coheight_eq_of_isOpenImmersion f).symm.trans hx1)
    refine ⟨p,?_ ,rfl⟩
    change p ∈ T
    by_contra hp
    have hpA : a ∉ p.asIdeal := fun h => hp (Finset.mem_union_left _ ((mem_heightOnePrimesContaining a ha0 p).mpr ⟨hp1,h⟩))
    have hpB : b ∉ p.asIdeal := fun h => hp (Finset.mem_union_right _ ((mem_heightOnePrimesContaining b hb0 p).mpr ⟨hp1,h⟩))
    exact hxBad (hv' ▸ affineChart_fraction_unitAt f p a b hpA hpB)
  · apply Set.finite_empty.subset
    intro x hx
    exact (hNonempty ⟨⟨x,hx.1⟩⟩).elim

set_option maxHeartbeats 12000000 in
set_option backward.isDefEq.respectTransparency false in
/-- The exceptional codimension-one locus of a nonzero rational
function is finite on a noetherian integral scheme. -/
theorem rationalFunction_nonunit_codimOne_finite (v : X.functionField) (hv : v ≠ 0) :
    {x : X | coheight x = 1 ∧ ¬rationalFunctionUnitAt v x}.Finite := by
  classical
  have hOpen (x : X) : ∃ U : X.Opens, IsAffineOpen U ∧ x ∈ U := by
    obtain ⟨_,⟨U,hU,rfl⟩,hx,_⟩ :=
      X.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ x) isOpen_univ
    exact ⟨U,hU,hx⟩
  let U (x : X) := (hOpen x).choose
  have hU (x : X) : IsAffineOpen (U x) := (hOpen x).choose_spec.1
  have hxU (x : X) : x ∈ U x := (hOpen x).choose_spec.2
  obtain ⟨T,hT⟩ := isCompact_univ.elim_finite_subcover
    (fun x : X => (U x : Set X)) (fun x => (U x).isOpen)
    (fun x _ => Set.mem_iUnion.mpr ⟨x,hxU x⟩)
  let B (i : X) : Set X := {x | x ∈ U i ∧ coheight x = 1 ∧ ¬rationalFunctionUnitAt v x}
  have hFinite : (⋃ i ∈ (T : Set X), B i).Finite :=
    T.finite_toSet.biUnion (fun i _ => affineOpen_rationalFunction_nonunit_finite (U i) (hU i) v hv)
  apply hFinite.subset
  intro x hx
  obtain ⟨i,hi⟩ := Set.mem_iUnion.mp (hT (Set.mem_univ x))
  obtain ⟨hiT,hiU⟩ := Set.mem_iUnion.mp hi
  exact Set.mem_iUnion.mpr ⟨i,Set.mem_iUnion.mpr ⟨hiT,hiU,hx.1,hx.2⟩⟩

end

end Uniruledness.AbelianCover
