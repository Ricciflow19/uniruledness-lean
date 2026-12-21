import Uniruledness.AbelianCover.NormalizationBirationalFunctionField
import Uniruledness.AbelianCover.LocalOrderLengthComparison

/-!
# Orders of rational functions are invariant under a scheme isomorphism
-/

namespace Uniruledness.AbelianCover

open AlgebraicGeometry CategoryTheory Order

noncomputable section

universe u

variable {X Y : Scheme.{u}} [IsIntegral X] [IsIntegral Y]
variable (f : X ⟶ Y) [IsDominant f]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
set_option backward.isDefEq.respectTransparency false in
/-- A dominant pullback of rational functions commutes with the
local germ maps to the actual function fields. -/
theorem dominantFunctionFieldMap_stalk (x : X) (a : Y.presheaf.stalk (f x)) :
    dominantFunctionFieldMap f (algebraMap (Y.presheaf.stalk (f x)) Y.functionField a) =
      algebraMap (X.presheaf.stalk x) X.functionField (f.stalkMap x a) := by
  obtain ⟨_,⟨U,hU,rfl⟩,hy,_⟩ :=
    Y.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ (f x)) isOpen_univ
  letI : Nonempty U := ⟨⟨f x,hy⟩⟩
  letI : Nonempty (f ⁻¹ᵁ U) := dominant_preimage_nonempty f U
  let A := Γ(Y,U)
  let R := Y.presheaf.stalk (f x)
  let S := X.presheaf.stalk x
  letI : Algebra A R := (Y.presheaf.germ U (f x) hy).hom.toAlgebra
  have hPoint : f x ∈ Set.range hU.fromSpec := by rw [hU.range_fromSpec]; exact hy
  obtain ⟨p,hp⟩ := hPoint
  letI : IsLocalization.AtPrime R p.asIdeal := affineOpenStalk_isLocalization_of_point_eq hU p hy hp
  let φ := (dominantFunctionFieldMap f).hom.comp (algebraMap R Y.functionField)
  let ψ := (algebraMap S X.functionField).comp (f.stalkMap x).hom
  have hEq : φ = ψ := by
    apply IsLocalization.ringHom_ext p.asIdeal.primeCompl
    ext b
    have h := ConcreteCategory.congr_hom (f.germ_stalkMap U x hy) b
    change f.stalkMap x (Y.presheaf.germ U (f x) hy b) =
      X.presheaf.germ (f ⁻¹ᵁ U) x hy (f.app U b) at h
    change dominantFunctionFieldMap f
      (algebraMap R Y.functionField (Y.presheaf.germ U (f x) hy b)) =
      algebraMap S X.functionField (f.stalkMap x (Y.presheaf.germ U (f x) hy b))
    rw [h,Y.algebraMap_germ_eq_germToFunctionField hy,
      X.algebraMap_germ_eq_germToFunctionField hy]
    exact ConcreteCategory.congr_hom (dominantFunctionFieldMap_germ f U) b
  exact DFunLike.congr_fun hEq a

variable [IsLocallyNoetherian X] [IsLocallyNoetherian Y] [IsIso f]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
set_option backward.isDefEq.respectTransparency false in
/-- A rational function and its pullback by an isomorphism have the
same order of vanishing at corresponding scheme points. -/
theorem schemeOrder_iso_pullback (v : Y.functionField) (x : X) :
    Scheme.ord (dominantFunctionFieldMap f v) x = Scheme.ord v (f x) := by
  let y := f x
  by_cases hy : coheight y = 1
  · have hx : coheight x = 1 := (coheight_eq_of_isOpenImmersion f).symm.trans hy
    by_cases hv : v = 0
    · simp [hv]
    let R := Y.presheaf.stalk y
    let S := X.presheaf.stalk x
    obtain ⟨a,b,hb,hvab⟩ := IsFractionRing.div_surjective R v
    have hb' : b ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp hb
    have ha : a ≠ 0 := by
      intro h
      apply hv
      rw [← hvab,h,map_zero,zero_div]
    let r := RingEquiv.ofBijective (f.stalkMap x).hom (ConcreteCategory.bijective_of_isIso (f.stalkMap x))
    have hra : r a ≠ 0 := fun h => ha (r.injective (h.trans (map_zero _).symm))
    have hrb : r b ≠ 0 := fun h => hb' (r.injective (h.trans (map_zero _).symm))
    have va : algebraMap R Y.functionField a ≠ 0 := by
      simpa using (IsFractionRing.injective R Y.functionField).ne ha
    have vb : algebraMap R Y.functionField b ≠ 0 := by
      simpa using (IsFractionRing.injective R Y.functionField).ne hb'
    have wa : algebraMap S X.functionField (r a) ≠ 0 := by
      simpa using (IsFractionRing.injective S X.functionField).ne hra
    have wb : algebraMap S X.functionField (r b) ≠ 0 := by
      simpa using (IsFractionRing.injective S X.functionField).ne hrb
    have hFa : dominantFunctionFieldMap f (algebraMap R Y.functionField a) =
      algebraMap S X.functionField (r a) := dominantFunctionFieldMap_stalk f x a
    have hFb : dominantFunctionFieldMap f (algebraMap R Y.functionField b) =
      algebraMap S X.functionField (r b) := dominantFunctionFieldMap_stalk f x b
    change Scheme.ord (dominantFunctionFieldMap f v) x = Scheme.ord v y
    rw [← hvab,map_div₀,hFa,hFb,Scheme.ord_div x wa wb,Scheme.ord_div y va vb,
      schemeOrder_algebraMap_eq_localLength x hx (r a) hra,
      schemeOrder_algebraMap_eq_localLength x hx (r b) hrb,
      schemeOrder_algebraMap_eq_localLength y hy a ha,
      schemeOrder_algebraMap_eq_localLength y hy b hb',
      ringOrder_ringEquiv r a,ringOrder_ringEquiv r b]
  · have hx : coheight x ≠ 1 := fun h => hy ((coheight_eq_of_isOpenImmersion f).trans h)
    rw [Scheme.ord_eq_zero_of_coheight_neq_one hx,Scheme.ord_eq_zero_of_coheight_neq_one hy]

end

end Uniruledness.AbelianCover
