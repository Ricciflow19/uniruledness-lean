import Uniruledness.AbelianCover.SchemeLocalSpectrumStalks
import Uniruledness.AbelianCover.LocalOrderLengthComparison

/-!
# Orders of regular germs and rational functions on local spectra
-/

namespace Uniruledness.AbelianCover

open AlgebraicGeometry CategoryTheory Order

noncomputable section

universe u

variable {X : Scheme.{u}} [IsIntegral X] [IsLocallyNoetherian X]

set_option maxHeartbeats 10000000 in
set_option backward.isDefEq.respectTransparency false in
/-- Taking a germ at a generalization does not change its value in
the function field of an integral scheme. -/
theorem schemeStalkSpecializes_functionField {x y : X} (h : y ⤳ x)
    (a : X.presheaf.stalk x) :
    algebraMap (X.presheaf.stalk y) X.functionField (X.presheaf.stalkSpecializes h a) =
      algebraMap (X.presheaf.stalk x) X.functionField a := by
  obtain ⟨_,⟨U,hU,rfl⟩,hx,_⟩ :=
    X.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ x) isOpen_univ
  have hy : y ∈ U := h.mem_open U.isOpen hx
  letI : Nonempty U := ⟨⟨x,hx⟩⟩
  let R := X.presheaf.stalk x
  let A := Γ(X,U)
  letI : Algebra A R := (X.presheaf.germ U x hx).hom.toAlgebra
  obtain ⟨q,hq⟩ : x ∈ Set.range hU.fromSpec := by rw [hU.range_fromSpec]; exact hx
  letI : IsLocalization.AtPrime R q.asIdeal := affineOpenStalk_isLocalization_of_point_eq hU q hx hq
  let φ := (algebraMap (X.presheaf.stalk y) X.functionField).comp (X.presheaf.stalkSpecializes h).hom
  have he : φ = algebraMap R X.functionField := by
    apply IsLocalization.ringHom_ext q.asIdeal.primeCompl
    ext b
    change algebraMap (X.presheaf.stalk y) X.functionField
      (X.presheaf.stalkSpecializes h (X.presheaf.germ U x hx b)) =
        algebraMap R X.functionField (X.presheaf.germ U x hx b)
    rw [TopCat.Presheaf.germ_stalkSpecializes_apply,
      X.algebraMap_germ_eq_germToFunctionField hy,X.algebraMap_germ_eq_germToFunctionField hx]
  exact DFunLike.congr_fun he a

variable (x : X) (p : Spec (X.presheaf.stalk x))

local instance orderSpectrumPrime : p.asIdeal.IsPrime := p.isPrime

set_option maxHeartbeats 10000000 in
set_option backward.isDefEq.respectTransparency false in
/-- The stalk equivalence on the local spectrum respects its natural
embeddings into the function field of the ambient integral scheme. -/
theorem schemeLocalSpectrum_stalkEquiv_functionField
    (a : X.presheaf.stalk (X.fromSpecStalk x p)) :
    primeLocalizationToFractionField X.functionField p (schemeLocalSpectrum_stalkEquiv x p a) =
      algebraMap (X.presheaf.stalk (X.fromSpecStalk x p)) X.functionField a := by
  let R := X.presheaf.stalk x
  let L := Localization.AtPrime p.asIdeal
  let y := X.fromSpecStalk x p
  let e := schemeLocalSpectrum_stalkEquiv x p
  let h := schemeLocalSpectrum_specializes x p
  let φ := (algebraMap (X.presheaf.stalk y) X.functionField).comp e.symm.toRingHom
  have he : primeLocalizationToFractionField X.functionField p = φ := by
    apply IsLocalization.ringHom_ext p.asIdeal.primeCompl
    ext b
    change primeLocalizationToFractionField X.functionField p (algebraMap R L b) =
      algebraMap (X.presheaf.stalk y) X.functionField (e.symm (algebraMap R L b))
    rw [primeLocalizationToFractionField_algebraMap,
      ← schemeLocalSpectrum_stalkEquiv_specializes x p b]
    change algebraMap R X.functionField b =
      algebraMap (X.presheaf.stalk y) X.functionField (e.symm (e (X.presheaf.stalkSpecializes h b)))
    rw [e.symm_apply_apply,schemeStalkSpecializes_functionField h b]
  have hc := DFunLike.congr_fun he (e a)
  change primeLocalizationToFractionField X.functionField p (e a) =
    algebraMap (X.presheaf.stalk y) X.functionField (e.symm (e a)) at hc
  rwa [e.symm_apply_apply] at hc

set_option maxHeartbeats 10000000 in
set_option backward.isDefEq.respectTransparency false in
/-- The local multiplicity of a regular germ at a height-one prime
equals the actual scheme order at the corresponding generalization. -/
theorem schemeLocalSpectrum_element_order
    (hp : p.asIdeal.height = 1) (a : X.presheaf.stalk x) (ha : a ≠ 0) :
    Scheme.ord (algebraMap (X.presheaf.stalk x) X.functionField a) (X.fromSpecStalk x p) =
      heightOneLocalElementOrder p a := by
  let y := X.fromSpecStalk x p
  let h := schemeLocalSpectrum_specializes x p
  let e := schemeLocalSpectrum_stalkEquiv x p
  let b := X.presheaf.stalkSpecializes h a
  have hb : b ≠ 0 := by
    intro he
    have hMap := schemeStalkSpecializes_functionField h a
    change algebraMap (X.presheaf.stalk y) X.functionField b = _ at hMap
    rw [he,map_zero] at hMap
    exact ha ((IsFractionRing.injective _ X.functionField) (hMap.symm.trans (map_zero _).symm))
  have hY : coheight y = 1 := (schemeLocalSpectrum_height x p).symm.trans hp
  rw [← schemeStalkSpecializes_functionField h a,
    schemeOrder_algebraMap_eq_localLength y hY b hb, heightOneLocalElementOrder,
    ringOrder_ringEquiv e b]
  change ((Ring.ord _ (e (X.presheaf.stalkSpecializes h a))).toNat : ℤ) = _
  rw [schemeLocalSpectrum_stalkEquiv_specializes]

/-- A quotient of two regular germs has the corresponding difference
of their actual local multiplicities at a height-one point. -/
theorem schemeLocalSpectrum_fraction_order
    (hp : p.asIdeal.height = 1) (a b : X.presheaf.stalk x) (ha : a ≠ 0) (hb : b ≠ 0) :
    Scheme.ord (algebraMap (X.presheaf.stalk x) X.functionField a /
      algebraMap (X.presheaf.stalk x) X.functionField b) (X.fromSpecStalk x p) =
      heightOneLocalElementOrder p a - heightOneLocalElementOrder p b := by
  have hNonzero (c : X.presheaf.stalk x) (hc : c ≠ 0) :
      algebraMap (X.presheaf.stalk x) X.functionField c ≠ 0 :=
    fun h => hc (IsFractionRing.injective _ X.functionField (h.trans (map_zero _).symm))
  rw [Scheme.ord_div _ (hNonzero a ha) (hNonzero b hb),
    schemeLocalSpectrum_element_order x p hp a ha,schemeLocalSpectrum_element_order x p hp b hb]

end

end Uniruledness.AbelianCover
