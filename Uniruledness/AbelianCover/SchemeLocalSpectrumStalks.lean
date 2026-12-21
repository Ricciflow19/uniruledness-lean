import Uniruledness.AbelianCover.AffineOpenStalkLocalization
import Uniruledness.AbelianCover.LocalRationalIntersection
import Mathlib.AlgebraicGeometry.Morphisms.Preimmersion
import Mathlib.AlgebraicGeometry.Stalk
import Mathlib.AlgebraicGeometry.OrderOfVanishing.Basic

/-!
# Stalks of the spectrum of a scheme's local ring
-/

namespace Uniruledness.AbelianCover

open AlgebraicGeometry CategoryTheory Order

noncomputable section

universe u

variable {X : Scheme.{u}} (x : X)

/-- The canonical map from the local spectrum is an embedding. -/
theorem schemeLocalSpectrum_isPreimmersion : IsPreimmersion (X.fromSpecStalk x) := by
  obtain ⟨_,⟨U,hU,rfl⟩,hx,_⟩ :=
    X.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ x) isOpen_univ
  rw [← hU.fromSpecStalk_eq_fromSpecStalk hx]
  exact hU.fromSpecStalk_isPreimmersion x hx

set_option maxHeartbeats 10000000 in
set_option backward.isDefEq.respectTransparency false in
/-- A local spectrum has the same local rings as the original scheme
at the points which it represents. -/
theorem schemeLocalSpectrum_stalkMap_isIso (p : Spec (X.presheaf.stalk x)) :
    IsIso ((X.fromSpecStalk x).stalkMap p) := by
  obtain ⟨_,⟨U,hU,rfl⟩,hx,_⟩ :=
    X.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ x) isOpen_univ
  rw [← hU.range_fromSpec] at hx
  obtain ⟨q,rfl⟩ := hx
  let x := hU.fromSpec q
  let A := Γ(X,U)
  let R := X.presheaf.stalk x
  let L := Localization.AtPrime q.asIdeal
  letI : Algebra A R := (X.presheaf.germ U x (affineOpen_fromSpec_mem hU q)).hom.toAlgebra
  let e := affineOpenStalkAlgEquivLocalization hU q
  let k : CommRingCat.of L ⟶ R := e.symm.toRingEquiv.toCommRingCatIso.hom
  letI : IsIso k := inferInstanceAs (IsIso e.symm.toRingEquiv.toCommRingCatIso.hom)
  let a : A ⟶ CommRingCat.of L := CommRingCat.ofHom (algebraMap A L)
  have hG : X.presheaf.germ U x (affineOpen_fromSpec_mem hU q) = a ≫ k := by
    ext b
    change (algebraMap A R) b = e.symm (algebraMap A L b)
    exact (e.symm.commutes b).symm
  have hFact : X.fromSpecStalk x = Spec.map k ≫ Spec.map a ≫ hU.fromSpec := by
    rw [← hU.fromSpecStalk_eq_fromSpecStalk (affineOpen_fromSpec_mem hU q)]
    change Spec.map (X.presheaf.germ U x (affineOpen_fromSpec_mem hU q)) ≫ hU.fromSpec = _
    rw [hG,Spec.map_comp,Category.assoc]
  change IsIso ((X.fromSpecStalk x).stalkMap p)
  rw [hFact,Scheme.Hom.stalkMap_comp,Scheme.Hom.stalkMap_comp]
  letI : IsIso ((Spec.map a).stalkMap (Spec.map k p)) := by
    exact isIso_specMap_stalkMap_localization A q.asIdeal.primeCompl (Spec.map k p)
  infer_instance

variable (p : Spec (X.presheaf.stalk x))

local instance localSpectrumPrime : p.asIdeal.IsPrime := p.isPrime

/-- Every point of the local spectrum generalizes its centre. -/
theorem schemeLocalSpectrum_specializes : X.fromSpecStalk x p ⤳ x := by
  have h := (IsLocalRing.specializes_closedPoint p).map (X.fromSpecStalk x).continuous
  rw [Scheme.fromSpecStalk_closedPoint] at h
  exact h

/-- The canonical map preserves the codimension of a local prime. -/
theorem schemeLocalSpectrum_height :
    p.asIdeal.height = coheight (X.fromSpecStalk x p) := by
  letI := schemeLocalSpectrum_isPreimmersion x
  let j := X.fromSpecStalk x
  have hLe (a b : Spec (X.presheaf.stalk x)) : j a ≤ j b ↔ a ≤ b := by
    rw [Scheme.le_iff_specializes,Scheme.le_iff_specializes]
    exact (IsPreimmersion.isEmbedding j).isInducing.specializes_iff
  have hStrict : StrictMono j := by
    intro a b hab
    exact lt_iff_le_not_ge.mpr ⟨(hLe a b).mpr hab.le,
      fun h => hab.not_ge ((hLe b a).mp h)⟩
  have hLift (a : Spec (X.presheaf.stalk x)) (b : X) (hab : j a < b) :
      ∃ a', a < a' ∧ j a' = b := by
    have hb : b ⤳ x := (Scheme.le_iff_specializes.mp hab.le).trans
      (schemeLocalSpectrum_specializes x a)
    have hRange : b ∈ Set.range j := by
      rw [Scheme.range_fromSpecStalk]
      exact hb
    obtain ⟨a',rfl⟩ := hRange
    exact ⟨a',lt_iff_le_not_ge.mpr ⟨(hLe a a').mp hab.le,
      fun h => hab.not_ge ((hLe a' a).mpr h)⟩,rfl⟩
  exact (idealHeight_eq_coheight _ p).trans (coheight_eq_of_strictMono j hStrict hLift p)

/-- The ring equivalence between a stalk in the original scheme and
the corresponding prime localization of the local ring. -/
def schemeLocalSpectrum_stalkEquiv :
    X.presheaf.stalk (X.fromSpecStalk x p) ≃+* Localization.AtPrime p.asIdeal :=
  letI := schemeLocalSpectrum_stalkMap_isIso x p
  ((asIso ((X.fromSpecStalk x).stalkMap p)) ≪≫ Spec.stalkIso _ p).commRingCatIsoToRingEquiv

set_option maxHeartbeats 10000000 in
set_option backward.isDefEq.respectTransparency false in
/-- The stalk equivalence identifies specialization of germs with the
canonical localization homomorphism from the local ring. -/
theorem schemeLocalSpectrum_stalkEquiv_specializes (a : X.presheaf.stalk x) :
    schemeLocalSpectrum_stalkEquiv x p
      (X.presheaf.stalkSpecializes (schemeLocalSpectrum_specializes x p) a) =
      algebraMap (X.presheaf.stalk x) (Localization.AtPrime p.asIdeal) a := by
  obtain ⟨_,⟨U,hU,rfl⟩,hx,_⟩ :=
    X.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ x) isOpen_univ
  let R := X.presheaf.stalk x
  let A := Γ(X,U)
  let L := Localization.AtPrime p.asIdeal
  let j := X.fromSpecStalk x
  let y := j p
  let h := schemeLocalSpectrum_specializes x p
  have hy : y ∈ U := h.mem_open U.isOpen hx
  letI : Algebra A R := (X.presheaf.germ U x hx).hom.toAlgebra
  obtain ⟨q,hq⟩ : x ∈ Set.range hU.fromSpec := by rw [hU.range_fromSpec]; exact hx
  letI : IsLocalization.AtPrime R q.asIdeal := affineOpenStalk_isLocalization_of_point_eq hU q hx hq
  let e := schemeLocalSpectrum_stalkEquiv x p
  let φ := e.toRingHom.comp (X.presheaf.stalkSpecializes h).hom
  have he : φ = algebraMap R L := by
    apply IsLocalization.ringHom_ext q.asIdeal.primeCompl
    ext b
    change e (X.presheaf.stalkSpecializes h (X.presheaf.germ U x hx b)) =
      algebraMap R L (X.presheaf.germ U x hx b)
    rw [TopCat.Presheaf.germ_stalkSpecializes_apply]
    have hc : X.presheaf.germ U y hy ≫ j.stalkMap p ≫ (Spec.stalkIso R p).hom =
        X.presheaf.germ U x hx ≫ CommRingCat.ofHom (algebraMap R L) := by
      rw [← Category.assoc,j.germ_stalkMap U p hy,Category.assoc,
        Scheme.fromSpecStalk_app hx,Category.assoc,Category.assoc,
        (Spec (X.presheaf.stalk x)).presheaf.germ_res_assoc,
        Spec.germ_stalkMapIso_hom,Iso.inv_hom_id_assoc]
    exact ConcreteCategory.congr_hom hc b
  exact DFunLike.congr_fun he a

end

end Uniruledness.AbelianCover
