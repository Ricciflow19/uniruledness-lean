import Uniruledness.AbelianCover.ModuleEpimorphismStalkLifts
import Uniruledness.AppendixA.ModulePullbackUnit

/-!
# An epimorphism onto the structure module splits near each point
-/

namespace Uniruledness.AbelianCover

open AlgebraicGeometry CategoryTheory Opposite Uniruledness.AppendixA

universe u

variable {X : Scheme.{u}}

set_option maxHeartbeats 4200000 in
set_option backward.isDefEq.respectTransparency false in
/-- A local lift of the unit section gives a local section of an
epimorphism onto the structure module. -/
theorem structureModule_epi_locally_splits {N : X.Modules} (g : N ⟶ structureModule X) [Epi g]
    (x : X) : ∃ (U : X.Opens), x ∈ U ∧
      ∃ s : structureModule U.toScheme ⟶ N.restrict U.ι,
        s ≫ ((Scheme.Modules.restrictFunctor U.ι).map g ≫
          (Scheme.Modules.restrictUnitIso U.ι).hom) = 𝟙 (structureModule U.toScheme) := by
  obtain ⟨U, hx, hU, w, hw⟩ := schemeModule_epi_locally_lifts X g ⊤ (1 : Γ(X, ⊤)) x (by trivial)
  let j := U.ι
  let W := j ''ᵁ (⊤ : U.toScheme.Opens)
  have hW : W = U := by rw [show W = j.opensRange from j.image_top_eq_opensRange, U.opensRange_ι]
  let p := (eqToHom hW).op
  let y : Γ(N.restrict j, ⊤) := N.presheaf.map p w
  let g' := (Scheme.Modules.restrictFunctor j).map g
  let e := Scheme.Modules.restrictUnitIso j
  have hy : g'.app ⊤ y = (structureModule X).presheaf.map p (g.app U w) := by
    exact ConcreteCategory.congr_hom (g.mapPresheaf.naturality p) w
  have hg : (g' ≫ e.hom).app ⊤ y = (1 : Γ(U.toScheme, ⊤)) := by
    change e.hom.app ⊤ (g'.app ⊤ y) = _
    rw [hy, hw]
    change (j.appIso ⊤).hom (X.presheaf.map p
      (X.presheaf.map (homOfLE hU).op (1 : Γ(X, ⊤)))) = _
    simp only [map_one]
  let s := globalSectionHomEquiv (N.restrict j) y
  refine ⟨U, hx, s, ?_⟩
  apply (globalSectionHomEquiv (structureModule U.toScheme)).symm.injective
  change (g' ≫ e.hom).app ⊤ (s.app ⊤ (1 : Γ(U.toScheme, ⊤))) = (1 : Γ(U.toScheme, ⊤))
  have hs : s.app ⊤ (1 : Γ(U.toScheme, ⊤)) = y := (globalSectionHomEquiv (N.restrict j)).left_inv y
  rw [hs]
  exact hg

end Uniruledness.AbelianCover
