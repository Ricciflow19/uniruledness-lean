import Uniruledness.AbelianCover.SchemeCotangentPresheafPullback
import Uniruledness.AbelianCover.SchemeCotangentSheafPullback
import Uniruledness.AbelianCover.SchemeCotangentSheafSectionMap

/-!
# Compatibility of cotangent pullback with the affine section comparison
-/

namespace Uniruledness.AbelianCover

open AlgebraicGeometry CategoryTheory KaehlerDifferential Opposite

universe u

noncomputable section

variable (K : Type u) [CommRing K] {X Y : Scheme.{u}}
variable (f : X ⟶ Spec (CommRingCat.of K)) (j : Y ⟶ X)

set_option maxHeartbeats 8500000 in
set_option backward.isDefEq.respectTransparency false in
/-- The map of actual cotangent sheaves agrees, on sections, with
the presheaf pullback of relative Kähler differentials. -/
theorem schemeCotangentSheafPullback_sectionComparison (U : X.Opens)
    (x : (schemeCotangentPresheaf K f).obj (op U)) :
    (schemeCotangentSheafPushforwardMap K f j).app U
        ((schemeRelativeCotangentToSheafSections K f).app (op U) x) =
      (schemeRelativeCotangentToSheafSections K (j ≫ f)).app (op (j ⁻¹ᵁ U))
        ((schemeCotangentPresheafPullback K f j).app (op U) x) := by
  let V := j ⁻¹ᵁ U
  let A := Γ(X, U)
  let B := Γ(Y, V)
  letI : Algebra K A := (schemeSectionsGroundHom K f U).hom.toAlgebra
  letI : Algebra K B := (schemeSectionsGroundHom K (j ≫ f) V).hom.toAlgebra
  let M := schemeRelativeCotangentSheaf K f
  let N := schemeRelativeCotangentSheaf K (j ≫ f)
  let d := schemeCotangentSheafUniversalDerivation K f
  let e := schemeCotangentSheafUniversalDerivation K (j ≫ f)
  let g := schemeCotangentSheafPushforwardMap K f j
  let u := schemeCotangentDerivationSectionMap K f M d (op U)
  let v := schemeCotangentDerivationSectionMap K (j ≫ f) N e (op V)
  let r : A →ₐ[K] B := ((schemeSectionsOverPullback K f j).app (op U)).hom
  have hApp (a : A) : r a = j.app U a := by
    change j.appLE U V le_rfl a = j.app U a
    rw [Scheme.Hom.appLE_eq_app]
  have hEq (y : Ω[A⁄K]) : g.app U (u y) = v (cotangentOfAlgHom r y) := by
    let S : Submodule A Ω[A⁄K] := Submodule.span A (Set.range (D K A))
    have hx : y ∈ S := by
      change y ∈ (Submodule.span A (Set.range (D K A)) : Submodule A Ω[A⁄K])
      rw [span_range_derivation]
      trivial
    refine Submodule.span_induction (R := A) (M := Ω[A⁄K]) (s := Set.range (D K A))
      (p := fun (y : Ω[A⁄K]) _ => g.app U (u y) = v (cotangentOfAlgHom r y))
      ?_ ?_ ?_ ?_ hx
    · rintro _ ⟨a, rfl⟩
      rw [show u (D K A a) = d.d a from schemeCotangentDerivationSectionMap_D K f M d (op U) a,
        cotangentOfAlgHom_D, show v (D K B (r a)) = e.d (r a) from
          schemeCotangentDerivationSectionMap_D K (j ≫ f) N e (op V) (r a), hApp]
      exact schemeCotangentSheafPushforwardMap_derivative K f j U a
    · change (g.app U).hom (u 0) = v (cotangentOfAlgHom r 0)
      simp only [map_zero]
    · intro x y _ _ hx hy
      change (g.app U).hom (u (x + y)) = v (cotangentOfAlgHom r (x + y))
      simp only [map_add, hx, hy]
    · intro a x _ hx
      let G := Γ(N, V)
      letI : Module A Γ(M, U) := (M.val.obj (op U)).isModule
      letI : Module B G := (N.val.obj (op V)).isModule
      let s (y : Ω[A⁄K]) : Γ(M, U) := u y
      let t (y : Ω[B⁄K]) : G := v y
      let P (y : Γ(M, U)) : G := g.app U y
      have h₁ : P (s (a • x)) = r a • P (s x) := by
        have hu : s (a • x) = a • s x :=
          schemeCotangentDerivationSectionMap_smul K f M d (op U) a x
        have hg : P (a • s x) = (j.app U a : B) • P (s x) :=
          Scheme.Modules.Hom.app_smul g a (s x)
        exact (congrArg P hu).trans (hg.trans (congrArg (· • P (s x)) (hApp a).symm))
      have h₂ : t (cotangentOfAlgHom r (a • x)) = r a • t (cotangentOfAlgHom r x) := by
        rw [cotangentOfAlgHom_smul]
        exact schemeCotangentDerivationSectionMap_smul K (j ≫ f) N e (op V) (r a) (cotangentOfAlgHom r x)
      change P (s x) = t (cotangentOfAlgHom r x) at hx
      exact h₁.trans ((congrArg (fun y : G => r a • y) hx).trans h₂.symm)
  exact hEq x

end

end Uniruledness.AbelianCover
