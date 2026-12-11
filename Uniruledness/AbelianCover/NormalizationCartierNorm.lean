import Uniruledness.AbelianCover.AffineNormalizationNormDLog
import Uniruledness.AbelianCover.NormalizationWeilPrincipalPushforward

/-!
# Norm of Cartier equations on a finite normalization
-/

namespace Uniruledness.AbelianCover

open AlgebraicGeometry CategoryTheory Opposite Order TopologicalSpace Uniruledness.AppendixA

noncomputable section

universe u v

variable (X : Scheme.{u}) [IsIntegral X] (L : Type u) [Field L] [Algebra X.functionField L]
  [FiniteDimensional X.functionField L]
variable (U₀ : X.Opens) [Nonempty U₀] (hU₀ : IsAffineOpen U₀)

private abbrev Z := fieldNormalization X L
private abbrev p := fieldNormalizationMap X L
private abbrev F := X.functionField
private abbrev G := (Z X L).functionField
private abbrev e := fieldNormalizationFunctionFieldEquiv X L U₀ hU₀

private abbrev normHom : G X L →* F X := (Algebra.norm (F X)).comp (e X L U₀ hU₀).toMonoidHom

variable {I : Type v} (W : I → X.Opens) (hCover : iSup W = ⊤)
variable (hAff : ∀ i j, IsAffineOpen (W i ⊓ W j))
variable (hNonempty : ∀ i j, Nonempty ↥(show X.Opens from W i ⊓ W j))
variable (hNormal : ∀ i j, IsIntegrallyClosed Γ(X, W i ⊓ W j))
variable (D : RationalCartierEquations (Z X L) I)
variable (a : ∀ i j, Γ(Z X L, (p X L) ⁻¹ᵁ (W i ⊓ W j))ˣ)
variable (hRatio : ∀ i j,
  letI := hNonempty i j
  Units.map (normalizationSectionsToField X L (W i ⊓ W j)).hom.toMonoidHom (a i j) =
    Units.map (e X L U₀ hU₀).toMonoidHom (D.equation i / D.equation j))

set_option maxRecDepth 3072 in
set_option maxHeartbeats 13000000 in
set_option backward.isDefEq.respectTransparency false in
/-- Cartier equations with regular transition units on the preimages
of the base charts have a Cartier norm on those base charts. -/
def normalizationCartierNorm : RationalCartierEquations X I where
  opens := W
  cover := hCover
  equation i := Units.map (normHom X L U₀ hU₀) (D.equation i)
  unit_ratio i j x hi hj := by
    let V := W i ⊓ W j
    let hx : x ∈ V := ⟨hi, hj⟩
    letI : Nonempty V := hNonempty i j
    letI : IsIntegrallyClosed Γ(X, V) := hNormal i j
    let d := affineNormalizationNormUnit X L V (hAff i j) (a i j)
    refine ⟨Units.map (X.presheaf.germ V x hx).hom.toMonoidHom d, ?_⟩
    change algebraMap (X.presheaf.stalk x) (F X) (X.presheaf.germ V x hx (d : Γ(X, V))) = _
    rw [X.algebraMap_germ_eq_germToFunctionField hx]
    change X.germToFunctionField V (affineNormalizationNorm X L V (hAff i j) (a i j)) = _
    rw [affineNormalizationNorm_toField, ← Units.val_div_eq_div_val, ← map_div]
    exact congrArg (fun b : Lˣ => Algebra.norm (F X) (b : L)) (hRatio i j)

variable [CharZero (F X)] [IsNoetherian X] [IsNoetherian (Z X L)] [CompactSpace (Z X L)]

set_option maxRecDepth 6144 in
set_option maxHeartbeats 19500000 in
set_option backward.isDefEq.respectTransparency false in
/-- The Weil divisor of the Cartier norm equals the finite pushforward
of the original Cartier divisor when the charts are base preimages. -/
theorem normalizationCartierNorm_toWeilDivisor [Finite I]
    (hOpen : ∀ i, D.opens i = (p X L) ⁻¹ᵁ W i)
    (hDVR : ∀ x : X, coheight x = 1 → IsDiscreteValuationRing (X.presheaf.stalk x)) :
    (normalizationCartierNorm X L U₀ hU₀ W hCover hAff hNonempty hNormal D a hRatio).toWeilDivisor =
      weilCyclePushforward (p X L) D.toWeilDivisor := by
  let E := normalizationCartierNorm X L U₀ hU₀ W hCover hAff hNonempty hNormal D a hRatio
  apply Subtype.ext
  ext x
  have hx : x ∈ iSup W := by rw [hCover]; trivial
  obtain ⟨i, hi⟩ := Opens.mem_iSup.mp hx
  have hP := normalizationWeilCyclePushforward_principal X L U₀ hU₀ hDVR (D.equation i)
  have hAt := congrArg (fun c : AlgebraicCycle.weilDivisors X ℤ => c.val x) hP
  change Scheme.ord (Algebra.norm (F X) (e X L U₀ hU₀ (D.equation i))) x =
    ∑ᶠ y ∈ (p X L) ⁻¹' {x}, Scheme.ord (D.equation i : G X L) y *
      AlgebraicCycle.mapCoeff (p X L) coheight coheight y at hAt
  change E.toCycle x =
    ∑ᶠ y ∈ (p X L) ⁻¹' {x}, D.toCycle y * AlgebraicCycle.mapCoeff (p X L) coheight coheight y
  rw [E.toCycle_apply (i := i) hi]
  refine hAt.trans ?_
  apply finsum_mem_congr rfl
  intro y hy
  have hyx : p X L y = x := Set.mem_singleton_iff.mp hy
  have hyi : y ∈ D.opens i := by
    rw [hOpen]
    change p X L y ∈ W i
    rwa [hyx]
  rw [D.toCycle_apply hyi]

end

end Uniruledness.AbelianCover
