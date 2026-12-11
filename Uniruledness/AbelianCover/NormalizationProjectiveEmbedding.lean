import Uniruledness.AbelianCover.NormalizationGlobalProjectiveEmbedding
import Uniruledness.AbelianCover.SegreProjectiveEmbedding

/-!
# The normalization embeds into a single projective space
-/

namespace Uniruledness.AbelianCover

open AlgebraicGeometry CategoryTheory Limits Uniruledness.AppendixA

noncomputable section

universe u

variable (K : Type u) [Field K] [CharZero K]

local instance normalizationEmbeddingBaseIntegral : IsIntegral (toricScheme K) := toricScheme_isIntegral K

variable [CharZero (toricScheme K).functionField]

private abbrev Z := toricKummerCover K (hBranchRatio K)
private abbrev n := toricKummerCoverMap K (hBranchRatio K)

set_option maxRecDepth 3072 in
set_option maxHeartbeats 14500000 in
set_option backward.isDefEq.respectTransparency false in
/-- The actual normalized threefold is the source of a closed immersion
into projective space with one coordinate for each pair of a toric
homogeneous coordinate and a branch coordinate. -/
theorem hBranchNormalization_has_projectiveEmbedding
    {ζ : (toricScheme K).functionField} (hζ : IsPrimitiveRoot ζ 3) :
    ∃ j : Z K ⟶ polynomialProjectiveSpace (ToricHomogeneousIndex × Fin 4) K,
      IsClosedImmersion j ∧
        j ≫ polynomialProjectiveStructureMap (ToricHomogeneousIndex × Fin 4) K =
          n K ≫ toricStructureMap K := by
  obtain ⟨j, hJ, hj⟩ := hBranchNormalization_has_absoluteProjectiveProductEmbedding K hζ
  obtain ⟨s, hS, hs⟩ := exists_segreProjectiveClosedImmersion (I := ToricHomogeneousIndex) (J := Fin 4) K
  let a := toricAmbientProjectiveStructureMap K
  let b := branchProjectiveStructureMap K
  let a' := polynomialProjectiveStructureMap ToricHomogeneousIndex K
  let b' := polynomialProjectiveStructureMap (Fin 4) K
  have ha : a = a' := by
    change toricAmbientProjectiveStructureMap K =
      polynomialProjectiveStructureMap ToricHomogeneousIndex K
    rfl
  have hb : b = b' := by
    change branchProjectiveStructureMap K = polynomialProjectiveStructureMap (Fin 4) K
    rfl
  let E := pullback.congrHom ha hb
  have hF {a₀ a₁ : toricAmbientProjectiveSpace K ⟶ Spec (CommRingCat.of K)}
      {b₀ b₁ : branchProjectiveSpace K ⟶ Spec (CommRingCat.of K)}
      (ha : a₀ = a₁) (hb : b₀ = b₁) :
      (pullback.congrHom ha hb).hom ≫ pullback.fst a₁ b₁ = pullback.fst a₀ b₀ := by
    subst a₁
    subst b₁
    simp [pullback.congrHom]
  letI : IsClosedImmersion j := hJ
  letI : IsClosedImmersion s := hS
  refine ⟨j ≫ E.hom ≫ s, inferInstance, ?_⟩
  have hProj : E.hom ≫ pullback.fst a' b' = pullback.fst a b := hF ha hb
  calc
    _ = j ≫ E.hom ≫ (s ≫ polynomialProjectiveStructureMap (ToricHomogeneousIndex × Fin 4) K) := by
      simp only [Category.assoc]
    _ = j ≫ E.hom ≫ pullback.fst a' b' ≫ a' := by rw [hs]
    _ = (j ≫ pullback.fst a b) ≫ a := by
      rw [← Category.assoc E.hom, hProj, ← ha, Category.assoc]
    _ = _ := by rw [hj, Category.assoc, toricProjectiveEmbedding_comp_structureMap]

end

end Uniruledness.AbelianCover
