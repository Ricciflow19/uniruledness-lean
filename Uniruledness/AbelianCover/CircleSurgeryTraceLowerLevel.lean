import Uniruledness.AbelianCover.CircleSurgeryTraceLevelPieces
import Uniruledness.AbelianCover.FramedCircleAnnulusRelation
import Uniruledness.AbelianCover.OpenOverlapLevelHomeomorphism

/-! The lower marked level of the trace is the original manifold,
with its original framed disk and retained exterior. -/

namespace Uniruledness.AbelianCover

open Function Metric Set Topology TopologicalSpace
open scoped ContDiff Manifold Topology

noncomputable section

private abbrev Euc (d : ℕ) := EuclideanSpace ℝ (Fin d)
private abbrev J (n : ℕ) := 𝓘(ℝ, Euc (n + 2))
private abbrev Sphere (n : ℕ) := sphere (0 : Euc (n + 1)) 1

variable {M : Type} [TopologicalSpace M] {n : ℕ} [ChartedSpace (Euc (n + 2)) M]

/-- Inverting the cap's polar coordinates gives the original
positive-radius point of the framed lower disk. -/
def circleSurgeryTrace_lowerDiskFromCap (y : ℂ × Sphere n) : Circle × Euc (n + 1) :=
  (((logarithmicPolarHomeomorph (1 : Circle)).symm y.1).2, ‖y.1‖ • y.2.val)

private theorem circleSurgeryTrace_lowerDiskFromCap_polar {n : ℕ}
    {r : ℝ} (hr : 0 < r) (p : Circle) (q : Sphere n) :
    circleSurgeryTrace_lowerDiskFromCap (r • p.val, q) = (p, r • q.val) := by
  let A := logarithmicPolarHomeomorph (1 : Circle)
  have hA : A (Real.log r, p) = r • p.val := by
    change Real.exp (Real.log r) • p.val = r • p.val
    rw [Real.exp_log hr]
  have hInv : (A.symm (r • p.val)).2 = p := by
    rw [← hA, A.left_inv (mem_univ _)]
  have hNorm : ‖r • p.val‖ = r := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr, mem_sphere_zero_iff_norm.mp p.property, mul_one]
  exact Prod.ext hInv (congrArg (fun s : ℝ => s • q.val) hNorm)

set_option maxHeartbeats 13400000 in
/-- The negative marked height of the trace is homeomorphic to the
original manifold, with the prescribed lower disk and exterior maps. -/
theorem exists_circleSurgeryTrace_lowerLevel_homeomorph
    (T : FramedInteriorCircleTube (J n) M (n + 1)) (q₀ : Sphere n)
    {τ l u a b : ℝ} (hτ : 0 < τ) (ha : 0 < a) (hab : a < b) (hb : b < T.radius)
    (ht : -τ ∈ Ioo l u) (ρ : M → ℝ) (hρ : Continuous ρ)
    (hRadius : ∀ p v, ‖v‖ ≤ b → ρ (T.tube (p, v)) = ‖v‖)
    (hBelow : ρ ⁻¹' Iio b = T.tube '' (univ ×ˢ ball (0 : Euc (n + 1)) b))
    (e : OpenPartialHomeomorph (⟨{x | a < ρ x}, isOpen_lt continuous_const hρ⟩ : Opens M)
      (circleSurgeryCap n b))
    (hES : e.source = {x | ρ x.val < b})
    (hGraph : ∀ x y, x ∈ e.source ∧ e x = y ↔ FramedCircleAnnulusRel T a b x.val y.val) :
    let U : Opens M := ⟨{x | a < ρ x}, isOpen_lt continuous_const hρ⟩
    let X := circleSurgeryTraceOutside U l u
    let Y := circleSurgeryTraceHandle n l u (τ + 2 * b ^ 2)
    let r := fun x : X => τ + 2 * ρ x.val.2.val ^ 2
    ∀ (G : OpenPartialHomeomorph X Y),
      G.source = r ⁻¹' Iio (τ + 2 * b ^ 2) →
      (∀ x ∈ G.source, x.val.1 = -τ → (G x).val =
        (negativeQuadraticMorseLevel τ hτ (circleSurgeryTrace_lowerDiskFromCap (e x.val.2).val)).val) →
      ∀ F : OpenOverlapGlue G → ℝ,
        (∀ x, F (openOverlapGlueInl G x) = x.val.1) →
        (∀ y, F (openOverlapGlueInr G y) = quadraticMorseFunction y.val) →
        ∃ D : M ≃ₜ {z : OpenOverlapGlue G // F z = -τ},
          (∀ x : U, (D x.val).val =
            openOverlapGlueInl G ((circleSurgeryTraceOutsideLevel l u (-τ) ht x).val)) ∧
          ∀ z : circleSurgeryTraceLowerDisk n b, (D (T.tube z.val)).val =
            openOverlapGlueInr G ((circleSurgeryTraceLowerHandleLevel hτ (ha.trans hab) ht z).val) := by
  intro U X Y r G hGS hEnd F hLeft hRight
  let B := circleSurgeryTraceLowerDisk n b
  let W := {z : OpenOverlapGlue G // F z = -τ}
  let O := circleSurgeryTraceOutsideLevel (M := U) l u (-τ) ht
  let K := circleSurgeryTraceLowerHandleLevel (n := n) hτ (ha.trans hab) ht
  let i (x : U) : W := ⟨openOverlapGlueInl G (O x).val, (hLeft _).trans (O x).property⟩
  let j (y : B) : W := ⟨openOverlapGlueInr G (K y).val, (hRight _).trans (K y).property⟩
  let f : U → M := Subtype.val
  let g (y : B) : M := T.tube y.val
  have hi : IsOpenEmbedding i :=
    (openEmbedding_heightFiber (openOverlapGlueInl_isOpenEmbedding G) (fun x : X => x.val.1)
      F hLeft (-τ)).comp O.isOpenEmbedding
  have hj : IsOpenEmbedding j :=
    (openEmbedding_heightFiber (openOverlapGlueInr_isOpenEmbedding G)
      (fun y : Y => quadraticMorseFunction y.val) F hRight (-τ)).comp K.isOpenEmbedding
  have hB : (B : Set (Circle × Euc (n + 1))) ⊆ T.tube.source := by
    intro z hz
    rw [T.tube_source]
    exact ⟨hz.1, ball_subset_ball hb.le hz.2⟩
  have hg : IsOpenEmbedding g := by
    refine IsOpenEmbedding.of_continuous_injective_isOpenMap
      (T.tube.continuousOn_toFun.comp_continuous continuous_subtype_val (fun z => hB z.property))
      (fun y z h => Subtype.ext (T.tube.injOn (hB y.property) (hB z.property) h)) ?_
    intro S hS
    have hO := B.isOpen.isOpenEmbedding_subtypeVal.isOpenMap S hS
    have hSub : Subtype.val '' S ⊆ T.tube.source := fun _ ⟨z, _, hz⟩ => hz ▸ hB z.property
    rw [show g '' S = T.tube '' (Subtype.val '' S) by rw [image_image]]
    exact T.tube.isOpen_image_of_subset_source hO hSub
  have hSource (x : U) : (O x).val ∈ G.source ↔ x ∈ e.source := by
    rw [hGS, hES]
    change τ + 2 * ρ x.val ^ 2 < τ + 2 * b ^ 2 ↔ ρ x.val < b
    have hx := ha.trans (show a < ρ x.val from x.property)
    have hb' := ha.trans hab
    exact ⟨fun h => (sq_lt_sq₀ hx.le hb'.le).mp (by linarith),
      fun h => by linarith [(sq_lt_sq₀ hx.le hb'.le).mpr h]⟩
  have hW (x : U) (hx : x ∈ e.source) :
      ∃ y : B, y.val = circleSurgeryTrace_lowerDiskFromCap (e x).val ∧ g y = x.val := by
    obtain ⟨d, p, q, hd, hX, hY⟩ := (hGraph x (e x)).mp ⟨hx, rfl⟩
    have hd₀ := ha.trans hd.1
    have hN : ‖d • q.val‖ = d := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hd₀, mem_sphere_zero_iff_norm.mp q.property, mul_one]
    let y : B := ⟨(p, d • q.val), mem_univ _, mem_ball_zero_iff.mpr (hN.trans_lt hd.2)⟩
    exact ⟨y, by rw [hY, circleSurgeryTrace_lowerDiskFromCap_polar hd₀], hX.symm⟩
  have hRel (x : U) (y : B) : f x = g y ↔ i x = j y := by
    have h₀ : i x = j y ↔ openOverlapGlueInl G (O x).val = openOverlapGlueInr G (K y).val :=
      ⟨congrArg Subtype.val, fun h => Subtype.ext h⟩
    rw [h₀, openOverlapGlueInl_eq_inr_iff, hSource]
    constructor
    · intro hxy
      have hNorm : ‖y.val.2‖ < b := mem_ball_zero_iff.mp y.property.2
      have hρx : ρ x.val < b := by
        change x.val = T.tube y.val at hxy
        rw [hxy, hRadius y.val.1 y.val.2 hNorm.le]
        exact hNorm
      have hx : x ∈ e.source := hES.symm ▸ (show x ∈ {x | ρ x.val < b} from hρx)
      obtain ⟨w, hW₁, hW₂⟩ := hW x hx
      have hw : w = y := hg.injective (hW₂.trans hxy)
      have hG := hEnd (O x).val ((hSource x).mpr hx) (O x).property
      change (G (O x).val).val = (negativeQuadraticMorseLevel τ hτ
        (circleSurgeryTrace_lowerDiskFromCap (e x).val)).val at hG
      refine ⟨hx, Subtype.ext ?_⟩
      rw [← hw, hG, ← hW₁]
      rfl
    · rintro ⟨hx, hy⟩
      obtain ⟨w, hW₁, hW₂⟩ := hW x hx
      have hG := hEnd (O x).val ((hSource x).mpr hx) (O x).property
      have hEq : (negativeQuadraticMorseLevel τ hτ w.val).val =
          (negativeQuadraticMorseLevel τ hτ y.val).val := by
        rw [hW₁]
        exact hG.symm.trans (congrArg Subtype.val hy)
      have hw : w = y := Subtype.ext ((negativeQuadraticMorseLevel τ hτ).injective (Subtype.ext hEq))
      exact hW₂.symm.trans (congrArg g hw)
  have hCoverM (z : M) : z ∈ range f ∪ range g := by
    by_cases hz : a < ρ z
    · exact Or.inl ⟨⟨z, hz⟩, rfl⟩
    · have hZ : z ∈ ρ ⁻¹' Iio b := (le_of_not_gt hz).trans_lt hab
      obtain ⟨y, hy, rfl⟩ := hBelow ▸ hZ
      exact Or.inr ⟨⟨y, hy⟩, rfl⟩
  have hCoverW (z : W) : z ∈ range i ∪ range j := by
    rcases openOverlapGlue_cover G z.val with ⟨x, hx⟩ | ⟨y, hy⟩
    · have hxT : x.val.1 = -τ := (hLeft x).symm.trans ((congrArg F hx).trans z.property)
      obtain ⟨w, hW'⟩ := O.surjective ⟨x, hxT⟩
      exact Or.inl ⟨w, Subtype.ext ((congrArg (fun v => openOverlapGlueInl G v.val) hW').trans hx)⟩
    · have hyT : quadraticMorseFunction y.val = -τ := (hRight y).symm.trans
        ((congrArg F hy).trans z.property)
      obtain ⟨w, hW'⟩ := K.surjective ⟨y, hyT⟩
      exact Or.inr ⟨w, Subtype.ext ((congrArg (fun v => openOverlapGlueInr G v.val) hW').trans hy)⟩
  let : Nonempty B := ⟨⟨(1, 0), mem_univ _, mem_ball_self (ha.trans hab)⟩⟩
  let : Nonempty U := ⟨e.symm ⟨(0, q₀), by change ‖(0 : ℂ)‖ < b; simpa using ha.trans hab⟩⟩
  obtain ⟨D, hD₁, hD₂⟩ := exists_homeomorph_of_matching_open_covers f g i j
    U.isOpen.isOpenEmbedding_subtypeVal hg hi hj hCoverM hCoverW hRel
  exact ⟨D, fun x => congrArg Subtype.val (hD₁ x), fun y => congrArg Subtype.val (hD₂ y)⟩

end

end Uniruledness.AbelianCover
