import Uniruledness.AbelianCover.FramedTubeExteriorPaths
import Uniruledness.AbelianCover.RebasedSurgerySphere
import Uniruledness.AbelianCover.FramedSurgerySecondHomotopy
import Uniruledness.AbelianCover.SurjectiveSurgeryGeneratorTransfer

/-! Translate a framed sphere along a normal ray to the overlap of
an interior surgery. The translated sphere still represents the
original based class after changing basepoint in the retained part. -/

namespace Uniruledness.AbelianCover

open Function Metric Module Set Topology
open scoped OnePoint Topology.Homotopy unitInterval

noncomputable section

universe u v

variable {E V W : Type u}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [TopologicalSpace W]

private abbrev Sphere (T : Type u) [NormedAddCommGroup T] := sphere (0 : T) 1
private abbrev Cap (E V : Type u) [NormedAddCommGroup E] [NormedAddCommGroup V] (b : ℝ) :=
  {v : E × Sphere V | ‖v.1‖ < b}

/-- A sphere map at a fixed normal translation within a framed tube. -/
def framedTubeTranslatedSphere {X : Type v} [TopologicalSpace X]
    (tube : OpenPartialHomeomorph (Sphere E × V) W) {r : ℝ}
    (hSource : tube.source = univ ×ˢ ball (0 : V) r)
    (s : C(X, Sphere E)) (v : V) (hv : ‖v‖ < r) : C(X, W) :=
  ⟨fun z => tube (s z, v), tube.continuousOn.comp_continuous (s.continuous.prodMk continuous_const)
    (fun _ => hSource.symm ▸ ⟨mem_univ _, by simpa only [mem_ball_zero_iff] using hv⟩)⟩

/-- The translated sphere is freely homotopic to the core sphere
through the intervening normal segments. -/
theorem framedTubeTranslatedSphere_homotopic_core {X : Type v} [TopologicalSpace X]
    (tube : OpenPartialHomeomorph (Sphere E × V) W) {r : ℝ}
    (hSource : tube.source = univ ×ˢ ball (0 : V) r)
    (s : C(X, Sphere E)) (v : V) (hv : ‖v‖ < r) :
    (framedTubeTranslatedSphere tube hSource s 0 (by simpa using (norm_nonneg v).trans_lt hv)).Homotopic
      (framedTubeTranslatedSphere tube hSource s v hv) := by
  let K (z : I × X) : Sphere E × V := (s z.2, z.1.val • v)
  have hK : Continuous K := (s.continuous.comp continuous_snd).prodMk
    ((continuous_subtype_val.comp continuous_fst).smul continuous_const)
  have hInside (z : I × X) : K z ∈ tube.source := by
    rw [hSource]
    refine ⟨mem_univ _, ?_⟩
    change z.1.val • v ∈ ball (0 : V) r
    rw [mem_ball_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_nonneg z.1.property.1]
    exact (mul_le_of_le_one_left (norm_nonneg v) z.1.property.2).trans_lt hv
  refine ⟨{
    toFun := tube ∘ K
    continuous_toFun := tube.continuousOn.comp_continuous hK hInside
    map_zero_left := fun z => ?_
    map_one_left := fun z => ?_ }⟩
  · change tube (s z, (0 : ℝ) • v) = tube (s z, 0)
    rw [zero_smul]
  · change tube (s z, (1 : ℝ) • v) = tube (s z, v)
    rw [one_smul]

set_option maxHeartbeats 5100000 in
/-- For a simply connected ambient manifold, surgery along the tube
kills the original class of any sphere freely homotopic to its core.
The lift to the retained piece is based at a point in that piece. -/
theorem exists_secondHomotopy_lift_killed_by_framedSphereSurgery
    [SimplyConnectedSpace W]
    (tube : OpenPartialHomeomorph (Sphere E × V) W)
    {a c b r : ℝ} (ha : 0 < a) (hac : a < c) (hcb : c < b) (hbr : b < r)
    (hTube : tube.source = univ ×ˢ ball (0 : V) r)
    (ρ : W → ℝ) (hρ : Continuous ρ)
    (hRadius : ∀ p v, ‖v‖ ≤ b → ρ (tube (p, v)) = ‖v‖)
    (hBelow : ρ ⁻¹' Iio b = tube '' (univ ×ˢ ball (0 : V) b))
    (e : OpenPartialHomeomorph {z : W | a < ρ z} (Cap E V b))
    (hSource : e.source = {z | ρ z.val < b})
    (q₀ : Sphere V) (hDim : 3 < finrank ℝ V)
    (x : {z : W | a < ρ z}) (f : C(OnePoint ℂ, W)) (hf : f ∞ = x.val)
    (s : C(OnePoint ℂ, Sphere E))
    (hFree : f.Homotopic (framedTubeTranslatedSphere tube hTube s 0
      (by simpa using ha.trans (hac.trans (hcb.trans hbr))))) :
    let U := {z : W | a < ρ z}
    let i : C(U, W) := ⟨Subtype.val, continuous_subtype_val⟩
    let j : C(U, OpenOverlapGlue e) := ⟨openOverlapGlueInl e, (openOverlapGlueInl_isOpenEmbedding e).continuous⟩
    ∃ k : HomotopyGroup (Fin 2) U x,
      homotopyGroupInducedMap i (rfl : i x = i x) k = Quotient.mk'' (onePointComplexGenLoop f hf) ∧
      homotopyGroupInducedMap j (rfl : j x = j x) k = 1 := by
  intro U i j
  let v : V := c • q₀.val
  have hv : ‖v‖ = c := by
    have hc := ha.trans hac
    simp [v, norm_smul, Real.norm_eq_abs, abs_of_pos hc, mem_sphere_zero_iff_norm.mp q₀.property]
  have hvr : ‖v‖ < r := by rw [hv]; exact hcb.trans hbr
  have hvb : ‖v‖ ≤ b := by rw [hv]; exact hcb.le
  let g₀ := framedTubeTranslatedSphere tube hTube s v hvr
  have hρg (z : OnePoint ℂ) : ρ (g₀ z) = c := (hRadius (s z) v hvb).trans hv
  have hIn (z : OnePoint ℂ) : g₀ z ∈ U := by
    change a < ρ (g₀ z)
    rw [hρg]
    exact hac
  let g : C(OnePoint ℂ, U) :=
    ⟨fun z => ⟨g₀ z, hIn z⟩, g₀.continuous.subtype_mk hIn⟩
  have hOverlap (z : OnePoint ℂ) : g z ∈ e.source := by
    rw [hSource]
    change ρ (g₀ z) < b
    rw [hρg]
    exact hcb
  have hFree' : f.Homotopic (i.comp g) :=
    hFree.trans (framedTubeTranslatedSphere_homotopic_core tube hTube s v hvr)
  have hPath : Joined x.val (g ∞).val := PathConnectedSpace.joined _ _
  obtain ⟨γ⟩ := framedTube_radialExterior_joined tube ha hac hcb hbr hTube ρ hρ hRadius hBelow
    (by omega) x (g ∞) hPath
  exact exists_secondHomotopy_lift_killed_by_rebased_overlap_sphere
    e i x f hf g hOverlap hFree' γ hDim

set_option maxHeartbeats 6200000 in
/-- Interior surgery gives a surjection of second homotopy groups
that kills the chosen framed core class. Generation by the incoming
group and any remaining classes passes to the surgered manifold. -/
theorem exists_secondHomotopy_surgery_surjection_killing_core
    {B : Type u} [TopologicalSpace B] [SimplyConnectedSpace W]
    [FiniteDimensional ℝ E]
    (tube : OpenPartialHomeomorph (Sphere E × V) W)
    {a c b r : ℝ} (ha : 0 < a) (hac : a < c) (hcb : c < b) (hbr : b < r)
    (hTube : tube.source = univ ×ˢ ball (0 : V) r)
    (ρ : W → ℝ) (hρ : Continuous ρ)
    (hRadius : ∀ p v, ‖v‖ ≤ b → ρ (tube (p, v)) = ‖v‖)
    (hBelow : ρ ⁻¹' Iio b = tube '' (univ ×ˢ ball (0 : V) b))
    (e : OpenPartialHomeomorph {z : W | a < ρ z} (Cap E V b))
    (hSource : e.source = {z | ρ z.val < b}) (hTarget : e.target = {z | a < ‖z.val.1‖})
    (hOverlap : ∀ z ∈ e.source, ρ z.val = ‖(e z).val.1‖)
    (q₀ : Sphere V) (hDimV : 3 < finrank ℝ V) (hDimE : 2 < finrank ℝ E)
    (g : C(B, {z : W | a < ρ z})) (b₀ : B) (hBase : c ≤ ρ (g b₀).val)
    (f : C(OnePoint ℂ, W)) (hf : f ∞ = (g b₀).val) (s : C(OnePoint ℂ, Sphere E))
    (hFree : f.Homotopic (framedTubeTranslatedSphere tube hTube s 0
      (by simpa using ha.trans (hac.trans (hcb.trans hbr))))) :
    let U := {z : W | a < ρ z}
    let i : C(U, W) := ⟨Subtype.val, continuous_subtype_val⟩
    let j : C(U, OpenOverlapGlue e) := ⟨openOverlapGlueInl e, (openOverlapGlueInl_isOpenEmbedding e).continuous⟩
    let F := homotopyGroupInducedMap (N := Fin 2) (x := b₀) (i.comp g) rfl
    let G := homotopyGroupInducedMap (N := Fin 2) (x := b₀) (j.comp g) rfl
    let z : HomotopyGroup (Fin 2) W (g b₀).val := Quotient.mk'' (onePointComplexGenLoop f hf)
    ∃ L : HomotopyGroup (Fin 2) W (g b₀).val →* HomotopyGroup (Fin 2) (OpenOverlapGlue e) (j (g b₀)),
      Surjective L ∧ L z = 1 ∧ L.comp F = G ∧
      ∀ S : Set (HomotopyGroup (Fin 2) W (g b₀).val),
        F.range ⊔ Subgroup.closure (insert z S) = ⊤ →
        G.range ⊔ Subgroup.closure (L '' S) = ⊤ := by
  intro U i j F G z
  let K := homotopyGroupInducedMap (N := Fin 2) (x := g b₀) i rfl
  let J := homotopyGroupInducedMap (N := Fin 2) (x := g b₀) j rfl
  have hK : Bijective K :=
    framedTube_radialExterior_homotopyGroup_bijective (N := Fin 2) tube ha hac hcb hbr hTube
      ρ hρ hRadius hBelow (g b₀) hBase (by simpa using hDimV)
  have hJ : Surjective J :=
    framedSurgery_secondHomotopy_surjective_from_retained ρ hρ ha hac hcb q₀ e hSource hTarget hOverlap
      (g b₀) hBase hDimE
  obtain ⟨k, hk, hk'⟩ := exists_secondHomotopy_lift_killed_by_framedSphereSurgery
    tube ha hac hcb hbr hTube ρ hρ hRadius hBelow e hSource q₀ hDimV (g b₀) f hf s hFree
  let A := MulEquiv.ofBijective K hK
  let L : HomotopyGroup (Fin 2) W (g b₀).val →* HomotopyGroup (Fin 2) (OpenOverlapGlue e) (j (g b₀)) :=
    J.comp A.symm.toMonoidHom
  have hL : Surjective L := hJ.comp A.symm.surjective
  have hKill : L z = 1 := by
    change K k = z at hk
    rw [← hk]
    change J (A.symm (A k)) = 1
    exact (congrArg J (A.symm_apply_apply k)).trans hk'
  let H := homotopyGroupInducedMap (N := Fin 2) (x := b₀) g rfl
  have hF : F = K.comp H := homotopyGroupInducedMap_comp g (rfl : g b₀ = g b₀) i rfl
  have hG : G = J.comp H := homotopyGroupInducedMap_comp g (rfl : g b₀ = g b₀) j rfl
  have hComp : L.comp F = G := by
    rw [hF, hG]
    ext u
    change J (A.symm (A (H u))) = J (H u)
    rw [A.symm_apply_apply]
  refine ⟨L, hL, hKill, hComp, fun S hGen => ?_⟩
  have h := map_sup_closure_image_eq_top_of_kills_one L hL F.range hKill hGen
  rwa [← MonoidHom.range_comp, hComp] at h

end

end Uniruledness.AbelianCover
