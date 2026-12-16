import Uniruledness.AbelianCover.DiskAttachmentSphereLoops
import Uniruledness.AbelianCover.TransportedLoopNormalClosure
import Uniruledness.AbelianCover.HomotopicNormalGenerators

/-! The fundamental group quotient for a disk attachment
can be written using the original boundary attaching map. -/

namespace Uniruledness.AbelianCover

open Function Metric Set Topology

noncomputable section

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace M]

private theorem fundamentalGroup_mapOfEq_comp'
    {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    (f : C(X, Y)) (g : C(Y, Z)) (x : X) {z : Z} (h : (g.comp f) x = z) :
    FundamentalGroup.mapOfEq (g.comp f) h =
      (FundamentalGroup.mapOfEq g h).comp (FundamentalGroup.map f x) := by
  subst z
  rw [fundamentalGroup_mapOfEq_rfl, fundamentalGroup_mapOfEq_rfl, fundamentalGroup_map_comp']

private theorem fundamentalGroup_map_comp_mapOfEq
    {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    (f : C(X, Y)) (g : C(Y, Z)) (x : X) {y : Y} (h : f x = y) :
    FundamentalGroup.mapOfEq (g.comp f) (congrArg g h) =
      (FundamentalGroup.map g y).comp (FundamentalGroup.mapOfEq f h) := by
  subst y
  rw [fundamentalGroup_mapOfEq_rfl, fundamentalGroup_mapOfEq_rfl, fundamentalGroup_map_comp']

private theorem fundamentalGroup_mapOfEq_of_eq
    {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {f g : C(X, Y)}
    (he : f = g) (x : X) (hp : f x = g x) :
    FundamentalGroup.mapOfEq f hp = FundamentalGroup.map g x := by
  subst g
  exact fundamentalGroup_mapOfEq_rfl f

private theorem fundamentalGroup_mapOfEq_bijective_of_homotopyEquiv
    {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (H : ContinuousMap.HomotopyEquiv X Y) (x : X) {y : Y} (h : H.toFun x = y) :
    Bijective (FundamentalGroup.mapOfEq H.toFun h) := by
  subst y
  rw [fundamentalGroup_mapOfEq_rfl]
  exact fundamentalGroup_map_bijective_of_homotopyEquiv H x

private theorem fundamentalGroup_mapsOfEq_conjugate_of_homotopy
    {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {f g : C(X, Y)} (H : f.Homotopy g) (x : X) {y : Y} (h : f x = y) :
    ∃ D : FundamentalGroup Y y ≃* FundamentalGroup Y (g x),
      D.toMonoidHom.comp (FundamentalGroup.mapOfEq f h) = FundamentalGroup.map g x := by
  subst y
  rw [fundamentalGroup_mapOfEq_rfl]
  exact fundamentalGroup_maps_conjugate_of_homotopy H x

set_option maxHeartbeats 12500000 in
set_option maxRecDepth 1600 in
/-- If an embedded closed disk is attached along a
path-connected sphere, the group of the resulting space
is the fundamental group of the lower set modulo the
normal closure of the boundary attaching map. -/
theorem diskAttachment_fundamentalGroup_inclusion_of_boundary
    {R : ℝ} (hR : 0 < R)
    (L : Set M) (hClosed : IsClosed L) (hPath : IsPathConnected L)
    (e : C(closedBall (0 : E) R, M)) (hE : IsClosedEmbedding e)
    (hL : ∀ v : closedBall (0 : E) R, e v ∈ L ↔ v.val ∈ sphere 0 R)
    (hSphere : IsPathConnected (sphere (0 : E) R)) (s : sphere (0 : E) R) :
    let W := diskAttachmentCarrier L e
    let a := diskAttachmentBoundaryMap L e hL
    let N := Subgroup.normalClosure (range (FundamentalGroup.map a s))
    let i : C(L, W) := ⟨fun z => ⟨z.val, Or.inl z.property⟩, continuous_subtype_val.subtype_mk _⟩
    let F := FundamentalGroup.map i (a s)
    Surjective F ∧ F.ker = N := by
  let W := diskAttachmentCarrier L e
  let r := R / 2
  let U := diskAttachmentExterior L e r
  let V := diskAttachmentInterior L e
  let j := overlapLeftInclusion U V
  let a := diskAttachmentBoundaryMap L e hL
  have hr₀ : 0 ≤ r := (half_pos hR).le
  have hr : r < R := by dsimp [r]; linarith
  obtain ⟨H, P, hInv, hMap⟩ := exists_diskAttachmentSphereLoopModel hr₀ hr L hClosed e hE hL
  obtain ⟨_, _, _, hQuot⟩ := diskAttachment_fundamentalGroup_quotient hr₀ hr L hClosed hPath e hE hL hSphere
  let o : ↥(U ∩ V) := P.toFun s
  obtain ⟨D, hD⟩ := hQuot o
  have hBase : H.toFun (j o) = a s := congrArg (fun f : C(sphere (0 : E) R, L) => f s) hMap
  let f := FundamentalGroup.mapOfEq H.toFun (x := j o) hBase
  have hBij : Bijective f := fundamentalGroup_mapOfEq_bijective_of_homotopyEquiv H (j o) hBase
  let F := MulEquiv.ofBijective f hBij
  let J := FundamentalGroup.map j o
  let G := FundamentalGroup.map P.toFun s
  have hSurj : Surjective G := (fundamentalGroup_map_bijective_of_homotopyEquiv P s).2
  have hComp : f.comp (J.comp G) = FundamentalGroup.map a s := by
    have h := fundamentalGroup_mapOfEq_of_eq hMap s hBase
    rw [fundamentalGroup_mapOfEq_comp' (j.comp P.toFun) H.toFun s hBase,
      fundamentalGroup_map_comp'] at h
    exact h
  have hCompAt (w : FundamentalGroup (sphere (0 : E) R) s) :
      F (J (G w)) = FundamentalGroup.map a s w :=
    congrArg (fun h : FundamentalGroup (sphere (0 : E) R) s →* FundamentalGroup L (a s) => h w) hComp
  have hRange : F '' range J = range (FundamentalGroup.map a s) := by
    ext z
    constructor
    · rintro ⟨_, ⟨v, rfl⟩, rfl⟩
      obtain ⟨w, rfl⟩ := hSurj v
      exact ⟨w, (hCompAt w).symm⟩
    · rintro ⟨w, rfl⟩
      exact ⟨J (G w), mem_range_self _, hCompAt w⟩
  have hN : (Subgroup.normalClosure (range J)).map F.toMonoidHom =
      Subgroup.normalClosure (range (FundamentalGroup.map a s)) := by
    exact (Subgroup.map_normalClosure (range J) F.toMonoidHom F.surjective).trans
      (congrArg Subgroup.normalClosure hRange)
  let i : C(L, W) := ⟨fun z => ⟨z.val, Or.inl z.property⟩, continuous_subtype_val.subtype_mk _⟩
  let k : C(U, W) := ⟨Subtype.val, continuous_subtype_val⟩
  let M₁ := FundamentalGroup.map i (a s)
  let M₂ := FundamentalGroup.map k (j o)
  have hK : k.comp H.invFun = i := by
    apply ContinuousMap.ext
    intro z
    exact Subtype.ext (hInv z)
  obtain ⟨hHom⟩ := H.left_inv
  have hHom' : (i.comp H.toFun).Homotopy k := by
    have h := (ContinuousMap.Homotopy.refl k).comp hHom
    have h₁ : k.comp (H.invFun.comp H.toFun) = i.comp H.toFun := by
      rw [← hK]
      rfl
    exact h₁ ▸ h
  have hBase' : (i.comp H.toFun) (j o) = i (a s) := congrArg i hBase
  obtain ⟨C₀, hC₀⟩ := fundamentalGroup_mapsOfEq_conjugate_of_homotopy hHom' (j o) hBase'
  have hIncl : FundamentalGroup.mapOfEq (i.comp H.toFun) hBase' = M₁.comp f :=
    fundamentalGroup_map_comp_mapOfEq H.toFun i (j o) hBase
  have hMain : C₀.toMonoidHom.comp (M₁.comp F.toMonoidHom) = M₂ := by
    rw [hIncl] at hC₀
    exact hC₀
  have hMainAt (w : FundamentalGroup U (j o)) : C₀ (M₁ (F w)) = M₂ w :=
    congrArg (fun H : FundamentalGroup U (j o) →* FundamentalGroup W o.val => H w) hMain
  have hK₂ : M₂.ker = Subgroup.normalClosure (range J) := by
    apply SetLike.ext
    intro w
    let N₂ := Subgroup.normalClosure (range J)
    have hD' : D (QuotientGroup.mk' N₂ w) = M₂ w := hD w
    constructor
    · intro hw
      have hw' : M₂ w = 1 := hw
      exact (QuotientGroup.eq_one_iff w).mp
        (D.injective ((hD'.trans hw').trans (map_one D).symm))
    · intro hw
      change M₂ w = 1
      exact hD'.symm.trans ((congrArg D ((QuotientGroup.eq_one_iff w).mpr hw)).trans (map_one D))
  have hS₂ : Surjective M₂ := by
    intro w
    obtain ⟨u, rfl⟩ := D.surjective w
    obtain ⟨v, rfl⟩ := QuotientGroup.mk_surjective u
    exact ⟨v, (hD v).symm⟩
  refine ⟨?_, ?_⟩
  · intro x
    obtain ⟨w, hw⟩ := hS₂ (C₀ x)
    exact ⟨F w, C₀.injective ((hMainAt w).trans hw)⟩
  · rw [← hN, ← hK₂]
    apply SetLike.ext
    intro x
    constructor
    · intro hx
      obtain ⟨w, rfl⟩ := F.surjective x
      refine ⟨w, ?_, rfl⟩
      change M₂ w = 1
      rw [← hMainAt w, show M₁ (F w) = 1 from hx, map_one]
    · rintro ⟨w, hw, rfl⟩
      change M₁ (F w) = 1
      apply C₀.injective
      rw [hMainAt, map_one]
      exact hw

/-- The group of a disk attachment with path-connected sphere
is isomorphic to the lower fundamental group modulo the
attaching relations. -/
theorem diskAttachment_fundamentalGroup_quotient_of_boundary
    {R : ℝ} (hR : 0 < R)
    (L : Set M) (hClosed : IsClosed L) (hPath : IsPathConnected L)
    (e : C(closedBall (0 : E) R, M)) (hE : IsClosedEmbedding e)
    (hL : ∀ v : closedBall (0 : E) R, e v ∈ L ↔ v.val ∈ sphere 0 R)
    (hSphere : IsPathConnected (sphere (0 : E) R)) (s : sphere (0 : E) R) :
    let W := diskAttachmentCarrier L e
    let a := diskAttachmentBoundaryMap L e hL
    let N := Subgroup.normalClosure (range (FundamentalGroup.map a s))
    ∃ o : W, Nonempty ((FundamentalGroup L (a s) ⧸ N) ≃* FundamentalGroup W o) := by
  let W := diskAttachmentCarrier L e
  let a := diskAttachmentBoundaryMap L e hL
  let i : C(L, W) := ⟨fun z => ⟨z.val, Or.inl z.property⟩, continuous_subtype_val.subtype_mk _⟩
  obtain ⟨hS, hK⟩ := diskAttachment_fundamentalGroup_inclusion_of_boundary hR L hClosed hPath e hE hL hSphere s
  exact ⟨i (a s), ⟨QuotientGroup.liftEquiv _ hS hK.symm⟩⟩

end

end Uniruledness.AbelianCover
