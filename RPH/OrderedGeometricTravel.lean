module

public import RPH.OrderedGeometricEtale
public import RPH.OrderedGeometricConnect
public import RPH.OrderedPathBetween

@[expose] public section


/-! Restrict the coefficient paths to the localized residual base.
The coefficient embedded in the complex numbers may itself move under
the change of fields, but stays constant along the entire path. -/
noncomputable section
open Polynomial
open scoped unitInterval
namespace RPH.Ordered.Geometric
open Family
variable {D : Type} [CommRing D] {K : Type} [Field K] [Algebra ℂ K]
  {s d N m : ℕ} {φ : D →+* ℂ} {i : Params (s+1) ℂ →+* D} {hd : d ≤ s+1}
  {G : Rule D m} {F : Rule (Params (s+1) ℂ) m}

def point (p : Params (s+1) ℂ →+* ℂ) (w : Fin (s+1) → ℂ) :=
  MvPolynomial.eval₂Hom (p.comp MvPolynomial.C) w

theorem travel {P : (Params (s+1) ℂ)[X]} {b : Bool}
    (hd' : d ≤ s) (ha : Allows hd (avoid b P) i φ) (hm : P.Monic)
    (hf : ∀ (ψ : D →+* ℂ) z, G ψ z ↔ F (ψ.comp i) z)
    (v : Fin (s+1) → ℂ) (hv : (φ.comp i) ∘ MvPolynomial.X = v)
    (ht : ∀ a z, F (φ.comp i) a → F (φ.comp i) z →
      ∃ (w : I → Fin (s+1) → ℂ) (y : I → Fin m → ℂ),
      (∀ j, Continuous fun u => w u j) ∧ (∀ j, Continuous fun u => y u j) ∧
      w 0 = v ∧ w 1 = v ∧ y 0 = a ∧ y 1 = z ∧
      (∀ u, w u ∘ Fin.castSucc = v ∘ Fin.castSucc) ∧
      ∀ u, Allowed b (P.map (point (φ.comp i) (w u))) ∧ F (point (φ.comp i) (w u)) (y u)) :
    Traverses G φ := by
  intro a z h1 h2
  obtain ⟨w,y,hw,hy,h0,h1,hy0,hy1,hp,hq⟩ := ht a z ((hf φ _).mp h1) ((hf φ _).mp h2)
  subst v
  obtain ⟨ψ,hψ,hψ0,hψ1,hx,hc⟩ := lift_path hd' ha w hw h0 h1 hp
    (fun u => ((avoid_iff b hm _).mpr (hq u).1).ne_zero)
  refine ⟨ψ,y,hψ,hy,hψ0,hψ1,hy0,hy1,fun u => (hf _ _).mpr ?_⟩
  have he : (ψ u).comp i = point (φ.comp i) (w u) := by
    apply MvPolynomial.ringHom_ext
    · intro c
      rw [point,MvPolynomial.eval₂Hom_C]
      exact hc u c
    intro j
    rw [point,MvPolynomial.eval₂Hom_X']
    exact hx u j
  rw [he]
  exact (hq u).2

theorem ordinary_travel (hd' : d ≤ s) (b : Bool) (hs : 2 ≤ s+1) (hn : 0 < N)
    (ha : Allows hd (avoid b (ordinary (s+1))) i φ)
    (v : Fin (s+1) → K) (hi : AlgebraicIndependent ℂ v) (e : K ≃+* ℂ)
    (hv : (φ.comp i) ∘ MvPolynomial.X = e ∘ v) :
    Traverses (regularRule b ((ordinary (s+1)).map i) (s+1) N) φ := by
  apply travel (F := regularRule b (ordinary (s+1)) (s+1) N) hd' ha
    (Joint.shape (Nat.succ_pos s) _).1 (regular_map b N) (e ∘ v) hv
  intro a z h1 h2
  have hp : (ordinary (s+1)).map (φ.comp i) = Groups.monicFamily (e ∘ v) := by
    rw [ordinary_image,hv]
  have hq (w : Fin (s+1) → ℂ) :
      (ordinary (s+1)).map (point (φ.comp i) w) = Groups.monicFamily w := by
    rw [ordinary_image]; congr 1
    exact funext fun j => MvPolynomial.eval₂Hom_X' _ _ j
  cases b
  · obtain ⟨w,y,hw,hy,h0,h1',hy0,hy1,hpre,H⟩ := free_between hs hn v hi e a z
      (hp.symm.trans h1) (hp.symm.trans h2)
    refine ⟨w,y,hw,hy,h0,h1',hy0,hy1,hpre,fun u => ?_⟩
    obtain ⟨hsep,hz,_,he⟩ := H u
    rw [hq]
    exact ⟨⟨hsep,isUnit_iff_ne_zero.mpr hz⟩,(hq _).trans he⟩
  obtain ⟨ha,ha'⟩ := (pair_iff _ _).mp (show Pair _ _ N _ a from h1)
  obtain ⟨hz,hz'⟩ := (pair_iff _ _).mp (show Pair _ _ N _ z from h2)
  obtain ⟨w,y,hw,hy,h0,h1',hy0,hy1,hpre,H⟩ := pair_between hs hn v hi e a z
    (fun j h => ha j (by rw [h,zero_pow hn.ne'])) (fun j h => hz j (by rw [h,zero_pow hn.ne']))
    (hp.symm.trans ha') (hp.symm.trans hz')
  refine ⟨w,y,hw,hy,h0,h1',hy0,hy1,hpre,fun u => ?_⟩
  obtain ⟨hsep,hplus,hminus,hne,he⟩ := H u
  rw [hq]
  exact ⟨⟨hsep,isUnit_iff_ne_zero.mpr hplus,isUnit_iff_ne_zero.mpr hminus⟩,
    (pair_iff _ _).mpr ⟨fun j => pow_ne_zero N (hne j),(hq _).trans he⟩⟩

end RPH.Ordered.Geometric
