module

public import RPH.GenericObservations

@[expose] public section


/-! Independence over a field of moving coefficients, first on a stable subsequence. -/
noncomputable section
open NumberField Height Filter Module RPH.Projection RPH.Moving RPH.Parameters
open RPH.GenericWeights RPH.GenericBox RPH.GenericTranslation RPH.GenericJet
open RPH.GenericGerms RPH.GenericBounds RPH.GenericBasis RPH.GenericPositive
open RPH.GenericObservations
open scoped Classical Topology
namespace RPH.GenericIndependence
variable {k l p c d s : ℕ} {L B : ℤ} {K E A : Type} [Field K] [Field E]
    [NumberField K] {a : ℕ → Fin k → ℝ} (f : LocalFrame a K) {m : ℕ → ℕ}
    {S : Finset (FinitePlace K)}

def SmallMap (m : ℕ → ℕ) (φ : E →+* Sequences K) : Prop :=
  ∀ b y, φ b = emit K y → Sublinear m (fun n => logHeight₁ (y n))

theorem torus_independent (st : FixedST K) (hm : StrictMono m)
    (φ : E →+* Sequences K) (hs : SmallMap m φ) :
    let _ := φ.toAlgebra
    LinearIndependent E (tG f m) := by
  intro _
  obtain ⟨G,hG⟩ := lift_exists K
  rw [linearIndependent_iff']
  intro s g h i hi
  by_contra hn
  let T := s.filter fun u => g u ≠ 0
  let y := fun u => G (φ (g u))
  have he (u) : emit K (y u) = φ (g u) := hG _
  have hp (u) (hu : u ∈ T) : ∀ᶠ n in atTop, y u n ≠ 0 := by
    apply unit_nonzero
    rw [he]
    exact (isUnit_iff_ne_zero.mpr (Finset.mem_filter.mp hu).2).map φ
  have hh (u) (_ : u ∈ T) := hs (g u) (y u) (he u).symm
  have hneq := GenericTorus.sum_nonzero f st hm.tendsto_atTop T
    ⟨i,Finset.mem_filter.mpr ⟨hi,hn⟩⟩ y hp hh
  have hz : ∑ u ∈ T, g u • tG f m u = 0 := by
    rw [← h]
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro u hu h'
    have hu' : g u = 0 := Classical.byContradiction fun hn => h' (Finset.mem_filter.mpr ⟨hu,hn⟩)
    rw [hu',zero_smul]
  have hsum : emit K (∑ u ∈ T, y u * (fun n => f.value u ^ m n)) = emit K 0 := by
    simp only [map_sum,map_mul,he,map_zero]
    exact hz
  obtain ⟨n,h₁,h₂⟩ := (hneq.and (emit_eq.mp hsum)).exists
  exact h₁ (by simpa only [Finset.sum_apply,Pi.mul_apply,Pi.zero_apply] using h₂)

theorem size_zero {I : Fin l → ℕ} (h : size I = 0) : I = 0 := by
  funext i
  exact Nat.eq_zero_of_le_zero ((Finset.single_le_sum (f := I) (fun _ _ => Nat.zero_le _)
    (Finset.mem_univ i)).trans_eq h)

theorem zero_layer (st : FixedST K) (hm : StrictMono m)
    (φ : E →+* Sequences K) (hs : SmallMap m φ) (z : Fin l → Sequences K) :
    let _ := φ.toAlgebra
    LinearIndepOn E (mon (tG f m) z) {i | size i.2 = 0} := by
  intro _
  let A := {i : Index f.s l | size i.2 = 0}
  let r : ↥A → Fin f.s → ℤ := fun i => i.val.1
  have hr : Function.Injective r := by
    intro i j e
    exact Subtype.ext (Prod.ext e ((size_zero i.property).trans (size_zero j.property).symm))
  have ht : (fun i : ↥A => mon (tG f m) z i.val) = tG f m ∘ r := by
    funext i
    simp [mon,powProduct,size_zero i.property,r]
  change LinearIndependent E (fun i : ↥A => mon (tG f m) z i.val)
  rw [ht]
  exact (torus_independent f st hm φ hs).comp r hr

variable [CharZero E] [Algebra K E]

omit [CharZero E] in
theorem box_moving [Fintype A]
    (st : FixedST K) (φ : E →+* Sequences K)
    (hφ : ∀ a : K, φ (algebraMap K E a) = emit K (fun _ => a))
    (G : Sequences K →ₗ[K] (ℕ → K)) (hG : ∀ x, emit K (G x) = x)
    (P : Split (f.W c) p l) (z : ℕ → Fin k → ℤ) (hm : StrictMono m)
    (he : Sublinear (fun n => f.M*m n+c)
      (fun n => logErrorAt a (f.M*m n+c) (z (f.M*m n+c))))
    (hs : SmallMap m φ) (i : A → Index f.s l)
    (hS : ∀ w ∉ S, ∀ j, w.val (f.value (i j).1) = 1) :
    let _ := φ.toAlgebra
    let X := mon (tG f m) (zG f P z m)
    (∀ w ∈ Submodule.span E (Set.range X), w ≠ 0 → IsUnit w) →
    ∀ (Q : Selection E (fun j => size (i j).2) (imageRow E (X ∘ i)) d),
    MovingLower E (fun (w : Moving.Place S) (u : Submodule.span E (Set.range (X ∘ i))) n =>
      localLog w (G u.val n) / (m n:ℝ)) ↥Q.kept := by
  intro _ X hu Q
  cases isEmpty_or_nonempty ↥Q.kept with
  | inl h =>
    intro rows _ ε hε
    exact Eventually.of_forall fun _ => by simp [hε.le]
  | inr h =>
    let U := Submodule.span E (Set.range (X ∘ i))
    have hU : U ≤ Submodule.span E (Set.range X) := Submodule.span_mono
      (by rintro _ ⟨j,rfl⟩; exact ⟨i j,rfl⟩)
    have hq (b : E) := hs b _ (hG _).symm
    let r : ↥Q.kept → Index f.s l := fun j => i j.val
    obtain ⟨C,hC,hb⟩ := observed_growth f G hG P z hm he r
    apply stable_moving st φ hφ G hG S hm.tendsto_atTop hq U
      (fun x hx => hu x (hU hx)) _ Q.basis _ C hC
    · simpa only [Q.row,imageRow,Function.comp_apply,X,r] using hb
    · simpa only [Q.row,imageRow,Function.comp_apply,X,r] using
        observed_outside f G hG P z m r (S := S) (fun w hw j => hS w hw j.val)

theorem stable_independent (st : FixedST K) (φ : E →+* Sequences K)
    (hφ : ∀ a : K, φ (algebraMap K E a) = emit K (fun _ => a))
    (P : Split (f.W c) p l) (z : ℕ → Fin k → ℤ) (hm : StrictMono m)
    (he : Sublinear (fun n => f.M*m n+c)
      (fun n => logErrorAt a (f.M*m n+c) (z (f.M*m n+c))))
    (hs : SmallMap m φ) :
    let _ := φ.toAlgebra
    let X := mon (tG f m) (zG f P z m)
    (∀ w ∈ Submodule.span E (Set.range X), w ≠ 0 → IsUnit w) →
    LinearIndependent E X := by
  intro _ X hu
  by_contra hn
  obtain ⟨G,hG⟩ := lift_exists K
  obtain ⟨d,L,B,hd,hL,_,hT,⟨Q⟩⟩ := select_box X f.support hn (zero_layer f st hm φ hs _)
  let A := Cell f.s l d L B
  let : Fintype A := (GenericBox.finite f.s l d L B (by omega)).fintype
  let r : A → Index f.s l := Subtype.val
  obtain ⟨S,hs',hx⟩ := places f (fun i : A => (r i).1)
  obtain ⟨y,hy⟩ := GenericImage.shifted_rows (E := E) (B := B) (d := d)
    f P S (tG f m) (zG f P z m) (tG_mul f m) hT
  have hl := box_moving (d := d) f st φ hφ G hG P z hm he hs r hx hu Q
  apply impossible f P (fun i : A => (r i).1) (fun i => (r i).2)
    (fun i j h => Subtype.ext h) hd _ Q (supply hT) hs' hx y
    (fun w v hv => (hy w v hv).1) _ hl
  intro ε hε
  refine eventually_all.mpr fun w => eventually_all.mpr fun i => ?_
  obtain ⟨v,hv⟩ := represents_all f w
  simp only [(hy w v hv).2 i,original]
  exact observed_upper f st φ hφ G hG P z hm he w v hv (r i) hε

end RPH.GenericIndependence

