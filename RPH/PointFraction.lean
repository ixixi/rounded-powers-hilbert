module

public import RPH.PointImage
public import RPH.SplitPower
public import RPH.RegularRecovered

@[expose] public section


/-! The iterated field of rational functions is the fraction field
of the Laurent chart with all affine coordinates present. -/
noncomputable section
open RPH.Constants RPH.Series RPH.Laurent RPH.Splitting RPH.GenericLaurent
namespace RPH.Pointwise
variable {K L : Type} [Field K] [Field L] {s l : ℕ}

theorem variable_test (j : K →+* L) (S : Subfield L) (φ : Functions s K →+* L)
    (hφ : ∀ a, φ (algebraMap K _ a) = j a)
    (hc : ∀ a, j a ∈ S) (hx : ∀ i, φ (pol (MvPolynomial.X i)) ∈ S) :
    ∀ a, φ a ∈ S := by
  have hp (p : Params s K) : φ (pol p) ∈ S := by
    induction p using MvPolynomial.induction_on with
    | C a => rw [show pol (MvPolynomial.C a) = algebraMap K (Functions s K) a from rfl,hφ]; exact hc a
    | add p q h₁ h₂ => unfold pol at *; rw [map_add,map_add]; exact S.add_mem h₁ h₂
    | mul_X p i h => unfold pol at *; rw [map_mul,map_mul]; exact S.mul_mem h (hx _)
  intro a
  obtain ⟨p,q,_,rfl⟩ := IsFractionRing.div_surjective (Params s K) a
  rw [map_div₀]
  exact S.div_mem (hp _) (hp _)

theorem chart_field (F : Type) [Field F] (s l : ℕ) :
    let _ := (Splitting.generic F s l).toAlgebra
    IsFractionRing (RingOf F s l) (Ambient F s l) := by
  let T := RingOf F s l
  let B := Functions l F
  let A := Ambient F s l
  let g := Splitting.generic F s l
  let _ := g.toAlgebra
  let φ : FractionRing T →+* A := IsFractionRing.lift (generic_injective F s l)
  have hp (x : T) : φ (algebraMap T _ x) = g x := IsFractionRing.lift_algebraMap _ _
  have hi (x : T) : g x ∈ φ.fieldRange := ⟨_,hp x⟩
  have hc : ∀ a, algebraMap B A a ∈ φ.fieldRange := by
    apply variable_test ((algebraMap B A).comp (algebraMap F B)) _ _ (fun _ => rfl)
    · intro a
      simpa only [g,T,Splitting.generic,eval_constant] using hi (algebraMap F T a)
    intro i
    simpa only [g,Splitting.generic,eval_affine,Function.comp_apply,GenericCoordinate.free]
      using hi (affineMon F s i)
  have ha : ∀ x : A, x ∈ φ.fieldRange := by
    apply variable_test (algebraMap B A) φ.fieldRange (RingHom.id A) (fun _ => rfl) hc
    intro i
    have he := hi (torusMon F l (Pi.single i 1))
    rw [show g = Splitting.generic F s l from rfl,Splitting.generic,eval_torus,torus,
      Finset.prod_eq_single i] at he
    · simpa only [Pi.single_eq_same,zpow_one,RingHom.id_apply] using! he
    · intro j _ h; simp [h]
    · simp
  have : FaithfulSMul T A :=
    (faithfulSMul_iff_algebraMap_injective _ _).mpr (generic_injective F s l)
  apply IsFractionRing.of_field
  intro x
  obtain ⟨a,rfl⟩ := ha x
  obtain ⟨p,q,_,rfl⟩ := IsFractionRing.div_surjective T a
  exact ⟨p,q,by rw [map_div₀,hp,hp];rfl⟩

end RPH.Pointwise
