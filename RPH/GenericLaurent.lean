module

public import RPH.GenericApplications

@[expose] public section


/-! Evaluation on the same Laurent ring used for the weight and divisor arguments. -/
noncomputable section
open NumberField Height Filter Module RPH.Projection RPH.Moving RPH.Parameters
open RPH.GenericBox RPH.GenericTranslation RPH.GenericGerms RPH.GenericBounds
open RPH.GenericObservations RPH.GenericApplications RPH.Laurent
open scoped Classical
namespace RPH.GenericLaurent
variable {k p l c s : ℕ} {K E R ι : Type} [Field K] [Field E] [CommRing R]

def character (t : (Fin s → ℤ) → R) (z : Fin l → R) (h0 : t 0 = 1)
    (ht : ∀ a b, t (a + b) = t a * t b) : Multiplicative (Exponent s l) →* R where
  toFun i := mon t z i.toAdd
  map_one' := by
    change t 0 * powProduct z 0 = 1
    simp [h0,powProduct]
  map_mul' i j := by
    let u : Index s l := i.toAdd
    let v : Index s l := j.toAdd
    change t (u.1+v.1) * powProduct z (u.2+v.2) = mon t z u * mon t z v
    simp only [mon,ht,powProduct,Pi.add_apply,pow_add,Finset.prod_mul_distrib]
    ring

def evalRing (φ : E →+* R) (t : (Fin s → ℤ) → R) (z : Fin l → R) (h0 : t 0 = 1)
    (ht : ∀ a b, t (a+b) = t a * t b) : RingOf E s l →+* R :=
  AddMonoidAlgebra.liftNCRingHom φ (character t z h0 ht) (fun _ _ => Commute.all _ _)

theorem evaluate (φ : E →+* R) (t : (Fin s → ℤ) → R) (z : Fin l → R)
    (h0 : t 0 = 1) (ht : ∀ a b, t (a+b) = t a * t b) (F : RingOf E s l) :
    evalRing φ t z h0 ht F =
      ∑ i ∈ F.coeff.support, φ (F.coeff i) * mon t z i := rfl

theorem eval_single (φ : E →+* R) (t : (Fin s → ℤ) → R) (z : Fin l → R)
    (h0 : t 0 = 1) (ht : ∀ a b, t (a+b) = t a * t b)
    (i : Exponent s l) (e : E) :
    evalRing φ t z h0 ht (AddMonoidAlgebra.single i e) = φ e * mon t z i := by
  exact AddMonoidAlgebra.liftNCRingHom_single φ (character t z h0 ht) (fun _ _ => Commute.all _ _) i e

theorem eval_constant (φ : E →+* R) (t : (Fin s → ℤ) → R) (z : Fin l → R)
    (h0 : t 0 = 1) (ht : ∀ a b, t (a+b) = t a * t b) (e : E) :
    evalRing φ t z h0 ht (algebraMap E _ e) = φ e := by
  change evalRing φ t z h0 ht (AddMonoidAlgebra.single 0 e) = _
  rw [eval_single]
  change φ e * (t 0 * powProduct z 0) = _
  simp [h0,powProduct]

def torusMon (E : Type) [Field E] (l : ℕ) (u : Fin s → ℤ) : RingOf E s l :=
  AddMonoidAlgebra.single (exponent u 0) 1

def affineMon (E : Type) [Field E] (s : ℕ) (i : Fin l) : RingOf E s l :=
  AddMonoidAlgebra.single (exponent 0 (Pi.single i 1)) 1

theorem eval_torus (φ : E →+* R) (t : (Fin s → ℤ) → R) (z : Fin l → R)
    (h0 : t 0 = 1) (ht : ∀ a b, t (a+b) = t a * t b) (u : Fin s → ℤ) :
    evalRing φ t z h0 ht (torusMon E l u) = t u := by
  rw [torusMon,eval_single,map_one,one_mul]
  change t u * powProduct z 0 = _
  simp [powProduct]

theorem eval_affine (φ : E →+* R) (t : (Fin s → ℤ) → R) (z : Fin l → R)
    (h0 : t 0 = 1) (ht : ∀ a b, t (a+b) = t a * t b) (j : Fin l) :
    evalRing φ t z h0 ht (affineMon E s j) = z j := by
  rw [affineMon,eval_single,map_one,one_mul]
  change t 0 * powProduct z (Pi.single j 1) = _
  rw [h0,one_mul,powProduct,Finset.prod_eq_single j]
  · simp
  · intro i _ hi; simp [hi]
  · simp

variable [NumberField K] {a : ℕ → Fin k → ℝ} (f : LocalFrame a K)

theorem tG_one (m : ℕ → ℕ) : tG f m 0 = 1 := by
  simp [tG,atT,LocalFrame.value]; rfl

def observe (φ : E →+* Sequences K) (P : Split (f.W c) p l)
    (z : ℕ → Fin k → ℤ) (m : ℕ → ℕ) : RingOf E f.s l →+* Sequences K :=
  evalRing φ (tG f m) (zG f P z m) (tG_one f m) (tG_mul f m)

theorem observed_units (P : Split (f.W c) p l) (z : ℕ → Fin k → ℤ)
    (m : ℕ → ℕ) (x : ℕ → ι → K) (h : GenericRows f P z m x) :
    ∃ hx : Generic x,
      let _ := prime x hx
      let A := FractionRing (MvPolynomial ι K ⧸ equations x)
      ∃ φ : A →+* Sequences K,
        (∀ Q : MvPolynomial ι K, φ (algebraMap _ _ (Ideal.Quotient.mk (equations x) Q)) = ev x Q) ∧
        ∀ F : RingOf A f.s l, F ≠ 0 → IsUnit (observe f φ P z m F) := by
  obtain ⟨hx,φ,hφ,hn⟩ := h
  refine ⟨hx,?_⟩
  intro _ _
  refine ⟨φ,hφ,fun F hF => ?_⟩
  obtain ⟨G,hG⟩ := lift_exists K
  let y := fun i => G (φ (F.coeff i))
  have h' := hn F hF y (fun i _ => (hG _).symm)
  let u := fun n => ∑ i ∈ F.coeff.support, y i n * mon (atT f (m n)) (atZ f P z (m n)) i
  suffices observe f φ P z m F = emit K u by rw [this]; exact unit_of_nonzero h'
  rw [observe,evaluate]
  have he (i : Exponent f.s l) : φ (F.coeff i) * mon (tG f m) (zG f P z m) i =
      emit K (fun n => y i n * mon (atT f (m n)) (atZ f P z (m n)) i) := by
    rw [← show emit K (y i) = φ (F.coeff i) from hG _]
    have hm := emit_mon (fun n => atT f (m n)) (fun n => atZ f P z (m n)) i
    rw [show mon (tG f m) (zG f P z m) i = _ from hm,← map_mul]
    rfl
  simp only [he,← map_sum]
  congr 1
  funext n
  simp [u,Finset.sum_apply]

end RPH.GenericLaurent

