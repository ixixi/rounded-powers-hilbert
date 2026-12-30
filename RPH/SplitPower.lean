module

public import RPH.LaurentNormal
public import RPH.RegularCoordinates
public import RPH.GenericCoordinate
public import RPH.Powers

@[expose] public section


/-! The character substitution on the Laurent ring and its embedding
in the iterated rational function field used by the root argument. -/
noncomputable section
open scoped Classical
open RPH.Series RPH.GenericLaurent RPH.Constants RPH.Laurent AddMonoidAlgebra
namespace RPH.Splitting
variable {E F K : Type} [Field E] [Field F] [Field K] {s l n : ℕ}

def scale (s l n : ℕ) : Exponent s l →+ Exponent s l where
  toFun v := exponent (n • ofLex (ofLex v).1) (ofLex (ofLex v).2)
  map_zero' := by simp [exponent]
  map_add' v w := by simp [exponent,smul_add]; rfl

theorem scale_injective (s l : ℕ) (hn : 0 < n) : Function.Injective (scale s l n) := by
  intro u v h
  apply ofLex.injective
  apply Prod.ext
  · apply ofLex.injective
    funext i
    have hi := congrArg (fun x : Exponent s l => ofLex (ofLex x).1 i) h
    change (n • ofLex (ofLex u).1) i = (n • ofLex (ofLex v).1) i at hi
    simp only [Pi.smul_apply,nsmul_eq_mul] at hi
    exact mul_left_cancel₀ (by exact_mod_cast hn.ne') hi
  exact (show (ofLex (scale s l n u)).2 = (ofLex (scale s l n v)).2 from congrArg (fun x : Exponent s l => (ofLex x).2) h)

def scalar (s l : ℕ) (j : E →+* F) : RingOf E s l →+* RingOf F s l :=
  mapRingHom (Exponent s l) j

theorem scalar_injective (s l : ℕ) (j : E →+* F) : Function.Injective (scalar s l j) := by
  intro p q h
  apply AddMonoidAlgebra.ext
  ext m
  apply j.injective
  simpa only [scalar,coeff_mapRingHom] using congrArg (fun x : RingOf F s l => x.coeff m) h

def raise (F : Type) [Field F] (s l n : ℕ) : RingOf F s l →+* RingOf F s l :=
  mapDomainRingHom F (scale s l n)

def power (s l : ℕ) (j : E →+* F) (n : ℕ) : RingOf E s l →+* RingOf F s l :=
  (raise F s l n).comp (scalar s l j)

theorem power_injective (s l : ℕ) (j : E →+* F) (hn : 0 < n) :
    Function.Injective (power s l j n) :=
  (mapDomain_injective (R := F) (scale_injective s l hn)).comp (scalar_injective s l j)

theorem scalar_power (j : E →+* F) (k : F →+* K) (s l n : ℕ) :
    (scalar s l k).comp (power s l j n) = power s l (k.comp j) n := by
  rw [power,power,scalar,scalar,scalar,raise,raise,← RingHom.comp_assoc,
    mapRingHom_comp_mapDomainRingHom,RingHom.comp_assoc,← mapRingHom_comp]

theorem power_single (j : E →+* F) (n : ℕ) (v : Exponent s l) (x : E) :
    power s l j n (single v x) = single (scale s l n v) (j x) := by
  change mapDomain _ (mapRingHom _ _ (single v x)) = _
  rw [mapRingHom_single,mapDomain_single]

theorem power_scalar (j : E →+* F) (s l n : ℕ) (x : E) :
    power s l j n (algebraMap E _ x) = algebraMap F _ (j x) := by
  change power s l j n (single 0 x) = single 0 (j x)
  rw [power_single,map_zero]

theorem power_torus (j : E →+* F) (l n : ℕ) (u : Fin s → ℤ) :
    power s l j n (torusMon E l u) = torusMon F l (n • u) := by
  rw [torusMon,power_single,map_one]; rfl

theorem power_affine (j : E →+* F) (s n : ℕ) (i : Fin l) :
    power s l j n (affineMon E s i) = affineMon F s i := by
  rw [affineMon,power_single,map_one]
  change single (exponent (n • (0 : Fin s → ℤ)) (Pi.single i 1)) (1 : F) = _
  rw [smul_zero]; rfl

def torus (F : Type) [Field F] (l : ℕ) (u : Fin s → ℤ) : Ambient F s l :=
  ∏ i, pol (MvPolynomial.X i) ^ u i

theorem torus_one (F : Type) [Field F] (s l : ℕ) : torus F l (0 : Fin s → ℤ) = 1 := by
  simp [torus]

theorem torus_mul (F : Type) [Field F] (l : ℕ) (u v : Fin s → ℤ) :
    torus F l (u+v) = torus F l u * torus F l v := by
  have h (i : Fin s) : pol (MvPolynomial.X i : Params s (Functions l F)) ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr (MvPolynomial.X_ne_zero _)
  simp only [torus,Pi.add_apply,zpow_add₀ (h _),Finset.prod_mul_distrib]

def generic (F : Type) [Field F] (s l : ℕ) : RingOf F s l →+* Ambient F s l :=
  let B := Functions l F
  let A := Ambient F s l
  evalRing ((algebraMap B A).comp (algebraMap F B)) (torus F l)
    ((algebraMap B A) ∘ GenericCoordinate.free F l) (torus_one F s l) (torus_mul F l)


open LaurentNormal

theorem embed_torus (F : Type) [Field F] (l : ℕ) (i : Fin s) :
    embed F s l (MvPolynomial.X (.inl i)) = torusMon F l (Pi.single i 1) := by
  change mapDomain (shift s l) (single (Finsupp.single (.inl i) 1) (1 : F)) = _
  rw [mapDomain_single,torusMon]
  congr 1
  apply ofLex.injective
  apply Prod.ext <;> apply ofLex.injective <;> funext j
  · change (↑((Finsupp.single (.inl i) 1 : (Fin s ⊕ Fin l) →₀ ℕ) (.inl j)) : ℤ) =
      (Pi.single i 1 : Fin s → ℤ) j
    by_cases h : j = i
    · subst j; simp
    · simp [h]
  · change (Finsupp.single (.inl i) 1 : (Fin s ⊕ Fin l) →₀ ℕ) (.inr j) = 0
    simp

theorem embed_affine (F : Type) [Field F] (s : ℕ) (i : Fin l) :
    embed F s l (MvPolynomial.X (.inr i)) = affineMon F s i := by
  change mapDomain (shift s l) (single (Finsupp.single (.inr i) 1) (1 : F)) = _
  rw [mapDomain_single,affineMon]
  congr 1
  apply ofLex.injective
  apply Prod.ext <;> apply ofLex.injective <;> funext j
  · change (↑((Finsupp.single (.inr i) 1 : (Fin s ⊕ Fin l) →₀ ℕ) (.inl j)) : ℤ) = 0
    simp
  · change (Finsupp.single (.inr i) 1 : (Fin s ⊕ Fin l) →₀ ℕ) (.inr j) =
      (Pi.single i 1 : Fin l → ℕ) j
    by_cases h : j = i
    · subst j; simp
    · simp [h]

theorem generic_injective (F : Type) [Field F] (s l : ℕ) :
    Function.Injective (generic F s l) := by
  let B := Functions l F
  let A := Ambient F s l
  let _ : Algebra F A := ((algebraMap B A).comp (algebraMap F B)).toAlgebra
  let _ := IsScalarTower.of_algebraMap_eq (R := F) (S := B) (A := A) fun _ => rfl
  let X := Sum.elim (GenericCoordinate.free B s) ((algebraMap B A) ∘ GenericCoordinate.free F l)
  have hi : AlgebraicIndependent F X :=
    (GenericCoordinate.free_indep F l).sumElim_comp (GenericCoordinate.free_indep B s)
  have he : (generic F s l).comp (embed F s l) = (MvPolynomial.aeval X :
      Pol F s l →ₐ[F] A).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro x
      change generic F s l (mapDomain (shift s l) (single 0 x)) = MvPolynomial.aeval X (MvPolynomial.C x)
      rw [mapDomain_single,map_zero,MvPolynomial.aeval_C]
      exact eval_constant _ _ _ _ _ _
    · rintro (i|i)
      · change generic F s l (embed F s l _) = MvPolynomial.aeval X (MvPolynomial.X (.inl i))
        rw [embed_torus,generic,eval_torus,MvPolynomial.aeval_X]
        rw [torus,Finset.prod_eq_single i]
        · simp [X,GenericCoordinate.free]; rfl
        · intro j _ h
          simp [h]
        · simp
      · change generic F s l (embed F s l _) = MvPolynomial.aeval X (MvPolynomial.X (.inr i))
        rw [embed_affine,generic,eval_affine,MvPolynomial.aeval_X]; rfl
  apply (injective_iff_map_eq_zero _).mpr
  intro x hx
  obtain ⟨a,b,hb,hx'⟩ := represent x
  have ha : a = 0 := by
    apply algebraicIndependent_iff_injective_aeval.mp hi
    rw [map_zero]
    exact (DFunLike.congr_fun he a).symm.trans (by rw [RingHom.comp_apply,← hx',map_mul,hx,zero_mul])
  rw [ha,map_zero] at hx'
  exact (mul_eq_zero.mp hx').resolve_right hb.ne_zero

def substitution (s l : ℕ) (j : E →+* F) (hn : 0 < n) :
    TorusField E s l →+* Ambient F s l :=
  IsFractionRing.lift (g := (generic F s l).comp (power s l j n))
    ((generic_injective F s l).comp (power_injective s l j hn))

theorem substitution_apply (j : E →+* F) (hn : 0 < n) (x : RingOf E s l) :
    substitution s l j hn (torusIn x) = generic F s l (power s l j n x) :=
  IsFractionRing.lift_algebraMap _ _

theorem powered (s l : ℕ) (j : E →+* F) (hn : 0 < n) :
    Powered j n (substitution s l j hn) := by
  refine ⟨fun x => ?_,fun u => ?_,fun i => ?_⟩
  · rw [substitution_apply,power_scalar,generic,eval_constant]; rfl
  · rw [substitution_apply,power_torus,generic,eval_torus]
    simp only [torus,Pi.smul_apply,nsmul_eq_mul,zpow_mul,zpow_natCast]
  · rw [substitution_apply,power_affine,generic,eval_affine]; rfl

end RPH.Splitting
