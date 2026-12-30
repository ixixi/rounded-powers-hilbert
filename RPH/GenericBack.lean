module

public import RPH.GenericLaurent

@[expose] public section


/-! Reconstructing all coordinates from the projection and the free variables. -/
noncomputable section
open NumberField Filter Module RPH.Projection RPH.Parameters RPH.Laurent
open RPH.GenericGerms RPH.GenericBounds RPH.GenericObservations RPH.GenericLaurent
open scoped Classical
namespace RPH.GenericBack
variable {k p l c s : ℕ} {K E R D : Type} [Field K] [NumberField K] [Field E] [CommRing R] [CommRing D]
    {W : Submodule K (Fin k → K)}

def undo (P : Split W p l) : ((Fin p → K) × (Fin l → K)) ≃ₗ[K] (Fin k → K) :=
  (LinearEquiv.ofBijective _ P.pair).symm

def recover (P : Split W p l) (φ : K →+* R) (Y : Fin p → R) (Z : Fin l → R)
    (i : Fin k) : R :=
  (∑ j, φ (undo P (Pi.single j 1,0) i) * Y j) +
    ∑ j, φ (undo P (0,Pi.single j 1) i) * Z j

theorem map_recover (P : Split W p l) (φ : K →+* R) (ψ : R →+* D)
    (Y : Fin p → R) (Z : Fin l → R) (i : Fin k) :
    ψ (recover P φ Y Z i) = recover P (ψ.comp φ) (ψ ∘ Y) (ψ ∘ Z) i := by
  simp [recover]

theorem recover_apply (P : Split W p l) (φ : K →+* R) (x : Fin k → K) (i : Fin k) :
    recover P φ (φ ∘ P.π x) (φ ∘ x ∘ P.pick) i = φ (x i) := by
  let y := P.π x
  let z := x ∘ P.pick
  have h : undo P (y,z) = x := LinearEquiv.symm_apply_apply _ x
  have hy : ∑ j, y j • ((Pi.single j 1,0) : (Fin p → K) × (Fin l → K)) = (y,0) := by
    simpa only [map_sum,map_smul,LinearMap.inl_apply] using
      congrArg (LinearMap.inl K (Fin p → K) (Fin l → K)) (sum_std y)
  have hz : ∑ j, z j • ((0,Pi.single j 1) : (Fin p → K) × (Fin l → K)) = (0,z) := by
    simpa only [map_sum,map_smul,LinearMap.inr_apply] using
      congrArg (LinearMap.inr K (Fin p → K) (Fin l → K)) (sum_std z)
  have e : (y,z) = (∑ j, y j • ((Pi.single j 1,0) : (Fin p → K) × (Fin l → K))) +
      ∑ j, z j • ((0,Pi.single j 1) : (Fin p → K) × (Fin l → K)) := by rw [hy,hz];simp
  rw [e,map_add,map_sum,map_sum] at h
  have he := congrArg φ (congrFun h i)
  simp only [map_smul,Pi.add_apply,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,map_add,
    map_sum,map_mul] at he
  simpa only [recover,y,z,Function.comp_apply,mul_comm] using he

variable {a : ℕ → Fin k → ℝ} (f : LocalFrame a K)

def projected (P : Split (f.W c) p l) (ρ : K →+* E) (j : Fin p) : RingOf E f.s l :=
  ∑ u ∈ f.support, algebraMap E _ (ρ (f.projected P.π c u j)) * torusMon E l u

def coordinates (P : Split (f.W c) p l) (ρ : K →+* E) (b : Fin p → E) :
    Fin k → RingOf E f.s l :=
  recover P ((algebraMap E _).comp ρ)
    (fun j => projected f P ρ j + algebraMap E _ (b j)) (affineMon E f.s)

def substitution (P : Split (f.W c) p l) (ρ : K →+* E) (b : Fin p → E) :
    Params k E →+* RingOf E f.s l :=
  MvPolynomial.eval₂Hom (algebraMap E _) (coordinates f P ρ b)

def constG (K : Type) [Field K] : K →+* Sequences K :=
  (emit K).comp (Pi.constRingHom ℕ K)

theorem observe_projected (P : Split (f.W c) p l) (ρ : K →+* E)
    (φ : E →+* Sequences K) (hφ : ∀ a, φ (ρ a) = emit K (fun _ => a))
    (z : ℕ → Fin k → ℤ) (m : ℕ → ℕ) (i : Fin p) :
    observe f φ P z m (projected f P ρ i) =
      emit K (fun n => f.projectedValue P.π c (m n) i) := by
  simp only [observe,projected,map_sum,map_mul,eval_constant,eval_torus,hφ,tG]
  simp only [← map_mul,← map_sum]
  congr 1
  funext n
  simp [atT,LocalFrame.projectedValue,Finset.sum_apply,mul_comm]

theorem observe_coordinates (P : Split (f.W c) p l) (ρ : K →+* E)
    (φ : E →+* Sequences K) (hφ : ∀ a, φ (ρ a) = emit K (fun _ => a))
    (z : ℕ → Fin k → ℤ) (m : ℕ → ℕ) (b : Fin p → E)
    (hb : ∀ j, φ (b j) = emit K (fun n => f.shift P.π c z (m n) j)) (i : Fin k) :
    observe f φ P z m (coordinates f P ρ b i) =
      emit K (fun n => (z (f.M*m n+c) i : K)) := by
  let ψ := observe f φ P z m
  let y (n : ℕ) (j : Fin k) := (z (f.M*m n+c) j : K)
  have hsc (a : E) : ψ (algebraMap E _ a) = φ a := eval_constant _ _ _ _ _ _
  have hm : ψ.comp ((algebraMap E _).comp ρ) = constG K := by
    ext a
    simp only [RingHom.comp_apply,hsc,hφ]
    rfl
  have hy (j : Fin p) :
      ψ (projected f P ρ j + algebraMap E _ (b j)) = emit K (fun n => P.π (y n) j) := by
    rw [map_add,hsc,hb,observe_projected f P ρ φ hφ z m j,← map_add]
    congr 1
    funext n
    simp [LocalFrame.shift,y]
  have hz (j : Fin l) :
      ψ (affineMon E f.s j) = emit K (fun n => y n (P.pick j)) := eval_affine _ _ _ _ _ _
  unfold ψ at hy hz
  rw [coordinates,map_recover,hm]
  simp only [recover,Function.comp_apply,hy,hz,constG,RingHom.comp_apply,← map_mul,← map_sum,← map_add]
  congr 1
  funext n
  simpa only [recover,Function.comp_apply,RingHom.id_apply,Pi.constRingHom_apply,Function.const_apply,Pi.mul_apply,
    Pi.add_apply,Finset.sum_apply,y] using recover_apply P (RingHom.id K) (y n) i

end RPH.GenericBack

