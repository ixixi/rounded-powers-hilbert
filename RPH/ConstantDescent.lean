module

public import RPH.ConstantEquations
public import RPH.ConstantRing

@[expose] public section


/-! Relative algebraic closedness of the torus map is detected over
its field of definition. The numerator and the polynomial relation
are descended separately by minimal support. -/
noncomputable section
open scoped Classical
open IntermediateField
namespace RPH.Constants
variable {k d s : ℕ} {K : Type} [Field K] [NumberField K]

def numerators (T : IntermediateField ℂ (Functions s ℂ)) (q : Functions s ℂ) :
    Submodule ℂ (Params s ℂ) where
  carrier := {p | pol p / q ∈ T}
  zero_mem' := by simp [pol]
  add_mem' hp hr := by
    simp only [Set.mem_ofPred_eq, pol, map_add, add_div] at hp hr ⊢
    exact T.add_mem hp hr
  smul_mem' a p hp := by
    simp only [Set.mem_ofPred_eq,pol,MvPolynomial.smul_eq_C_mul,map_mul,mul_div_assoc] at hp ⊢
    exact T.mul_mem (IntermediateField.algebraMap_mem T a) hp

def coeffMap (s : ℕ) : Params s ℂ →ₗ[ℂ] ((Fin s →₀ ℕ) → ℂ) where
  toFun p i := p.coeff i
  map_add' _ _ := by ext; simp
  map_smul' _ _ := by ext; simp

theorem descend_numerator (ι : K →+* ℂ) (Y : Fin d → Functions s K)
    (q : Functions s K)
    {p : Params s ℂ}
    (hp : IsAlgebraic (adjoin ℂ (Set.range fun i => changeField s ι (Y i)))
      (pol p / changeField s ι q))
    (hn : pol p / changeField s ι q ∉ adjoin ℂ (Set.range fun i => changeField s ι (Y i))) :
    ∃ x : Functions s K,
      IsAlgebraic (adjoin ℂ (Set.range fun i => changeField s ι (Y i))) (changeField s ι x) ∧
      changeField s ι x ∉ adjoin ℂ (Set.range fun i => changeField s ι (Y i)) := by
  let Z := fun i => changeField s ι (Y i)
  let T := adjoin ℂ (Set.range Z)
  let U := numerators ((algebraicClosure T (Functions s ℂ)).restrictScalars ℂ) (changeField s ι q)
  let W := numerators T (changeField s ι q)
  have hU (P : Params s ℂ) : P ∈ U ↔ IsAlgebraic T (pol P / changeField s ι q) :=
    mem_algebraicClosure_iff
  have hact (P : Params s ℂ) (hP : P ∈ U) (σ : ℂ ≃+* ℂ) (hσ : ∀ a, σ (ι a) = ι a) :
      ∃ Q ∈ U, ∀ i, coeffMap s Q i = σ (coeffMap s P i) := by
    refine ⟨MvPolynomial.map σ.toRingHom P, (hU _).mpr ?_, fun i => ?_⟩
    · have h := change_algebraic σ.toRingHom Z ((hU P).mp hP)
      rw [show (fun i => changeField s σ.toRingHom (Z i)) = Z from
        funext fun i => stable_after_change hσ (Y i), map_div₀, change_pol,
        stable_after_change hσ] at h
      exact h
    · simp [coeffMap, MvPolynomial.coeff_map]
  obtain ⟨r,hr,hw,hc⟩ := descend_vector ι (coeffMap s) MvPolynomial.support
    (fun _ _ => MvPolynomial.mem_support_iff) (fun _ => MvPolynomial.support_eq_empty.mp)
    U W hact ⟨p,(hU p).mpr hp,hn⟩
  obtain ⟨A, rfl⟩ := unmap ι r hc
  exact ⟨pol A / q, by rw [map_div₀, change_pol]; exact (hU _).mp hr,
    by rw [map_div₀, change_pol]; exact hw⟩

theorem field_descent (ι : K →+* ℂ) (Y : Fin d → Functions s K)
    (hy : AlgebraicIndependent ℂ (fun i => changeField s ι (Y i)))
    (hbad : ¬ RegularMap (fun i => changeField s ι (Y i))) :
    AlgebraicIndependent K Y ∧
      ∃ x : Functions s K, IsAlgebraic (adjoin K (Set.range Y)) x ∧
        x ∉ adjoin K (Set.range Y) := by
  have hy' := change_indep ι hy
  have hb := mt (And.intro hy) hbad
  dsimp only at hb
  push Not at hb
  obtain ⟨x,hx,hn⟩ := hb
  obtain ⟨q,p,hp,hq⟩ := denominator_witness ι Y hy hx hn
  obtain ⟨w,hw,hwn⟩ := descend_numerator ι Y (pol q) hp hq
  refine ⟨hy',w,descend_relation ι hy' ?_,fun h => hwn (change_adjoin ι Y h)⟩
  obtain ⟨F, -, hd, he⟩ := Image.equation hy hw hwn
  exact ⟨F,fun h => by rw [h,Polynomial.natDegree_zero] at hd; omega,he⟩

variable {a : Fin k → ℝ} (f : Frame a K)

theorem descends (π : (Fin k → K) →ₗ[K] (Fin d → K)) (c N : ℕ) :
    Image.Descends f π c N := by
  intro hy hbad
  rw [← map_pullback] at hy hbad
  exact ⟨K, inferInstance, inferInstance, RingHom.id K, field_descent f.incl.toRingHom _ hy hbad⟩

theorem image_thin : f.ImageThin :=
  Image.image_thin f fun c _ _ π _ _ _ N _ => descends f π c N

end RPH.Constants
