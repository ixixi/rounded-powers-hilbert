module

public import RPH.RegularChange
public import Mathlib.RingTheory.Etale.StandardEtale

@[expose] public section


/-! The power pullback of a torus is finite étale when the exponent is
a unit on the base. This includes every characteristic-zero field. -/
noncomputable section
open scoped Classical
open Polynomial
namespace RPH.Kummer
variable {s n : ℕ} {R A : Type} [CommRing R] [CommRing A] [Algebra R A]

theorem one_step (a : R) (ha : IsUnit a) (hn : 0 < n) (hu : IsUnit (n : R)) :
    Algebra.Etale R (AdjoinRoot (X ^ n - C a)) := by
  have he : ∃ p q : R[X], derivative (X ^ n - C a) * p + (X ^ n - C a) * q = 1 := by
    let u := C (↑hu.unit⁻¹ : R)
    let v := C (↑ha.unit⁻¹ : R)
    have h1 : (n : R[X]) * u = 1 := by
      change ↑n * C _ = _
      rw [← map_natCast C,← map_mul,hu.mul_val_inv,map_one]
    have h2 : C a * v = 1 := by
      unfold v
      rw [← map_mul,ha.mul_val_inv,map_one]
    refine ⟨X * u * v,-v,?_⟩
    rw [derivative_sub,derivative_C,sub_zero,derivative_X_pow,map_natCast]
    calc
      _ = ((n : R[X]) * u) * (X ^ (n-1) * X) * v -
        X ^ n * v + C a * v := by ring
      _ = 1 := by rw [h1,h2,← pow_succ,Nat.sub_add_cancel hn,one_mul,sub_self,zero_add]
  obtain ⟨p,q,hp⟩ := he
  let P : StandardEtalePair R := ⟨X ^ n - C a,monic_X_pow_sub_C _ hn.ne',1,p,q,0,by
    rw [pow_zero];exact hp⟩
  have hroot : P.HasMap (AdjoinRoot.root P.f) :=
    ⟨by rw [AdjoinRoot.aeval_eq,AdjoinRoot.mk_self],by
      change IsUnit (aeval _ (1 : R[X]));simp⟩
  let i := Algebra.ofId R P.Ring
  have hx : P.f.eval₂ i P.X = 0 := P.hasMap_X.1
  have hr := AdjoinRoot.liftAlgHom_root P.f i P.X hx
  let e : P.Ring ≃ₐ[R] AdjoinRoot P.f :=
    AlgEquiv.ofAlgHom (P.lift _ hroot) (AdjoinRoot.liftAlgHom P.f i P.X hx)
      (by apply AdjoinRoot.algHom_ext; simp only [AlgHom.comp_apply,AlgHom.id_apply];rw [hr];simp)
      (by apply P.hom_ext; simp)
  exact Algebra.Etale.of_equiv e

theorem chart_equiv {B : Type} [CommRing B] [Algebra R B] {a : Fin s → R}
    {x : Fin s → A} {y : Fin s → B} (hx : Represents a n x) (hy : Represents a n y) :
    Nonempty (A ≃ₐ[R] B) := by
  obtain ⟨f,hf,_⟩ := hx.2 B y hy.1
  obtain ⟨g,hg,_⟩ := hy.2 A x hx.1
  exact ⟨AlgEquiv.ofAlgHom f g
    ((hy.2 B y hy.1).unique (fun i => by rw [AlgHom.comp_apply,hg,hf]) (fun _ => rfl))
    ((hx.2 A x hx.1).unique (fun i => by rw [AlgHom.comp_apply,hf,hg]) (fun _ => rfl))⟩

theorem chart_etale [Nontrivial R] {a : Fin s → R} {x : Fin s → A}
    (hx : Represents a n x) (ha : ∀ i, IsUnit (a i)) (hn : 0 < n) (hu : IsUnit (n : R)) :
    Algebra.Etale R A := by
  induction s generalizing A with
  | zero =>
    have h : Represents a n (Fin.elim0 : Fin 0 → R) := by
      refine ⟨fun i => Fin.elim0 i,?_⟩
      intro B _ _ y _
      exact ⟨Algebra.ofId R B,fun i => Fin.elim0 i, fun f _ =>
        AlgHom.ext (fun x => f.commutes x)⟩
    exact Algebra.Etale.of_equiv (chart_equiv h hx).some
  | succ s ih =>
    obtain ⟨B,_,_,_,y,hy,_⟩ := exists_chart (a ∘ Fin.succ) hn
    have : Algebra.Etale R B := ih hy (fun i => ha _)
    let p := X ^ n - C (algebraMap R B (a 0))
    have : Algebra.Etale B (AdjoinRoot p) :=
      one_step _ ((ha 0).map _) hn (by simpa using hu.map (algebraMap R B))
    have : Algebra.Etale R (AdjoinRoot p) := Algebra.Etale.comp R B _
    exact Algebra.Etale.of_equiv (chart_equiv (step a y hy) hx).some

theorem finite_etale [Nontrivial R] [Algebra ℚ R] (t : Lattice s →* Rˣ) (hn : 0 < n)
    {x : Fin s → A} (hx : Represents (parameters t) n x) :
    Algebra.Etale R A ∧ Nonempty (Module.Basis (Fin (n^s)) R A) := by
  have hn' : IsUnit (n : ℚ) := isUnit_iff_ne_zero.mpr (by exact_mod_cast hn.ne')
  exact ⟨chart_etale hx (fun _ => Units.isUnit _) hn
    (by simpa using hn'.map (algebraMap ℚ R)),chart_basis hx hn⟩

end RPH.Kummer
