module

public import RPH.SparseMixedSystem
public import RPH.SparsePrimitive
public import Mathlib.LinearAlgebra.Dual.Lemmas

@[expose] public section


/-! Constant linear combinations and integration in a chosen target direction. -/
noncomputable section
open scoped Classical
open RPH.Laurent AddMonoidAlgebra Finset
namespace RPH.Sparse
variable {s d : ℕ} {J : Fin d → Fin s → R s}

abbrev Vec (d : ℕ) := Fin d → ℂ
abbrev Plane (d : ℕ) := Submodule ℂ (Vec d)

def annihilates (q : Fin d → R s) (W : Plane d) := ∀ v ∈ W, dotQ q v = 0

def potential (J : Fin d → Fin s → R s) (W : Plane d) (h : R s) :=
  ∃ q, System J h q ∧ annihilates q W

def Contracts (J : Fin d → Fin s → R s) (W : Plane d) (v : Vec d)
    (w : Exponent s 0 →+ ℤ) : Prop :=
  ∀ {h q}, System J h q → annihilates q W → ∀ l u,
    Bdd (-w) l h → Bdd w u h → Bdd (-w) l (dotQ q v) ∧ Bdd w (u-1) (dotQ q v)

def ReducibleRows (J : Fin d → Fin s → R s) :=
  ∀ W : Plane d, W ≠ ⊤ → ∃ (v : Vec d) (w : Exponent s 0 →+ ℤ), v ∉ W ∧ Contracts J W v w

def join (W : Plane d) (v : Vec d) := W ⊔ Submodule.span ℂ {v}

variable {W : Plane d} {v : Vec d} {q r : Fin d → R s}

theorem dotQ_add (q r : Fin d → R s) (v : Vec d) : dotQ (q+r) v = dotQ q v + dotQ r v := by
  simp only [dotQ,Pi.add_apply,add_mul,sum_add_distrib]

theorem dotQ_sub (q r : Fin d → R s) (v : Vec d) : dotQ (q-r) v = dotQ q v - dotQ r v := by
  simp only [dotQ,Pi.sub_apply,sub_mul,sum_sub_distrib]

theorem annihilates.add (hq : annihilates q W) (hr : annihilates r W) :
    annihilates (q+r) W := by
  intro x hx
  rw [dotQ_add,hq _ hx,hr _ hx,add_zero]

theorem annihilates.sub (hq : annihilates q W) (hr : annihilates r W) :
    annihilates (q-r) W := by
  intro x hx
  rw [dotQ_sub,hq _ hx,hr _ hx,sub_zero]

theorem annihilates.join (hq : annihilates q W) (hv : dotQ q v = 0) :
    annihilates q (join W v) := by
  intro x hx
  obtain ⟨y,hy,z,hz,rfl⟩ := Submodule.mem_sup.mp hx
  obtain ⟨c,rfl⟩ := Submodule.mem_span_singleton.mp hz
  have h : dotQ q (y + c • v) =
      dotQ q y + algebraMap ℂ (R s) c * dotQ q v := by
    simp only [dotQ,Pi.add_apply,Pi.smul_apply,smul_eq_mul,map_add,map_mul,mul_add,
      sum_add_distrib,mul_sum]
    congr 1
    apply sum_congr rfl
    intro i _
    ring
  rw [h,hq y hy,hv,mul_zero,add_zero]

theorem sep (hv : v ∉ W) :
    ∃ b : Vec d, (∑ j, b j * v j) = 1 ∧ ∀ x ∈ W, (∑ j, b j * x j) = 0 := by
  obtain ⟨l,hl⟩ := Module.Projective.exists_dual_eq_one ℂ
    (show W.mkQ v ≠ 0 by simpa using hv)
  let m := l.comp W.mkQ
  let b (j : Fin d) := m (Pi.single j 1)
  have hb (x : Vec d) : (∑ j, b j * x j) = m x := by
    have he : x = ∑ j, x j • (Pi.single j 1 : Vec d) := by
      funext i
      simp [Finset.sum_apply,Pi.single_apply]
    conv => rhs; rw [he]
    rw [map_sum]
    apply sum_congr rfl
    intro j _
    rw [map_smul,smul_eq_mul,mul_comm]
  exact ⟨b,(hb v).trans hl,fun x hx => (hb x).trans (show l (W.mkQ x) = 0 by rw [show W.mkQ x = 0 by simpa using hx,map_zero])⟩

theorem linear_system (f : Fin d → R s) (hf : ∀ j, grad (f j) = J j) (b : Vec d) :
    System J (dotQ f b) (fun j => algebraMap ℂ (R s) (b j)) := by
  intro i
  unfold dotQ
  rw [map_sum]
  apply sum_congr rfl
  intro j _
  rw [euler_mul,euler_const,mul_zero,zero_add]
  exact congrArg (_ * ·) (congrFun (hf j) i)

theorem dot_scalar (b v : Vec d) : dotQ (s := s) (fun j => algebraMap ℂ (R s) (b j)) v =
    algebraMap ℂ (R s) (∑ j, b j * v j) := by
  simp only [dotQ,map_sum,map_mul]
