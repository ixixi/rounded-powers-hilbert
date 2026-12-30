module

public import RPH.SparseDirections
public import RPH.SparseDiagonal

@[expose] public section


/-! Integration in the direction of a selected coefficient vector. -/
noncomputable section
open scoped Classical
open RPH.Laurent AddMonoidAlgebra Finset
namespace RPH.Sparse
variable {s d : ℕ} {J : Fin d → Fin s → R s} {W : Plane d} {v : Vec d}
variable {h f : R s} {q r : Fin d → R s}

inductive Powers (J : Fin d → Fin s → R s) (W : Plane d) (f : R s) : R s → Prop
  | add {a b} : Powers J W f a → Powers J W f b → Powers J W f (a+b)
  | mon {u} : potential J W u → ∀ (c : ℂ) (m : ℕ),
      Powers J W f (algebraMap ℂ (R s) c * f^m * u)

theorem potential.powers (hh : potential J W h) (f : R s) : Powers J W f h := by
  simpa only [map_one,pow_zero,mul_one,one_mul] using Powers.mon (f := f) hh 1 0

theorem Powers.mem (ht : Powers J W f h) (T : Subalgebra ℂ (R s)) (hf : f ∈ T)
    (hc : ∀ g, potential J W g → g ∈ T) : h ∈ T := by
  induction ht with
  | add _ _ hx hy => exact T.add_mem hx hy
  | mon hu c m => exact T.mul_mem (T.mul_mem (T.algebraMap_mem _) (T.pow_mem hf _)) (hc _ hu)

theorem dot_combine (a b : R s) (q r : Fin d → R s) (x : Vec d) :
    dotQ (fun j => a * q j + b * r j) x = a * dotQ q x + b * dotQ r x := by
  simp only [dotQ,mul_sum,add_mul,mul_assoc,sum_add_distrib]

theorem Powers.primitive (hf : System J f r) (hr : annihilates r W) (hv : dotQ r v = 1)
    (ht : Powers J (join W v) f h) :
    ∃ p q, Powers J (join W v) f p ∧ System J p q ∧ dotQ q v = h ∧ annihilates q W := by
  induction ht with
  | add _ _ hx hy =>
    obtain ⟨p,q,hp,hq,hj',he⟩ := hx
    obtain ⟨r,t,hr,ht,hj'',he'⟩ := hy
    exact ⟨p+r,q+t,hp.add hr,hq.add ht,by rw [dotQ_add,hj',hj''],he.add he'⟩
  | @mon u hu c m =>
    obtain ⟨q,hq,he⟩ := hu
    let C := algebraMap ℂ (R s)
    let b := c / ((m : ℂ)+1)
    let w := C c * f^m * u
    let a := C b * f^(m+1)
    have hc : C b * C (m+1) = C c := by
      unfold b
      rw [← map_mul,div_mul_cancel₀ _ (by exact_mod_cast Nat.succ_ne_zero m)]
    refine ⟨a * u,fun j => a * q j + w * r j,Powers.mon ⟨q,hq,he⟩ b (m+1),?_,?_,?_⟩
    · intro i
      have hd : euler i a = C c * f^m * euler i f := by
        unfold a C
        rw [euler_mul,euler_const,mul_zero,add_zero,euler_pow_succ,← mul_assoc,← mul_assoc,hc]
      rw [euler_mul,hd,hq i,hf i]
      simp only [add_mul,sum_add_distrib,mul_assoc,← mul_sum]
      unfold w
      ring
    · rw [dot_combine,he v (show v ∈ join W v from
        Submodule.mem_sup_right (Submodule.subset_span (Set.mem_singleton v))),hv,mul_zero,zero_add,mul_one]
    · intro x hx
      rw [dot_combine,he x (Submodule.mem_sup_left hx),hr x hx,mul_zero,mul_zero,add_zero]
