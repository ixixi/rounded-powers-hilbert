module

public import RPH.LocalPermutationRoots

@[expose] public section


/-! All local branches are written over the same coordinate t=b+z².
The involution z↦-z describes the endpoint of one positive turn. -/
noncomputable section
open Polynomial Equiv Topology Filter
open scoped Classical
namespace RPH.LocalPermutation

variable {p q : ℂ[X]} {a b : ℂ} {J : Type} {x : J → ℂ} {m : Perm J}

structure Family (p q : ℂ[X]) (b : ℂ) {J : Type} (x : J → ℂ) (m : Perm J) where
  s : J → ℂ → ℂ
  center : ∀ i, s i 0 = x i
  regular : ∀ i, ∀ᶠ z in 𝓝 (0 : ℂ), ContinuousAt (s i) z ∧ q.eval (s i z) ≠ 0 ∧
    p.eval (s i z) / q.eval (s i z) = b + z ^ 2
  turn : ∀ i z, s i (-z) = s (m i) z
  apart : ∀ i j, i ≠ j → ∀ᶠ z in 𝓝 (0 : ℂ), z ≠ 0 → s i z ≠ s j z

theorem distinct {f g : ℂ → ℂ} (hf : ContinuousAt f 0) (hg : ContinuousAt g 0)
    (hne : f 0 ≠ g 0) : ∀ᶠ z in 𝓝 (0 : ℂ), z ≠ 0 → f z ≠ g z := by
  filter_upwards [(hf.sub hg).eventually_ne (sub_ne_zero.mpr hne)] with z hz
  exact fun _ => sub_ne_zero.mp hz

def ordinary (target : ∀ i, Chart p q b (x i) 1) (hi : Function.Injective x) :
    Family p q b x 1 where
  s i z := (target i).inv (z ^ 2)
  center i := by simp [(target i).at_zero]
  regular i := by
    have ht : Tendsto (fun z : ℂ => z ^ 2) (𝓝 0) (𝓝 0) := by
      simpa using! (continuousAt_id (x := (0 : ℂ))).pow 2 |>.tendsto
    filter_upwards [ht.eventually (target i).valid] with z hz
    refine ⟨((target i).inv.continuousAt hz.1).comp (f := fun x : ℂ => x ^ 2) (by fun_prop),hz.2.1,?_⟩
    simpa only [pow_one] using hz.2.2
  turn i z := by simp
  apart i j hij := by
    have hc (i : J) : ContinuousAt (fun z : ℂ => (target i).inv (z ^ 2)) 0 :=
      ((target i).inv.continuousAt (by simpa using (target i).zero)).comp (by fun_prop)
    apply distinct (hc i) (hc j)
    simpa [(target i).at_zero,(target j).at_zero] using hi.ne hij

def branchPoint (x : J → ℂ) (a : ℂ) : J ⊕ Bool → ℂ := Sum.elim x (fun _ => a)

def exchange (J : Type) : Perm (J ⊕ Bool) := swap (.inr false) (.inr true)

def branched (target : ∀ i, Chart p q b (x i) 1) (hi : Function.Injective x)
    (ha : ∀ i, x i ≠ a) (A : Chart p q b a 2) :
    Family p q b (branchPoint x a) (exchange J) := by
  let t := ordinary target hi
  let s : J ⊕ Bool → ℂ → ℂ := Sum.elim t.s (fun k z => A.inv (if k then -z else z))
  have h0 : ∀ i, s i 0 = branchPoint x a i := by
    rintro (i|(_|_))
    · exact t.center i
    · exact A.at_zero
    · simpa [s,branchPoint] using A.at_zero
  have hc (i : J ⊕ Bool) : ∀ᶠ z in 𝓝 (0 : ℂ), ContinuousAt (s i) z ∧
      q.eval (s i z) ≠ 0 ∧ p.eval (s i z) / q.eval (s i z) = b + z ^ 2 := by
    rcases i with i|(_|_)
    · exact t.regular i
    · filter_upwards [A.valid] with z hz
      exact ⟨A.inv.continuousAt hz.1,hz.2⟩
    · have hn : Tendsto (fun z : ℂ => -z) (𝓝 0) (𝓝 0) := by
        simpa using! (continuousAt_id (x := (0 : ℂ))).neg.tendsto
      filter_upwards [hn.eventually A.valid] with z hz
      refine ⟨(A.inv.continuousAt hz.1).comp continuousAt_neg,hz.2.1,?_⟩
      simpa only [neg_sq] using! hz.2.2
  refine ⟨s,h0,hc,?_,?_⟩
  · rintro (i|(_|_)) z
    · rw [exchange,swap_apply_of_ne_of_ne (by simp) (by simp)]
      exact t.turn i z
    · simp [s,exchange]
    · simp [s,exchange]
  · intro i j hij
    by_cases he : branchPoint x a i = branchPoint x a j
    · have hn : Tendsto (fun z : ℂ => -z) (𝓝 0) (𝓝 0) := by
        simpa using! (continuousAt_id (x := (0 : ℂ))).neg.tendsto
      filter_upwards [A.valid,hn.eventually A.valid] with z hz hneg
      intro hzne
      have neq : A.inv z ≠ A.inv (-z) :=
        fun h => hzne (by linear_combination (A.inv.injOn hz.1 hneg.1 h) / 2)
      rcases i with i|(_|_) <;> rcases j with j|(_|_)
      · exact (hij (congrArg Sum.inl (hi he))).elim
      · exact (ha _ he).elim
      · exact (ha _ he).elim
      · exact (ha _ he.symm).elim
      · exact (hij rfl).elim
      · exact neq
      · exact (ha _ he.symm).elim
      · exact neq.symm
      · exact (hij rfl).elim
    · exact distinct (hc i).self_of_nhds.1 (hc j).self_of_nhds.1
        (by rwa [h0,h0])

end RPH.LocalPermutation
