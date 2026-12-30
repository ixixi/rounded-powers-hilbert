module

public import RPH.SparseIntegrate

@[expose] public section


/-! The double induction on Laurent width and dimension of the space of killed directions. -/
noncomputable section
open scoped Classical
open RPH.Laurent AddMonoidAlgebra Finset
namespace RPH.Sparse
variable {s d : ℕ} {J : Fin d → Fin s → R s} {W : Plane d} {v : Vec d}
variable {f : R s} {r : Fin d → R s}

def Stable (J : Fin d → Fin s → R s) :=
  ∀ {h q}, System J h q → ∀ v : Vec d, ∃ r, System J (dotQ q v) r ∧
    ∀ w, dotQ q w = 0 → dotQ r w = 0

theorem powers_box {h : R s} (hs : Stable J) (w : Exponent s 0 →+ ℤ) (hd : Contracts J W v w)
    (hf : System J f r) (hr : annihilates r W) (hv : dotQ r v = 1)
    (l u : ℤ) (hl : Bdd (-w) l h) (hu : Bdd w u h)
    (H : potential J W h) : Powers J (join W v) f h := by
  by_cases h₀ : h = 0
  · subst h
    exact potential.powers ⟨0,fun i => by simp,fun _ _ => by simp [dotQ]⟩ f
  obtain ⟨x,hx⟩ := Finsupp.support_nonempty_iff.mpr
    (show h.coeff ≠ 0 from fun he => h₀ (AddMonoidAlgebra.ext he))
  have h₁ : -w x ≤ l := hl x hx
  have h₂ := hu x hx
  obtain ⟨q,hq,he⟩ := H
  obtain ⟨b,hb,hb'⟩ := hs hq v
  obtain ⟨hlo,hup⟩ := hd hq he l u hl hu
  have HT := powers_box hs w hd hf hr hv l (u-1) hlo hup
    ⟨b,hb,fun k hk => hb' k (he k hk)⟩
  obtain ⟨p,t,hp,ht,hj,he'⟩ := HT.primitive hf hr hv
  have hsub : potential J (join W v) (h-p) :=
    ⟨q-t,hq.sub ht,(he.sub he').join (by rw [dotQ_sub,hj,sub_self])⟩
  simpa using (hsub.powers f).add hp
termination_by (l+u+1).toNat
decreasing_by omega

theorem potential_top (T : Subalgebra ℂ (R s)) (h : R s)
    (hp : potential J ⊤ h) : h ∈ T := by
  obtain ⟨q,hq,he⟩ := hp
  have hz (j : Fin d) : q j = 0 := by
    have e := he (Pi.single j 1) trivial
    rw [dotQ,sum_eq_single_of_mem j (mem_univ j),Pi.single_eq_same,map_one,mul_one] at e
    · exact e
    · intro k _ hk
      rw [Pi.single_eq_of_ne hk,map_zero,mul_zero]
  apply constant_mem
  intro i
  rw [hq i]
  simp [hz]

theorem descend (F : Fin d → R s) (hF : ∀ j, grad (F j) = J j)
    (hs : Stable J) (hc : ReducibleRows J)
    (T : Subalgebra ℂ (R s)) (ht : ∀ j, F j ∈ T)
    (W : Plane d) (h : R s) (H : potential J W h) : h ∈ T := by
  by_cases hw : W = ⊤
  · subst W
    exact potential_top T h H
  obtain ⟨v,w,hv,hd⟩ := hc W hw
  obtain ⟨b,hb,hb'⟩ := sep hv
  let r (j) := algebraMap ℂ (R s) (b j)
  have hr : annihilates r W := by
    intro x hx
    unfold r
    rw [dot_scalar,hb' x hx,map_zero]
  have hv' : dotQ r v = 1 := by unfold r; rw [dot_scalar,hb,map_one]
  obtain ⟨u,hu⟩ := (h.coeff.support.finite_toSet.image w).bddAbove
  obtain ⟨l,hl⟩ := (h.coeff.support.finite_toSet.image (-w)).bddAbove
  have hm := powers_box hs w hd (linear_system F hF b) hr hv' l u
    (fun x hx => hl ⟨x,hx,rfl⟩) (fun x hx => hu ⟨x,hx,rfl⟩) H
  have hlt : W < join W v := by
    refine lt_of_le_not_ge le_sup_left fun he => hv (he ?_)
    exact Submodule.mem_sup_right (Submodule.subset_span (Set.mem_singleton _))
  apply hm.mem T _ (descend F hF hs hc T ht (join W v))
  exact T.sum_mem fun i _ => T.mul_mem (ht i) (T.algebraMap_mem _)
termination_by d - Module.finrank ℂ W
decreasing_by
  have hl := Submodule.finrank_lt_finrank_of_lt hlt
  have hu : Module.finrank ℂ (join W v) ≤ d := by
    simpa [Vec,Module.finrank_pi] using (join W v).finrank_le
  omega

end RPH.Sparse
