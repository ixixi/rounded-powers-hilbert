module

public import RPH.LocalPermutationConjugate
public import RPH.LocalPermutationGroup

@[expose] public section


/-! The same system supplies independent rotations and generates the
symmetric group downstairs using only its critical meridians. -/
noncomputable section
open Polynomial Equiv RPH.RationalCover RPH.LabelTransport
open RPH.Meridian (Based)
open scoped Classical
namespace RPH.LocalPermutation

variable {d N : ℕ} {f : ℂ[X]} {t : Base (freePoints f)} {L : Type*}
    [DecidableEq L] [NeZero N]

def Independent (g : Regular (power f N) (power 1 N) (freePoints f) (d * N))
    (e : L ≃ Fiber f 1 (freePoints f) t) (γ : FundamentalGroup (Base (freePoints f)) t) : Prop :=
  ∀ i : L, ∃ α : FundamentalGroup (Base (freePoints f)) t,
    let β := α * γ * α⁻¹
    (∀ s : RootSheets N (values e), s.val.1 = i →
      powerAction g e β s = rotate (Complex.isPrimitiveRoot_exp N (NeZero.ne N)) (values e) s) ∧
    (∀ s : RootSheets N (values e), s.val.1 ≠ i → powerAction g e β s = s) ∧
    ∀ s u : RootSheets N (values e), s.val.1 = i → u.val.1 = i →
      ∃ k : ℕ, k < N ∧ (powerAction g e β ^ k) s = u

theorem free_system (hf : f.natDegree = d) (h : Critical.Free f)
    (hr : Regular f 1 (freePoints f) d)
    (g : Regular (power f N) (power 1 N) (freePoints f) (d * N))
    (e : L ≃ Fiber f 1 (freePoints f) t) :
    ∃ b : ∀ v : ↥(freePoints f), Based t v,
      Subgroup.closure (Set.range (fun v => (b v).cls)) = ⊤ ∧
      (∀ v : ↥(freePoints f), v.val ∈ critical f → (hr.covering.monodromyPerm t (b v).cls).IsSwap) ∧
      (∀ v : ↥(freePoints f), v.val = f.eval 0 → hr.covering.monodromyPerm t (b v).cls = 1 ∧
        Independent g e (b v).cls) ∧
      Subgroup.closure {τ | ∃ v : ↥(freePoints f), v.val ∈ critical f ∧ τ = hr.covering.monodromyPerm t (b v).cls}
        = ⊤ := by
  let P := hr.covering.monodromyPerm t
  let Q (v : ↥(freePoints f)) (γ : FundamentalGroup (Base (freePoints f)) t) :=
    (v.val ∈ critical f → (P γ).IsSwap) ∧
    (v.val = f.eval 0 → P γ = 1 ∧ Independent g e γ)
  have hQ (v : ↥(freePoints f)) : Near v (Q v) := by
    rcases Finset.mem_insert.mp v.property with hv|hv
    · have hB : Unbranched f 1 d v.val := by rw [hv]; exact poly_other hf h.2
      obtain ⟨δ,hδ,hh⟩ := hB.fixed hr t (v := v)
      obtain ⟨ε,hε,hi⟩ := independent hf h hv hr g e (v := v)
      exact ⟨min δ ε,lt_min hδ hε,fun b hb =>
        ⟨fun hc => (other_value h.1 h.2 _ hc hv).elim,
          fun _ => ⟨hh b (lt_min_iff.mp hb).1,hi b (lt_min_iff.mp hb).2⟩⟩⟩
    · obtain ⟨δ,hδ,hh⟩ := (poly_branch hf h.1 hv).swap hr t (v := v)
      exact ⟨δ,hδ,fun b hb => ⟨fun _ => hh b hb,fun he => (other_value h.1 h.2 _ hv he).elim⟩⟩
  choose δ hδ hh using hQ
  obtain ⟨b,hb,hg⟩ := Meridian.exists_generators t δ hδ
  have H (v) := hh v (b v) (hb v)
  refine ⟨b,hg,fun v => (H v).1,fun v => (H v).2,?_⟩
  let S : Set (Perm (Fiber f 1 (freePoints f) t)) :=
    {τ | ∃ v : ↥(freePoints f), v.val ∈ critical f ∧ τ = P (b v).cls}
  have hs : ∀ τ ∈ S, Perm.IsSwap τ := by
    rintro _ ⟨v,hv,rfl⟩
    exact (H v).1 hv
  have hl : P.range ≤ Subgroup.closure S := by
    rw [← Meridian.image_generated hg P]
    apply (Subgroup.closure_le _).mpr
    rintro _ ⟨v,rfl⟩
    change P (b v).cls ∈ Subgroup.closure S
    rcases Finset.mem_insert.mp v.property with hv|hv
    · rw [((H v).2 hv).1]
      exact Subgroup.one_mem _
    · exact Subgroup.subset_closure ⟨v,hv,rfl⟩
  let _ : Finite (Fiber f 1 (freePoints f) t) := hr.finite _
  apply top_unique
  intro τ _
  refine (mem_closure_isSwap hs).mpr ⟨Set.toFinite _,?_⟩
  intro x
  obtain ⟨u,hu,he⟩ := hr.transitive t x (τ x)
  exact ⟨⟨u,hl hu⟩,he⟩

end RPH.LocalPermutation
