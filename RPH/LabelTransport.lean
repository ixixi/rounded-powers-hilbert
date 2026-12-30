module

public import RPH.LabelTransportPairAction

@[expose] public section


/-! Ordered choices on the three types of covers, including the prescribed product. -/
noncomputable section
open Equiv RPH.Product
open scoped Classical
namespace RPH.LabelTransport

variable {I J S A : Type*} [DecidableEq I]

/-- Check the local conditions on the sheets before choosing coordinates. -/
theorem interchange_of_chart (p : Perm S) (u v : I)
    (b : S → I) (e : S ≃ I × A) (he : ∀ s, (e s).1 = b s)
    (hp : ∀ s, b (p s) = swap u v (b s))
    (ho : ∀ s, b s ≠ u → b s ≠ v → p s = s)
    (hs : ∀ s, p (p s) = s) :
    Interchange u v (e.permCongr p) := by
  have h := fun z => (he (e.symm z)).symm.trans (congrArg Prod.fst (e.apply_symm_apply z))
  constructor
  · intro k a
    rw [permCongr_apply,he,hp,h]
  · intro k hk hl a
    rw [permCongr_apply,ho,e.apply_symm_apply]
    · rw [h]; exact hk
    · rw [h]; exact hl
  · intro z
    rw [permCongr_apply,permCongr_apply,e.symm_apply_apply,hs,e.apply_symm_apply]

omit [DecidableEq I] in
theorem supported_of_chart (p : Perm S) (u : I)
    (b : S → I) (e : S ≃ I × A) (he : ∀ s, (e s).1 = b s)
    (ho : ∀ s, b s ≠ u → p s = s) :
    Supported u (e.permCongr p) := by
  intro k hk x
  rw [permCongr_apply,ho,e.apply_symm_apply]
  rw [← he,e.apply_symm_apply]
  exact hk

/-- All ordered sections of a tree cover lie in one orbit. This includes
a single local branch permutation and the pair of reciprocal branch loops. -/
theorem ordered_from_tree {D : Type*} [Fintype I] [Nonempty I] [Fintype J] [Nonempty A]
    (b : S → I) (e : S ≃ I × A) (he : ∀ s, (e s).1 = b s)
    (u v : J → I) (P : J → Perm S) (hne : ∀ j, u j ≠ v j)
    (hn : Fintype.card J + 1 = Fintype.card I)
    (hp : ∀ j s, b (P j s) = swap (u j) (v j) (b s))
    (ho : ∀ j s, b s ≠ u j → b s ≠ v j → P j s = s)
    (hs : ∀ j s, P j (P j s) = s)
    (W : D → Perm S) (w : D → I) (hl : ∀ l s, b s ≠ w l → W l s = s)
    (T : ∀ s t, ∃ g ∈ generated P W, g s = t) (π τ : Perm I) (y z : I → S)
    (hy : ∀ k, b (y k) = π k) (hz : ∀ k, b (z k) = τ k) :
    ∃ g ∈ generated P W, ∀ k, g (y k) = z k := by
  have hi (j : J) : Interchange (u j) (v j) (e.permCongr (P j)) :=
    interchange_of_chart (P j) (u j) (v j) b e he (hp j) (ho j) (hs j)
  have ht (l : D) := supported_of_chart (W l) (w l) b e he (hl l)
  obtain ⟨g,hg,h⟩ := actual_tree u v e P hne hn hi W w ht T π τ
    (fun k => (e (y k)).2) (fun k => (e (z k)).2)
  refine ⟨g,hg,fun k => ?_⟩
  have hy' : (π k,(e (y k)).2) = e (y k) := Prod.ext ((he _).trans (hy k)).symm rfl
  have hz' : (τ k,(e (z k)).2) = e (z k) := Prod.ext ((he _).trans (hz k)).symm rfl
  simpa only [hy',hz',e.symm_apply_apply] using h k

variable {K : Type*} [Field K] {N : ℕ} [NeZero N] {ζ : K} {x : I → K}

omit [DecidableEq I] in
theorem root_block (hζ : IsPrimitiveRoot ζ N) (hx : ∀ i, x i ≠ 0)
    (r : I → K) (hr : ∀ i, (r i)^N = x i) (s : RootSheets N x) :
    ((rootChart hζ hx r hr).symm s).1 = s.val.1 := by
  obtain ⟨z,rfl⟩ := (rootChart hζ hx r hr).surjective s
  rw [symm_apply_apply]
  rfl

omit [DecidableEq I] in
theorem encode (hζ : IsPrimitiveRoot ζ N) (hx : ∀ i, x i ≠ 0)
    (r : I → K) (hr : ∀ i, (r i)^N = x i) (π : Perm I) (y : I → K)
    (hy : ∀ k, (y k)^N = x (π k)) :
    ∃ a : I → ZMod N, (∀ k, (rootChart hζ hx r hr) (π k,a k) =
      ⟨(π k,y k),hy k⟩) ∧ (∀ k, r (π k) * ζ ^ (a k).val = y k) := by
  let f := rootChart hζ hx r hr
  let s (k : I) : RootSheets N x := ⟨(π k,y k),hy k⟩
  let a k := (f.symm (s k)).2
  have he (k : I) : f (π k,a k) = s k := by
    have he' : (π k,a k) = f.symm (s k) :=
      Prod.ext (root_block hζ hx r hr (s k)).symm rfl
    rw [he',f.apply_symm_apply]
  exact ⟨a,he,fun k => congrArg (fun t => t.val.2) (he k)⟩

variable [Fintype I] [Nonempty I] [Fintype J]

theorem fixed_product [IsAlgClosed K] (hζ : IsPrimitiveRoot ζ N) (hx : ∀ i, x i ≠ 0)
    (u v : J → I) (P : J → Perm (RootSheets N x)) (hne : ∀ j, u j ≠ v j)
    (hn : Fintype.card J = Fintype.card I)
    (hp : ∀ j s, (P j s).val.1 = swap (u j) (v j) s.val.1)
    (ho : ∀ j s, s.val.1 ≠ u j → s.val.1 ≠ v j → P j s = s)
    (hs : ∀ j s, P j (P j s) = s) (hd : ∀ j, Commute (P j) (rotate hζ x))
    (T : ∀ s t, ∃ g ∈ Subgroup.closure (Set.range P), g s = t)
    (π τ : Perm I) (y z : I → K) (hy : ∀ k, (y k)^N = x (π k))
    (hz : ∀ k, (z k)^N = x (τ k)) (ρ : K) (hyρ : ∏ k, y k = ρ) (hzρ : ∏ k, z k = ρ) :
    ∃ g ∈ Subgroup.closure (Set.range P),
      ∀ k, g ⟨(π k,y k),hy k⟩ = ⟨(τ k,z k),hz k⟩ := by
  choose r hr using fun i => IsAlgClosed.exists_pow_nat_eq (x i) (NeZero.pos N)
  let f := rootChart hζ hx r hr
  have hi (j : J) : Interchange (u j) (v j) (f.symm.permCongr (P j)) :=
    interchange_of_chart (P j) (u j) (v j) (fun s => s.val.1) f.symm
      (root_block hζ hx r hr) (hp j) (ho j) (hs j)
  have hc (j : J) : Commute (f.symm.permCongr (P j)) (shift (fun _ => 1)) := by
    rw [← chart_rotate hζ hx r hr]
    exact (hd j).map f.symm.permCongrHom.toMonoidHom
  have hρ : ρ^N = ∏ i, (r i)^N := by
    rw [← hyρ,← Finset.prod_pow]
    simp only [hy,hr,Equiv.prod_comp π x]
  obtain ⟨b,_,hb⟩ := prescribed hζ r (origin_ne hx hr) ρ hρ
  obtain ⟨a,ha,ha'⟩ := encode hζ hx r hr π y hy
  obtain ⟨c,ht,ht'⟩ := encode hζ hx r hr τ z hz
  obtain ⟨g,hg,h⟩ := (actual_cycle u v P f.symm hne hn hi hc T).2 π τ a c b
    ((hb π a).mp (by simp only [ha',hyρ])) ((hb τ c).mp (by simp only [ht',hzρ]))
  refine ⟨g,hg,fun k => ?_⟩
  rw [← ha k,← ht k]
  exact h k

theorem free_ordered [IsAlgClosed K] (hζ : IsPrimitiveRoot ζ N) (hx : ∀ i, x i ≠ 0)
    (u v : J → I) (P : J → Perm (RootSheets N x)) (hne : ∀ j, u j ≠ v j)
    (hn : Fintype.card J + 1 = Fintype.card I)
    (hp : ∀ j s, (P j s).val.1 = swap (u j) (v j) s.val.1)
    (ho : ∀ j s, s.val.1 ≠ u j → s.val.1 ≠ v j → P j s = s)
    (hs : ∀ j s, P j (P j s) = s)
    (W : Unit → Perm (RootSheets N x)) (w : Unit → I)
    (hl : ∀ l s, s.val.1 ≠ w l → W l s = s)
    (T : ∀ s t, ∃ g ∈ generated P W, g s = t)
    (π τ : Perm I) (y z : I → K) (hy : ∀ k, (y k)^N = x (π k))
    (hz : ∀ k, (z k)^N = x (τ k)) :
    ∃ g ∈ generated P W, ∀ k, g ⟨(π k,y k),hy k⟩ = ⟨(τ k,z k),hz k⟩ := by
  choose r hr using fun i => IsAlgClosed.exists_pow_nat_eq (x i) (NeZero.pos N)
  exact ordered_from_tree (fun s => s.val.1) (rootChart hζ hx r hr).symm
    (root_block hζ hx r hr) u v P hne hn hp ho hs W w hl T π τ
    (fun k => ⟨(π k,y k),hy k⟩) (fun k => ⟨(τ k,z k),hz k⟩) (fun _ => rfl) (fun _ => rfl)

theorem pair_ordered [CharZero K] [IsAlgClosed K] (hζ : IsPrimitiveRoot ζ N)
    (h₁ : ∀ i, x i ≠ 2) (h₂ : ∀ i, x i ≠ -2)
    (u v : J → I) (P : J → Perm (PairSheets N x)) (hne : ∀ j, u j ≠ v j)
    (hn : Fintype.card J + 1 = Fintype.card I)
    (hp : ∀ j s, (P j s).val.1 = swap (u j) (v j) s.val.1)
    (ho : ∀ j s, s.val.1 ≠ u j → s.val.1 ≠ v j → P j s = s)
    (hs : ∀ j s, P j (P j s) = s)
    (W : Bool → Perm (PairSheets N x)) (w : Bool → I)
    (hl : ∀ l s, s.val.1 ≠ w l → W l s = s)
    (T : ∀ s t, ∃ g ∈ generated P W, g s = t)
    (π τ : Perm I) (y z : I → K)
    (hy : ∀ k, y k ≠ 0 ∧ (y k)^N + ((y k)^N)⁻¹ = x (π k))
    (hz : ∀ k, z k ≠ 0 ∧ (z k)^N + ((z k)^N)⁻¹ = x (τ k)) :
    ∃ g ∈ generated P W, ∀ k, g ⟨(π k,y k),hy k⟩ = ⟨(τ k,z k),hz k⟩ := by
  choose r hr he using fun i => pair_origin N (x i)
  exact ordered_from_tree (fun s => s.val.1) (pairChart hζ hr he h₁ h₂).symm
    (pair_block hζ hr he h₁ h₂) u v P hne hn hp ho hs W w hl T π τ
    (fun k => ⟨(π k,y k),hy k⟩) (fun k => ⟨(τ k,z k),hz k⟩) (fun _ => rfl) (fun _ => rfl)

end RPH.LabelTransport
