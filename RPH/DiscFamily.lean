module

public import RPH.DiscRounded
public import RPH.AppliedHeights
public import RPH.PowerFamily

@[expose] public section


/-! Full coefficient space and the root-field formulation. -/

noncomputable section
open Filter Polynomial NumberField RPH.Groups RPH.SimplePrime RPH.Main
open scoped Classical Topology NumberField
namespace RPH.Disc

variable {d : ℕ} {x : ℝ} {c : Fin d → ℤ} {v : ℕ → Fin d → ℤ}

/-- Infinite exceptional threshold, expressed in real terms. -/
def InfiniteThreshold (x : ℝ) : Prop :=
  ∀ n : ℕ, 0 < n → ¬(Pisot (x^n) ∨ Salem (x^n))

theorem three_halves_infinite : InfiniteThreshold (3/2) := by
  rintro n hn (hp|hs)
  · exact Edge.three_halves.1 n hn hp.2.1
  · exact Edge.three_halves.1 n hn hs.2.1

theorem full (hd : 0 < d) (hx : 1 < x) (ha : IsAlgebraic ℚ x) (hi : InfiniteThreshold x) :
    ∃ (K : Type) (_ : Field K) (_ : NumberField K) (f : Frame (consecutive x d) K),
      0 < f.s ∧ f.Good ∧ ∀ c, f.localFrame.W c = ⊤ := by
  obtain ⟨L,_,_,f,y,he,_,_⟩ := Frame.threshold_of_covers Ordered.Geometric.all_closed hx ha hd
  let := f.galois
  have hn : ¬ ∃ n, Exceptional f.incl y n := by
    rintro ⟨n,hn,hint,hs⟩
    apply hi n hn
    obtain ⟨hP,hS⟩ := Main.types (Edge.lift_pow he n) (one_lt_pow₀ hx hn.ne')
    by_cases h : Edge.Circle f.incl (y^n)
    · exact Or.inr (hS.mpr ⟨hint,hs,h⟩)
    · exact Or.inl (hP.mpr ⟨hint,hs,h⟩)
  let D : Fin d → ℕ := fun i => i.val + 1
  have hD : ∀ i, 0 < D i := fun _ => Nat.succ_pos _
  have hiD : Function.Injective D := fun _ _ h => Fin.ext (Nat.succ.inj h)
  have hs := f.rank_pos hd (fun i => one_lt_pow₀ hx (Nat.succ_ne_zero i.val))
  refine ⟨L,inferInstance,inferInstance,f,hs,Frame.power_good D f hx hD hiD he hn,fun t => ?_⟩
  rw [Frame.localFrame_W]
  exact Frame.power_differences D f hx hD hiD he hn t

/-- Both existence and independence of the choice of the root field.
The initial terms before irreducibility sets in can be filled arbitrarily. -/
def Formula (v : ℕ → Fin d → ℤ) (L : ℝ) : Prop :=
  (∀ᶠ m in atTop,
    SymmetricGroup (v m) ∧ Irreducible (rationalFamily (v m)) ∧ disc (v m) ≠ 0) ∧
  (∃ r : ℕ → RootData, ∀ᶠ m in atTop, (r m).generated (v m)) ∧
  Tendsto (fun m => Real.log |(disc (v m):ℝ)| / m) atTop (𝓝 L) ∧
  Tendsto (fun m => logR1 (disc (v m)) / m) atTop (𝓝 L) ∧
  ∀ r : ℕ → RootData, (∀ᶠ m in atTop, (r m).generated (v m)) →
    (∀ᶠ m in atTop, Module.finrank ℚ (r m).K = d ∧
      disc (v m) = ((r m).index:ℤ)^2 * NumberField.discr (r m).K ∧
      R1 (disc (v m)) ∣ (NumberField.discr (r m).K).natAbs) ∧
    Tendsto (fun m => Real.log |(NumberField.discr (r m).K:ℝ)| / m) atTop (𝓝 L) ∧
    Sublinear id (fun m => Real.log ((r m).index:ℝ))

theorem root_sequence (h : ∀ᶠ m in atTop, Irreducible (rationalFamily (v m))) :
    ∃ r : ℕ → RootData, ∀ᶠ m in atTop, (r m).generated (v m) := by
  have hex (m) : ∃ r : RootData, Irreducible (rationalFamily (v m)) → r.generated (v m) := by
    by_cases hm : Irreducible (rationalFamily (v m))
    · obtain ⟨r,hr⟩ := root_exists _ hm
      exact ⟨r,fun _ => hr⟩
    exact ⟨⟨ℚ,0⟩,fun hf => (hm hf).elim⟩
  choose r hr using hex
  exact ⟨r,h.mono hr⟩

/-- Transfer for any eventually irreducible family with a given growth rate. -/
theorem family_transfer (hd : 0 < d) {L : ℝ}
    (hg : ∀ᶠ m in atTop, SymmetricGroup (v m) ∧ Irreducible (rationalFamily (v m)))
    (hn : ∀ᶠ m in atTop, disc (v m) ≠ 0)
    (hl : Tendsto (fun m => Real.log |(disc (v m):ℝ)| / m) atTop (𝓝 L))
    (hs : Sublinear id (fun m => logR1 (disc (v m)) - Real.log |(disc (v m):ℝ)|)) :
    Formula v L := by
  have he := root_sequence (hg.mono fun _ h => h.2)
  refine ⟨(hg.and hn).mono (fun _ h => ⟨h.1.1,h.1.2,h.2⟩),he,hl,?_,?_⟩
  · unfold Sublinear at hs
    simpa only [id_eq,sub_div,sub_add_cancel,zero_add] using hs.add hl
  intro r hr
  have h := (hg.and hr).mono fun m hm => root_formula hd hm.1.2 (r m) hm.2
  refine ⟨(h.and hn).mono (fun _ hm =>
    ⟨hm.1.1,hm.1.2,simple_dvd hm.2 hm.1.2⟩),?_⟩
  exact (transfer (I := fun m => (r m).index) (b := fun m => NumberField.discr (r m).K)
    hn (h.mono fun _ hm => hm.2) hl hs).2

end RPH.Disc
