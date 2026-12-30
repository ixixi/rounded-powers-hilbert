module

public import RPH.Survivors
public import RPH.FrameChoice

@[expose] public section


/-! Arithmetic of the surviving coordinates for arbitrary exponents. -/
noncomputable section
open scoped Classical
open Finset Polynomial
namespace RPH.Sparse
variable {k h c M : ℕ} {K : Type} [Field K] [NumberField K] {D : Fin k → ℕ}

def selectRows {d : ℕ} (e : Fin d → Fin k) : (Fin k → K) →ₗ[K] (Fin d → K) :=
  LinearMap.pi fun i => LinearMap.proj (e i)

theorem selectRational {d : ℕ} (e : Fin d → Fin k) :
    Frame.RationalProjection (selectRows (K := K) e) := by
  intro i j
  change ∃ r : ℚ, (Pi.single i 1 : Fin k → K) (e j) = algebraMap ℚ K r
  by_cases h : e j = i
  · exact ⟨1,by simp [h]⟩
  · exact ⟨0,by simp [Pi.single_eq_of_ne h]⟩

theorem selectDifferences (s : K →ₐ[ℚ] ℂ) (b : Fin k → K) (M c : ℕ)
    {d : ℕ} (e : Fin d → Fin k) :
    (differences s b M c).map (selectRows e) = differences s (b ∘ e) M c := by
  have hs (v : Place K) (y : K) :
      selectRows e (chart b M c v y) = chart (b ∘ e) M c v y := by
    cases v <;> rfl
  unfold differences
  rw [Submodule.map_span]
  congr 1
  ext z
  constructor
  · rintro ⟨_,⟨y,v,w,hv,hw,rfl⟩,rfl⟩
    exact ⟨y,v,w,hv,hw,by rw [map_sub,hs,hs]⟩
  · rintro ⟨y,v,w,hv,hw,rfl⟩
    exact ⟨_,⟨y,v,w,hv,hw,rfl⟩,by rw [map_sub,hs,hs]⟩

theorem sparseDifferences (s : K →ₐ[ℚ] ℂ) {x : K} (hx : 1 < ‖s x‖)
    (hint : IsIntegral ℤ x) (hm : 0 < M) (hM : Rank.collapse s x ∣ M)
    (hD : ∀ i, 0 < D i) (hi : Function.Injective D) (z : Fin k → K) :
    z ∈ differences s (fun i => x ^ D i) M c ↔
      ∀ i, Rank.collapse s x ∣ D i * c → z i = 0 := by
  let N := univ.sup D
  let e : Fin k → Fin N := fun i => ⟨D i - 1, by
    have h₁ : D i ≤ N := le_sup (f := D) (mem_univ i)
    have h₂ := hD i
    omega⟩
  have hval (i) : (e i).val + 1 = D i := Nat.sub_add_cancel (hD i)
  have he : Function.Injective e := by
    intro i j hij
    exact hi (by rw [← hval i,← hval j,hij])
  have hb : (fun i => x ^ D i) = (fun j : Fin N => x ^ (j.val+1)) ∘ e := by
    funext i
    simp [hval]
  rw [hb,← selectDifferences,Submodule.mem_map]
  constructor
  · rintro ⟨v,hv,rfl⟩ i hc
    exact (Rank.differences_iff _ hx hint hm hM v).mp hv (e i) (by rwa [hval])
  · intro hz
    have hsurj : Function.Surjective (selectRows (K := K) e) := he.surjective_comp_right
    obtain ⟨v,hv⟩ := hsurj z
    let w := fun j : Fin N => if j ∈ Set.range e then v j else 0
    refine ⟨w,(Rank.differences_iff _ hx hint hm hM w).mpr ?_,?_⟩
    · intro j hj
      by_cases h : j ∈ Set.range e
      · obtain ⟨i,rfl⟩ := h
        rw [hval] at hj
        simp only [w,Set.mem_range_self,ite_true]
        exact (congrFun hv i).trans (hz i hj)
      · simp only [w, ite_eq_right h]
    · funext i
      change w (e i) = z i
      simp only [w,Set.mem_range_self,ite_true]
      exact congrFun hv i

abbrev survivingRows (D : Fin k → ℕ) (h c : ℕ) := {i : Fin k // h ∣ D i * c}

def indices (D : Fin k → ℕ) (h c : ℕ) : Fin (Fintype.card (survivingRows D h c)) → Fin k :=
  fun j => ((Fintype.equivFin (survivingRows D h c)).symm j).val

theorem indices_injective (D : Fin k → ℕ) (h c : ℕ) :
    Function.Injective (indices D h c) :=
  Subtype.val_injective.comp (Fintype.equivFin _).symm.injective

theorem indices_dvd (D : Fin k → ℕ) (h c : ℕ) (i) :
    h ∣ D (indices D h c i) * c :=
  ((Fintype.equivFin (survivingRows D h c)).symm i).property

theorem indices_ker (s : K →ₐ[ℚ] ℂ) {x : K} (hx : 1 < ‖s x‖)
    (hint : IsIntegral ℤ x) (hm : 0 < M) (hh : h = Rank.collapse s x) (hM : h ∣ M)
    (hD : ∀ i, 0 < D i) (hi : Function.Injective D) (c : ℕ) :
    LinearMap.ker (selectRows (indices D h c)) =
      differences s (fun i => x ^ D i) M c := by
  subst h
  ext z
  rw [LinearMap.mem_ker,sparseDifferences _ hx hint hm hM hD hi]
  constructor
  · intro he i hi
    let E := Fintype.equivFin (survivingRows D (Rank.collapse s x) c)
    have H : z ((E.symm (E ⟨i,hi⟩)).val) = 0 := congrFun he (E ⟨i,hi⟩)
    simpa using H
  · exact fun hz => funext fun i => hz _ (indices_dvd D _ _ i)

end RPH.Sparse
