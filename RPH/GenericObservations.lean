module

public import RPH.GenericBounds
public import RPH.GenericGerms

@[expose] public section


/-! Arithmetic and linear data on the actual image of a monomial box. -/
noncomputable section
open NumberField Height Filter Module RPH.Projection RPH.Moving RPH.Parameters
open RPH.GenericWeights RPH.GenericLinear RPH.GenericBox RPH.GenericTranslation
open RPH.GenericGerms RPH.GenericBounds RPH.GenericBasis RPH.GenericPositive
open scoped Classical Topology
namespace RPH.GenericObservations
variable {k l p c s d : ℕ} {K E A : Type} [Field K] [Field E]
    {m : ℕ → ℕ}

theorem emit_mon (t : ℕ → (Fin s → ℤ) → K) (z : ℕ → Fin l → K) (i : Index s l) :
    mon (fun u => emit K (fun n => t n u)) (fun j => emit K (fun n => z n j)) i =
      emit K (fun n => mon (t n) (z n) i) := by
  simp only [mon,powProduct,← map_pow,← map_prod,← map_mul]
  congr 1
  funext n
  simp [Finset.prod_apply]

variable [NumberField K] {S : Finset (FinitePlace K)} {a : ℕ → Fin k → ℝ} (f : LocalFrame a K)

def tG (m : ℕ → ℕ) (u : Fin f.s → ℤ) : Sequences K := emit K (fun n => atT f (m n) u)

def zG (P : Split (f.W c) p l) (z : ℕ → Fin k → ℤ) (m : ℕ → ℕ) (j : Fin l) :
    Sequences K := emit K (fun n => atZ f P z (m n) j)

theorem tG_mul (m : ℕ → ℕ) (u v : Fin f.s → ℤ) : tG f m (u + v) = tG f m u * tG f m v := by
  have h : f.value (u+v) = f.value u * f.value v := by
    rw [LocalFrame.value,ofAdd_add,map_mul]; rfl
  rw [tG,tG,tG,← map_mul]
  congr 1
  funext n
  simp only [atT,h,mul_pow,Pi.mul_apply]

theorem emit_shift [Algebra K E] (φ : E →+* Sequences K)
    (h : ∀ a : K, φ (algebraMap K E a) = emit K (fun _ => a))
    (P : Split (f.W c) p l) (z : ℕ → Fin k → ℤ) (m : ℕ → ℕ) (v : RPH.Place K) :
    let _ := φ.toAlgebra
    shift (free_chart f E P v) (tG f m) (zG f P z m) =
      fun j => emit K (fun n => atU f P z (m n) v j) := by
  intro _
  funext j
  rw [shift,zG]
  have hh (e : ↥f.support) : free_chart f E P v e j • tG f m e =
      emit K (fun n => f.coeff c v (f.value e) (P.pick j) * f.value e ^ m n) := by
    rw [Algebra.smul_def]
    change φ (algebraMap K E _) * _ = _
    rw [h,tG,← map_mul]; rfl
  simp only [hh,← map_sum,← map_sub]
  congr 1
  funext n
  simp only [Pi.sub_apply,Finset.sum_apply,atU,Pi.smul_apply,smul_eq_mul]
  conv_rhs => rw [← Finset.sum_attach]
  simp only [Finset.attach_eq_univ,mul_comm]

theorem observed_outside [Fintype A] [Nonempty A]
    (G : Sequences K →ₗ[K] (ℕ → K)) (hG : ∀ x, emit K (G x) = x)
    (P : Split (f.W c) p l) (z : ℕ → Fin k → ℤ) (m : ℕ → ℕ) (i : A → Index f.s l)
    (hs : ∀ w ∉ S, ∀ j, w.val (f.value (i j).1) = 1) :
    Sublinear m (fun n => outsidePlus S (fun j => G (mon (tG f m) (zG f P z m) (i j)) n)) := by
  have h (j : A) := emit_eq.mp ((hG _).trans (emit_mon (fun n => atT f (m n))
    (fun n => atZ f P z (m n)) (i j)))
  apply Tendsto.congr' _ (tendsto_const_nhds (x := (0:ℝ)))
  filter_upwards [eventually_all.mpr h] with n hn
  unfold tG zG
  rw [funext hn,outside_zero f P z _ i hs,zero_div]

theorem observed_growth [Fintype A]
    (G : Sequences K →ₗ[K] (ℕ → K)) (hG : ∀ x, emit K (G x) = x)
    (P : Split (f.W c) p l) (z : ℕ → Fin k → ℤ) (hm : StrictMono m)
    (he : Sublinear (fun n => f.M*m n+c)
      (fun n => logErrorAt a (f.M*m n+c) (z (f.M*m n+c)))) (i : A → Index f.s l) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n in atTop, ∀ j,
      logHeight₁ (G (mon (tG f m) (zG f P z m) (i j)) n) / (m n:ℝ) ≤ C := by
  have h (j : A) := emit_eq.mp ((hG _).trans (emit_mon (fun n => atT f (m n))
    (fun n => atZ f P z (m n)) (i j)))
  choose C _ hC using fun j => original_growth f P z hm he (i j)
  obtain ⟨D,hD⟩ := Finite.exists_le C
  refine ⟨max 1 D,zero_lt_one.trans_le (le_max_left _ _),eventually_all.mpr fun j => ?_⟩
  filter_upwards [h j,hC j] with n hn h'
  unfold tG zG
  rw [hn]
  exact h'.trans ((hD j).trans (le_max_right _ _))

theorem observed_upper [Algebra K E] (st : FixedST K)
    (φ : E →+* Sequences K) (hφ : ∀ a : K, φ (algebraMap K E a) = emit K (fun _ => a))
    (G : Sequences K →ₗ[K] (ℕ → K)) (hG : ∀ x, emit K (G x) = x)
    (P : Split (f.W c) p l) (z : ℕ → Fin k → ℤ) (hm : StrictMono m)
    (he : Sublinear (fun n => f.M*m n+c)
      (fun n => logErrorAt a (f.M*m n+c) (z (f.M*m n+c))))
    (w : Moving.Place S) (v : RPH.Place K) (hw : absolute w = placeOf f v)
    (i : Index f.s l) {ε : ℝ} (hε : 0 < ε) :
    let _ := φ.toAlgebra
    ∀ᶠ n in atTop, localLog w (G (mon (tG f m)
      (shift (free_chart f E P v) (tG f m) (zG f P z m)) i) n) / (m n : ℝ)
      ≤ localLog w (f.value i.1) + ε := by
  intro _
  rw [emit_shift f φ hφ]
  have h := emit_eq.mp ((hG _).trans (emit_mon (fun n => atT f (m n))
    (fun n => atU f P z (m n) v) i))
  filter_upwards [h,local_upper f st P hm z he v w hw i hε] with n hn h'
  unfold tG
  rw [hn]
  exact h'

end RPH.GenericObservations

