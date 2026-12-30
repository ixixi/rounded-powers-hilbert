module

public import RPH.SimplePrimeGoal
public import RPH.DiscInject

@[expose] public section


/-! In the full affine chart there are no parameters. A fixed integral
polynomial can be observed over the original number field. -/

noncomputable section
open NumberField Filter RPH.Projection RPH.Moving RPH.Parameters RPH.GenericGerms
open RPH.GenericLaurent RPH.GenericObservations RPH.Series RPH.GenericIndependence
open scoped Classical Topology
namespace RPH.SimplePrime
variable {k c : ℕ} {a : ℕ → Fin k → ℝ} {K : Type} [Field K] [NumberField K]

def fullSplit {W : Submodule K (Fin k → K)} (h : W = ⊤) : Split W 0 k where
  π := 0
  pick := id
  injections := Function.injective_id
  kernel := by rw [LinearMap.ker_zero,h]
  onto := fun y => ⟨0,Subsingleton.elim _ _⟩
  rational := fun _ i => Fin.elim0 i
  pair := by
    constructor
    · intro x y he
      exact congrArg Prod.snd he
    rintro ⟨y,z⟩
    exact ⟨z,Prod.ext (Subsingleton.elim _ _) rfl⟩
  restrict := by
    constructor
    · intro x y he
      exact Subtype.ext he
    intro y
    exact ⟨⟨y,by rw [h]; trivial⟩,rfl⟩

def constantGerm (K : Type) [Field K] : K →+* Sequences K :=
  (emit K).comp (Pi.constRingHom ℕ K)

theorem small_constant : SmallMap id (constantGerm K) := by
  intro b y he
  have h := emit_eq.mp (show emit K (fun _ => b) = emit K y from he)
  apply (sublinear_const strictMono_id (Height.logHeight₁ b)).congr'
  filter_upwards [h] with n hn
  rw [← hn]

theorem finite_constant (K : Type) [Field K] : FiniteParameters (algebraMap K K) := by
  change (⊤ : IntermediateField K K).FG
  apply IntermediateField.fg_def.mpr
  refine ⟨∅,Set.finite_empty,top_unique fun x _ => ?_⟩
  exact IntermediateField.algebraMap_mem _ x

variable (f : LocalFrame a K)

theorem observe_fixed (hw : f.W c = ⊤) (z : ℕ → Fin k → ℤ)
    (G : MvPolynomial (Fin k) ℤ) :
    emit K (fun n => (MvPolynomial.eval (z (f.M*n+c)) G : K)) =
      observe f (constantGerm K) (fullSplit hw) z id
        (MvPolynomial.aeval (affineMon K f.s) (MvPolynomial.map (algebraMap ℤ K) G)) := by
  let ψ := observe f (constantGerm K) (fullSplit hw) z id
  have hf (x : K) : ψ (algebraMap K _ x) = emit K (fun _ => x) :=
    eval_constant _ _ _ _ _ _
  have hx (i : Fin k) : ψ (affineMon K f.s i) = emit K (fun n => (z (f.M*n+c) i : K)) :=
    eval_affine _ _ _ _ _ _
  induction G using MvPolynomial.induction_on with
  | C r =>
    simp only [MvPolynomial.eval_C,MvPolynomial.map_C,MvPolynomial.aeval_C]
    exact (hf r).symm
  | add u v hu hv =>
    rw [map_add,map_add,map_add,← hu,← hv,← map_add]
    exact congrArg (emit K) (funext fun n => by simp)
  | mul_X u i hu =>
    rw [map_mul,map_mul,map_mul,← hu,MvPolynomial.map_X,MvPolynomial.aeval_X]
    change _ = _ * ψ _
    rw [hx,← map_mul]
    exact congrArg (emit K) (funext fun n => by simp)

theorem eventually_residues {M : ℕ} (hM : 0 < M) {P : ℕ → Prop}
    (h : ∀ c < M, ∀ᶠ n in atTop, P (M*n+c)) :
    ∀ᶠ n in atTop, P n := by
  have hall : ∀ᶠ n in atTop, ∀ c : Fin M, P (M*n+c.val) :=
    eventually_all.mpr fun c => h c.val c.isLt
  filter_upwards [(Nat.tendsto_div_const_atTop hM.ne').eventually hall] with m hm
  simpa only [Nat.div_add_mod] using hm ⟨m%M,Nat.mod_lt m hM⟩

theorem sublinear_residues {M : ℕ} (hM : 0 < M) {u : ℕ → ℝ}
    (h : ∀ c < M, Sublinear id (fun n => u (M*n+c))) : Sublinear id u := by
  unfold Sublinear at *
  rw [Metric.tendsto_nhds]
  intro ε hε
  apply eventually_residues hM
  intro c hc
  filter_upwards [Metric.tendsto_nhds.mp (h c hc) ε hε,eventually_gt_atTop 0] with n hn hp
  simp only [Real.dist_eq,sub_zero,abs_div,id_eq,Nat.abs_cast] at hn ⊢
  have he : n ≤ M*n+c := (Nat.le_mul_of_pos_left n hM).trans (Nat.le_add_right _ _)
  exact lt_of_le_of_lt (div_le_div_of_nonneg_left (abs_nonneg _) (by positivity)
    (by exact_mod_cast he)) hn

end RPH.SimplePrime
