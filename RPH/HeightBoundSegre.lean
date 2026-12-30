module

public import RPH.ModelCommonSegre

@[expose] public section


/-! Keep all the homogeneous coordinates in the Segre construction,
so that its maximum metric has an explicit height on the affine chart. -/
noncomputable section
open CategoryTheory AlgebraicGeometry NumberField OAI.NumberTheory.Vojta Height
open scoped Classical
namespace RPH.ModelHeight.HeightBound
attribute [local instance high] CategoryTheory.CategoryStruct.toQuiver
attribute [local instance] Family.ft
variable {Y : Scheme.{0}} {I J R Ω : Type} [CommRing R] [Field Ω]

/-- Values of all multilinear coordinate monomials, allowing repetitions. -/
def Full (ι : R →+* Ω) (u : I → R) (t : Finset I) (w : J → Ω) : Prop :=
  Set.range w = Set.range (fun a : I → Fin 2 => ι (∏ i ∈ t, ![u i,1] (a i)))

theorem single {i : sp R ⟶ Y} {ι : R →+* Ω} (u : I → R)
    (j : I) (A : Pencil) (setup : Setup) (q : Y ⟶ ProjectiveLine.line)
    (h : i ≫ q = atValue (u j) ≫ ProjectiveLine.chart) :
    Full ι u {j} (A.single setup i ι q (u j) h).w := by
  ext z
  constructor
  · rintro ⟨b,rfl⟩
    change Bool at b
    cases b with
    | false => exact ⟨fun _ => 1, by simp; rfl⟩
    | true => exact ⟨fun _ => 0, by simp; rfl⟩
  rintro ⟨a,rfl⟩
  dsimp only
  rw [Finset.prod_singleton]
  generalize a j = k
  fin_cases k
  · exact ⟨true,rfl⟩
  · exact ⟨false,(map_one ι).symm⟩

theorem insert {i : sp R ⟶ Y} {ι : R →+* Ω} (u : I → R)
    (j : I) (A : Pencil) (setup : Setup) (q : Y ⟶ ProjectiveLine.line)
    (h : i ≫ q = atValue (u j) ≫ ProjectiveLine.chart) {t : Finset I} (hj : j ∉ t)
    (F : Family i ι) (hf : Full ι u t F.w) :
    Full ι u (Insert.insert j t) ((A.single setup i ι q (u j) h).product F setup).w := by
  let G := A.single setup i ι q (u j) h
  have hg : Full ι u {j} G.w := single u j A setup q h
  ext z
  constructor
  · rintro ⟨⟨b,c⟩,rfl⟩
    obtain ⟨a,ha⟩ := hg ▸ Set.mem_range_self (f := G.w) b
    obtain ⟨v,hv⟩ := hf ▸ Set.mem_range_self (f := F.w) c
    refine ⟨Function.update v j (a j),?_⟩
    change _ = G.w b * F.w c
    rw [← ha,← hv]
    dsimp only
    rw [Finset.prod_singleton,Finset.prod_insert hj,Function.update_self,map_mul]
    congr 2
    apply Finset.prod_congr rfl
    intro k hk
    rw [Function.update_of_ne (by rintro rfl; contradiction)]
  rintro ⟨a,rfl⟩
  obtain ⟨b,hb⟩ := Set.range_subset_iff.mp (show _ ⊆ Set.range G.w from hg.ge) a
  obtain ⟨c,hc⟩ := Set.range_subset_iff.mp (show _ ⊆ Set.range F.w from hf.ge) a
  refine ⟨(b,c),?_⟩
  change G.w b * F.w c = _
  dsimp only
  rw [hb,hc,Finset.prod_singleton,Finset.prod_insert hj,map_mul]

theorem product (A : Pencil) (setup : Setup) (i : sp R ⟶ Y) (ι : R →+* Ω)
    (u : I → R) (q : I → (Y ⟶ ProjectiveLine.line))
    (he : ∀ j, i ≫ q j = atValue (u j) ≫ ProjectiveLine.chart) (t : Finset I) :
    ∃ F : Family i ι, ProductLine A q t F.H ∧ Full ι u t F.w := by
  induction t using Finset.induction_on with
  | empty =>
    refine ⟨A.initial setup i ι,.empty,?_⟩
    ext z
    constructor
    · rintro ⟨b,rfl⟩
      exact ⟨fun _ => 0,by simp only [Finset.prod_empty,map_one,A.initial_weights]⟩
    rintro ⟨a,rfl⟩
    exact ⟨(A.initial setup i ι).k,by simp only [Finset.prod_empty,map_one,A.initial_weights]⟩
  | @insert j t hj ih =>
    by_cases ht : t.Nonempty
    · obtain ⟨F,hF,hf⟩ := ih
      exact ⟨(A.single setup i ι (q j) (u j) (he j)).product F setup,
        .more j ht hj hF, insert u j A setup (q j) (he j) hj F hf⟩
    rw [Finset.not_nonempty_iff_eq_empty.mp ht,Finset.insert_empty]
    exact ⟨A.single setup i ι (q j) (u j) (he j),.one j,single u j A setup (q j) (he j)⟩

variable [Fintype I] {ι : R →+* Ω} {u : I → R} {w : J → Ω}

theorem Full.coord (h : Full ι u Finset.univ w) (j : I) : ∃ b, w b = ι (u j) := by
  change ι (u j) ∈ Set.range w
  rw [show Set.range w = _ from h]
  refine ⟨fun i => if i = j then 0 else 1,?_⟩
  dsimp only
  rw [Finset.prod_eq_single j]
  · simp
  · intro k _ hk
    simp [hk]
  · simp

variable {K : Type} [Field K] [NumberField K]

theorem height_of_range {U W : Type} [Finite U] [Finite W] {x : U → K} {y : W → K}
    (h : Set.range x = Set.range y) : logHeight x = logHeight y := by
  have lb {D F : Type} [Finite D] [Finite F] {a : D → K} {b : F → K}
      (he : Set.range a ⊆ Set.range b) : logHeight a ≤ logHeight b := by
    choose f hf using Set.range_subset_iff.mp he
    rw [show a = b ∘ f from (funext hf).symm]
    exact logHeight_comp_le _ _
  exact le_antisymm (lb h.le) (lb h.ge)

theorem Full.height [Fintype J] {g : J → R} (hι : Function.Injective ι)
    (h : Full ι u Finset.univ w) (hg : ∀ j, ι (g j) = w j) (y : R →+* K) :
    logHeight (fun j => y (g j)) = ∑ i, logHeight₁ (y (u i)) := by
  let z (i : I) := ![y (u i),1]
  have hn (i : I) : z i ≠ 0 := by simp [z]
  have hz (i : I) (k : Fin 2) : y (![u i,1] k) = z i k := by fin_cases k <;> simp [z]
  have he (a : I → Fin 2) : y (∏ i, ![u i,1] (a i)) = ∏ i, z i (a i) := by
    rw [map_prod]
    exact Finset.prod_congr rfl fun i _ => hz i _
  simp_rw [logHeight₁_eq_logHeight]
  rw [← logHeight_fun_prod_eq (ι := fun _ => Fin 2) (x := z) hn]
  apply height_of_range
  ext t
  constructor
  · rintro ⟨j,rfl⟩
    obtain ⟨a,ha⟩ := Set.range_subset_iff.mp h.le j
    exact ⟨a,(he a).symm.trans (congrArg y (hι (ha.trans (hg j).symm)))⟩
  rintro ⟨a,rfl⟩
  obtain ⟨j,hj⟩ := Set.range_subset_iff.mp h.ge a
  exact ⟨j,(congrArg y (hι ((hg j).trans hj))).trans (he a)⟩

end RPH.ModelHeight.HeightBound
