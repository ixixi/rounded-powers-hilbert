module

public import RPH.BoundaryOrderCover

@[expose] public section


/-! Choose an oblique projection which separates the punctures. Removing the
downward or upward rays along its fibres gives the two simply connected sets. -/
noncomputable section
open Set
open scoped unitInterval Classical
namespace RPH.Meridian.Boundary

structure Axis (V : Finset ℂ) where
  k : ℝ
  inj : Function.Injective (fun w : ↥V => w.val.re + k * w.val.im)

variable {V : Finset ℂ}

theorem axis_exists (V : Finset ℂ) : Nonempty (Axis V) := by
  let f (w : ↥V × ↥V) := (w.2.val.re - w.1.val.re) / (w.1.val.im - w.2.val.im)
  obtain ⟨k,hk⟩ := (Set.finite_range f).exists_notMem
  refine ⟨⟨k,?_⟩⟩
  intro x y h
  dsimp only at h
  by_cases hi : x.val.im = y.val.im
  · rw [hi] at h
    exact Subtype.ext (Complex.ext (add_right_cancel h) hi)
  · exact False.elim (hk ⟨(x,y),(div_eq_iff (sub_ne_zero.mpr hi)).mpr (by linarith)⟩)

def sgn (i : Bool) : ℝ := if i then 1 else -1

def Y (i : Bool) : ℂ →L[ℝ] ℝ := sgn i • Complex.imCLM

@[simp] theorem Y_true (z : ℂ) : Y true z = z.im := by simp [Y,sgn]
@[simp] theorem Y_false (z : ℂ) : Y false z = -z.im := by simp [Y,sgn]

namespace Axis
variable (A : Axis V)

def X : ℂ →L[ℝ] ℝ := Complex.reCLM + A.k • Complex.imCLM

theorem X_apply (z : ℂ) : A.X z = z.re + A.k * z.im := rfl

theorem injective {v w : ↥V} (h : A.X v.val = A.X w.val) : v = w :=
  A.inj h

theorem ext {z w : ℂ} (h : A.X z = A.X w) (hi : z.im = w.im) : z = w := by
  rw [X_apply,X_apply,hi] at h
  exact Complex.ext (add_right_cancel h) hi

def xy (i : Bool) (u t : ℝ) : ℂ :=
  ((u - A.k * (sgn i * t) : ℝ) : ℂ) + ((sgn i * t : ℝ) : ℂ) * Complex.I

@[fun_prop] theorem continuous_xy (i : Bool) : Continuous (fun z : ℝ × ℝ => A.xy i z.1 z.2) := by
  unfold xy
  fun_prop

@[simp] theorem X_xy (i : Bool) (u t : ℝ) : A.X (A.xy i u t) = u := by
  simp [X_apply,xy]

@[simp] theorem Y_xy (i : Bool) (u t : ℝ) : Y i (A.xy i u t) = t := by
  cases i <;> simp [xy,sgn]

@[simp] theorem xy_X_Y (i : Bool) (z : ℂ) : A.xy i (A.X z) (Y i z) = z := by
  cases i <;> apply Complex.ext <;> simp [xy,sgn,X_apply]

def slit (i : Bool) : Set ℂ :=
  {z | ∀ v : ↥V, A.X z = A.X v.val → Y i v.val < Y i z}

theorem slit_open (i : Bool) : IsOpen (A.slit i) := by
  have eq : A.slit i = ⋂ v : ↥V,
      ({z | A.X z ≠ A.X v.val} ∪ {z | Y i v.val < Y i z}) := by
    ext z
    simp only [slit,mem_ofPred,mem_iInter,mem_union]
    exact forall_congr' fun v => by tauto
  rw [eq]
  exact isOpen_iInter_of_finite fun v =>
    (isOpen_ne_fun A.X.continuous continuous_const).union
      (isOpen_lt continuous_const (Y i).continuous)

theorem slit_avoids (i : Bool) {z : ℂ} (h : z ∈ A.slit i) : z ∉ V :=
  fun hz => (lt_irrefl _) (h ⟨z,hz⟩ rfl)

theorem slit_contractible (i : Bool) : ContractibleSpace (A.slit i) := by
  obtain ⟨B,hB⟩ := (Set.finite_range (fun v : ↥V => Y i v.val)).bddAbove
  obtain ⟨M,hM⟩ := exists_gt B
  have high (v : ↥V) : Y i v.val < M := lt_of_le_of_lt (hB (mem_range_self v)) hM
  have line (u : ℝ) : A.xy i u M ∈ A.slit i :=
    fun v _ => by rw [Y_xy]; exact high v
  let top : C(↥(A.slit i),↥(A.slit i)) :=
    ⟨fun z => ⟨A.xy i (A.X z.val) M,line _⟩,
      (A.continuous_xy i |>.comp ((A.X.continuous.comp continuous_subtype_val).prodMk
        continuous_const)).subtype_mk _⟩
  have move (z : ↥(A.slit i)) (s : I) :
      A.xy i (A.X z.val) ((1 - (s : ℝ)) * Y i z.val + s * M) ∈ A.slit i := by
    intro v hv
    rw [X_xy] at hv
    rw [Y_xy]
    have hz := z.property v hv
    have u := mul_le_mul_of_nonneg_left hz.le (unitInterval.one_sub_nonneg s)
    have w := mul_le_mul_of_nonneg_left (high v).le (unitInterval.nonneg s)
    rcases (unitInterval.nonneg s).eq_or_lt with e|e
    · rw [← e]; simpa using hz
    · nlinarith [mul_lt_mul_of_pos_left (high v) e]
  refine (contractible_iff_id_nullhomotopic _).mpr ⟨⟨A.xy i 0 M,line 0⟩,?_⟩
  apply ContinuousMap.Homotopic.trans (g := top)
  · refine ⟨{
      toFun := fun p => ⟨_,move p.2 p.1⟩
      continuous_toFun := ?_
      map_zero_left := by intro z; apply Subtype.ext; simp
      map_one_left := by intro z; apply Subtype.ext; simp [top]
    }⟩
    apply Continuous.subtype_mk
    unfold xy
    fun_prop
  · refine ⟨{
      toFun := fun p => ⟨A.xy i ((1 - (p.1 : ℝ)) * A.X p.2.val) M,line _⟩
      continuous_toFun := ?_
      map_zero_left := by intro z; apply Subtype.ext; simp [top]
      map_one_left := by intro z; apply Subtype.ext; simp
    }⟩
    apply Continuous.subtype_mk
    unfold xy
    fun_prop

theorem region_sc (i : Bool) : IsSimplyConnected (region V (A.slit i)) := by
  rw [← Topology.IsEmbedding.subtypeVal.isSimplyConnected_image]
  have e : Subtype.val '' region V (A.slit i) = A.slit i :=
    Subset.antisymm (by rintro _ ⟨x,hx,rfl⟩; exact hx)
      fun z hz => ⟨⟨z,A.slit_avoids i hz⟩,hz,rfl⟩
  rw [e]
  let := A.slit_contractible i
  exact inferInstanceAs (SimplyConnectedSpace ↥(A.slit i))

def cover : Cover (Base V) where
  U i := region V (A.slit i)
  op i := open_region (A.slit_open i)
  sc := A.region_sc
  all z := by
    by_cases h : z.val ∈ A.slit true
    · exact ⟨true,h⟩
    · unfold slit at h
      simp only [mem_ofPred, Y_true, not_forall, not_lt] at h
      obtain ⟨v,hv,h⟩ := h
      refine ⟨false,?_⟩
      intro w hw
      have e : w = v := A.injective (hw.symm.trans hv)
      rw [e,Y_false,Y_false,neg_lt_neg_iff]
      exact lt_of_le_of_ne h fun hi => z.property ((A.ext hv hi).symm ▸ v.property)

end Axis
end RPH.Meridian.Boundary
