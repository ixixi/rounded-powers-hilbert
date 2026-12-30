module

public import RPH.LabelTransportTree
public import Mathlib.Algebra.Group.Subgroup.Map

@[expose] public section

/-! Coordinate changes on arbitrary sets of sheets. -/
noncomputable section
open Equiv RPH.Product
open scoped Classical
namespace RPH.LabelTransport

variable {I J A S T U : Type*}

def change (e : S ≃ T) (G : Subgroup (Perm S)) : Subgroup (Perm T) :=
  G.map e.permCongrHom.toMonoidHom

theorem mem_change (e : S ≃ T) (G : Subgroup (Perm S)) (q : Perm T) :
    q ∈ change e G ↔ ∃ g ∈ G, e.permCongr g = q := Subgroup.mem_map

theorem in_change (e : S ≃ T) (G : Subgroup (Perm S)) (g : Perm S) :
    e.permCongr g ∈ change e G ↔ g ∈ G := by
  rw [mem_change]
  constructor
  · rintro ⟨h,hh,he⟩
    exact e.permCongr.injective he ▸ hh
  · exact fun h => ⟨g,h,rfl⟩

theorem change_change (e : S ≃ T) (f : T ≃ U) (G : Subgroup (Perm S)) :
    change f (change e G) = change (e.trans f) G := by
  rw [change,change,Subgroup.map_map]
  rfl

theorem change_closure (e : S ≃ T) (s : Set (Perm S)) :
    change e (Subgroup.closure s) = Subgroup.closure (e.permCongr '' s) :=
  MonoidHom.map_closure e.permCongrHom.toMonoidHom s

theorem transitive_change {G : Subgroup (Perm S)}
    (h : ∀ x y : S, ∃ g ∈ G, g x = y) (e : S ≃ T) :
    ∀ x y : T, ∃ g ∈ change e G, g x = y := by
  intro x y
  obtain ⟨g,hg,he⟩ := h (e.symm x) (e.symm y)
  exact ⟨e.permCongr g,(in_change e G _).mpr hg,by rw [permCongr_apply,he,apply_symm_apply]⟩

theorem pull {G : Subgroup (Perm S)} (e : S ≃ T) (x y : I → S)
    (h : ∃ g ∈ change e G, ∀ i, g (e (x i)) = e (y i)) :
    ∃ g ∈ G, ∀ i, g (x i) = y i := by
  obtain ⟨g,hg,hg'⟩ := h
  obtain ⟨p,hp,rfl⟩ := (mem_change e G g).mp hg
  refine ⟨p,hp,fun i => e.injective ?_⟩
  simpa only [permCongr_apply,symm_apply_apply] using hg' i

def charts (B : I → Perm A) : Perm (I × A) where
  toFun x := (x.1, B x.1 x.2)
  invFun x := (x.1, (B x.1).symm x.2)
  left_inv x := by simp
  right_inv x := by simp

@[simp] theorem charts_apply (B : I → Perm A) (i : I) (x : A) :
    charts B (i,x) = (i,B i x) := rfl

@[simp] theorem charts_symm_apply (B : I → Perm A) (i : I) (x : A) :
    (charts B).symm (i,x) = (i,(B i).symm x) := rfl

section
variable [DecidableEq I]

/-- Cross in one direction by p and in the other direction by its inverse. -/
def cross (i j : I) (p : Perm A) : Perm (I × A) :=
  block A (swap i j) * onBlock i p * onBlock j p⁻¹

theorem cross_first {i j : I} (hne : i ≠ j) (p : Perm A) (a : A) :
    cross i j p (i,a) = (j,p a) := by
  simp only [cross,Perm.mul_apply,onBlock_apply,block_apply]
  simp [hne]

theorem cross_second {i j : I} (hne : i ≠ j) (p : Perm A) (a : A) :
    cross i j p (j,a) = (i,p⁻¹ a) := by
  simp only [cross,Perm.mul_apply,onBlock_apply,block_apply]
  simp [hne.symm]

theorem cross_other {i j k : I} (hi : k ≠ i) (hj : k ≠ j) (p : Perm A) (a : A) :
    cross i j p (k,a) = (k,a) := by
  simp only [cross,Perm.mul_apply,onBlock_apply,block_apply]
  simp [hi,hj,swap_apply_of_ne_of_ne hi hj]

theorem cross_one (i j : I) : cross i j (1 : Perm A) = block A (swap i j) := by
  simp [cross]

theorem cross_change (B : I → Perm A) {i j : I} (hne : i ≠ j) (p : Perm A) :
    (charts B).permCongr (cross i j p) = cross i j (B j * p * (B i)⁻¹) := by
  apply Perm.ext
  rintro ⟨k,t⟩
  rw [permCongr_apply,charts_symm_apply]
  by_cases hi : k = i
  · subst k
    rw [cross_first hne,cross_first hne]
    rfl
  by_cases hj : k = j
  · subst k
    rw [cross_second hne,cross_second hne]
    simp
  rw [cross_other hi hj,cross_other hi hj,charts_apply,apply_symm_apply]

theorem pure_cross (B : I → Perm A) {i j : I} (hne : i ≠ j) {p : Perm A} (he : B j * p = B i) :
    (charts B).permCongr (cross i j p) = block A (swap i j) := by
  rw [cross_change B hne,he,mul_inv_cancel,cross_one]

theorem loop_change (B : I → Perm A) (i : I) (p : Perm A) :
    (charts B).permCongr (onBlock i p) = onBlock i (B i * p * (B i)⁻¹) := by
  apply Perm.ext
  rintro ⟨k,t⟩
  rw [permCongr_apply,charts_symm_apply,onBlock_apply,onBlock_apply,charts_apply]
  by_cases h : k = i
  · subst k
    simp
  simp [h]

end
end RPH.LabelTransport
