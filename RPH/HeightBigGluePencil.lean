module

public import RPH.HeightBigGlueLine

@[expose] public section


/-! Two regular coordinates which are inverses on the overlap
give the two generating homogeneous sections. -/
noncomputable section
open CategoryTheory Opposite AlgebraicGeometry OAI.NumberTheory.Vojta
open scoped Classical
namespace RPH.ModelHeight
attribute [local instance high] CategoryTheory.CategoryStruct.toQuiver
namespace Glue

structure TwoCharts (X : Scheme.{0}) where
  U : X.Opens
  V : X.Opens
  u : Γ(X,U)
  v : Γ(X,V)
  cover : ∀ x : X, x ∈ U ∨ x ∈ V
  inv : ∀ x (hx : x ∈ U) (hy : x ∈ V),
    X.presheaf.germ U x hx u * X.presheaf.germ V x hy v = 1

namespace TwoCharts
variable {X : Scheme.{0}} (T : TwoCharts X)

def left (x : X) : O x :=
  if hx : x ∈ T.U then 1 else X.presheaf.germ T.V x ((T.cover x).resolve_left hx) T.v

def right (x : X) : O x :=
  if hx : x ∈ T.U then X.presheaf.germ T.U x hx T.u else 1

theorem left_unit (x : X) (hx : x ∈ T.U) : IsUnit (T.left x) := by
  rw [left,dite_eq_left hx]
  exact isUnit_one

theorem right_unit (x : X) (hy : x ∈ T.V) : IsUnit (T.right x) := by
  by_cases hx : x ∈ T.U
  · rw [right,dite_eq_left hx]
    exact isUnit_iff_exists_inv.mpr ⟨_,T.inv x hx hy⟩
  rw [right,dite_eq_right hx]
  exact isUnit_one

def frames : Frames X where
  chart := fun i => if i then T.V else T.U
  v := fun i => if i then T.right else T.left
  cover x := (T.cover x).elim (fun h => ⟨false,h⟩) (fun h => ⟨true,h⟩)
  unit := by
    rintro (_ | _) x hx
    · exact T.left_unit x hx
    · exact T.right_unit x hx

theorem first (x : X) (hx : x ∈ T.U) :
    T.frames.v true x = X.presheaf.germ T.U x hx T.u * T.frames.v false x := by
  change T.right x = _ * T.left x
  rw [left,right,dite_eq_left hx,dite_eq_left hx,mul_one]

theorem second (x : X) (hy : x ∈ T.V) :
    T.frames.v false x = X.presheaf.germ T.V x hy T.v * T.frames.v true x := by
  change T.left x = _ * T.right x
  by_cases hx : x ∈ T.U
  · rw [left,right,dite_eq_left hx,dite_eq_left hx,mul_comm,T.inv x hx hy]
  rw [left,right,dite_eq_right hx,dite_eq_right hx,mul_one]

theorem available : T.frames.Available := by
  intro i j x _ hx
  refine ⟨T.frames.chart j,hx,le_top,?_⟩
  by_cases e : i = j
  · subst i
    exact ⟨1,fun y hy => by rw [map_one,one_mul]⟩
  cases i <;> cases j
  · exact (e rfl).elim
  · exact ⟨T.v,T.second⟩
  · exact ⟨T.u,T.first⟩
  · exact (e rfl).elim

theorem pair :
    ∃ (H : X.Modules) (s : Bool → Γ(H,⊤)), IsLine H ∧
      (∀ y : X, ∃ i, Generates H (s i) y trivial) ∧
      ∀ x (hx : x ∈ T.U), Generates H (s false) x trivial ∧
        germ H (s true) x trivial =
          X.presheaf.germ T.U x hx T.u • germ H (s false) x trivial := by
  exact ⟨T.frames.bundle,T.frames.sectionOf T.available,T.frames.isLine T.available,
    T.frames.gen T.available,fun x hx => ⟨generator _ _ (T.frames.free T.available false) x hx,
    T.frames.relation T.available false true T.u T.first x hx⟩⟩

end TwoCharts
end Glue

open RPH.ProjectiveLine

theorem pencil_of_charts
    (h : ∃ (U V : line.Opens) (u : Γ(line,U)) (v : Γ(line,V)),
      (∀ x : line, x ∈ U ∨ x ∈ V) ∧
      (∀ x (hx : x ∈ U) (hy : x ∈ V),
        line.presheaf.germ U x hx u * line.presheaf.germ V x hy v = 1) ∧
      (∀ x : sp (Polynomial ℤ), ∃ hx : ProjectiveLine.chart x ∈ U,
        ProjectiveLine.chart.stalkMap x (line.presheaf.germ U (ProjectiveLine.chart x) hx u) =
          (sp (Polynomial ℤ)).presheaf.germ ⊤ x trivial
            ((Scheme.ΓSpecIso (.of (Polynomial ℤ))).inv Polynomial.X))) :
    Nonempty Pencil := by
  obtain ⟨U,V,u,v,hcover,hinv,hchart⟩ := h
  let T : Glue.TwoCharts line := ⟨U,V,u,v,hcover,hinv⟩
  obtain ⟨H,s,hline,hgen,hpair⟩ := T.pair
  refine ⟨H,hline,s,hgen,fun x => ?_,fun x => ?_⟩
  · obtain ⟨hx,_⟩ := hchart x
    exact (hpair _ hx).1
  obtain ⟨hx,he⟩ := hchart x
  exact ⟨_,(hpair _ hx).2,he⟩

end RPH.ModelHeight
