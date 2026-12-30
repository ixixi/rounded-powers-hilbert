module

public import RPH.ModelHeightReduction
public import RPH.ModelHeightCoordinates
public import RPH.VojtaConsume

@[expose] public section


/-! From good reduction of Laurent and integer coordinates to the counting term
on the original Vojta definitions. No prime of the field of definition is
identified by coercion with a prime of the ground field. -/
noncomputable section
open Filter AlgebraicGeometry CategoryTheory NumberField OAI.NumberTheory.Vojta
open RPH.VojtaUse RPH.Projection RPH.Parameters RPH.GenericGerms RPH.GenericLaurent RPH.Laurent
open scoped Classical
namespace RPH.ModelHeight
attribute [local instance high] CategoryTheory.CategoryStruct.toQuiver
attribute [local instance] FieldOfDefinition.num

variable {K F R : Type} [Field K] [NumberField K] [Field F] [NumberField F] [Algebra K F]
    [CommRing R] [Algebra K R] {X T : Scheme.{0}} {π : X ⟶ sp K} (M : CountingModel π)

def places := M.S₀.image FinitePlace.mk

theorem good_under {w : Primes F} (hw : Good M w) :
    FinitePlace.mk (w.under (𝓞 K)) ∉ places M := by
  intro h
  obtain ⟨v,hv,e⟩ := Finset.mem_image.mp h
  exact hw v hv (congrArg IsDedekindDomain.HeightOneSpectrum.asIdeal
    (FinitePlace.mk_eq_iff.mp e).symm)

variable {k p l c : ℕ} {a : ℕ → Fin k → ℝ} (f : LocalFrame a K) (P : Split (f.W c) p l)
    (z : ℕ → Fin k → ℤ) (m : ℕ → ℕ)
    (i : sp R ⟶ X) (hi : i ≫ π = spMap (algebraMap K R))
    (u : Index f.s l → R) (x : ℕ → R →ₐ[K] K)
    [T.IsSeparated] (q : Index f.s l → (M.Y ⟶ T))
    (j : Index f.s l → (sp (Polynomial ℤ) ⟶ T))
    [∀ b, IsOpenImmersion (j b)]

/-- The pullback of the union of infinity loci. Reciprocal coordinates
add the zero loci of the torus coordinates. -/
def boundary : Set X := M.j ⁻¹' (commonOpen q j)ᶜ

omit [T.IsSeparated] [∀ b, IsOpenImmersion (j b)] in
theorem boundary_disjoint : Disjoint (commonOpen q j) (M.j '' boundary M f q j) := by
  rw [Set.disjoint_left]
  rintro _ h ⟨d,hd,rfl⟩
  exact hd h

variable (hs : Weighted.Admissible f (places M))
    (hq : ∀ b, i ≫ M.j ≫ q b = atValue (u b) ≫ j b)
    (hx : ∀ᶠ n in atTop, ∀ b, x n (u b) = value f P z m n b)

omit [∀ b, IsOpenImmersion (j b)] in
include hs hq hx in
theorem inside (F : Type) [Field F] [NumberField F] [Algebra K F] :
    ∀ᶠ n in atTop, ∀ w : Primes F, Good M w → ∀ y : sp (dvr w) ⟶ M.Y,
      spMap (dvr w).subtype ≫ y = (point i hi (x n) F).val ≫ M.j →
        supp y ∈ commonOpen q j := by
  filter_upwards [hx] with n hn
  intro w hw y hy
  let r (b : Index f.s l) : dvr w :=
    ⟨algebraMap K F (value f P z m n b),
      integral_coordinates f P z m _ hs w (good_under M hw) n b⟩
  have hh : Function.Injective (dvr w).subtype := fun _ _ h => Subtype.ext h
  refine reduction hh q j y r ?_ (IsLocalRing.closedPoint _)
  intro b
  rw [← Category.assoc,hy,Category.assoc]
  change (pull ((algebraMap K F).comp (x n).toRingHom) ≫ i) ≫ _ = _
  rw [Category.assoc,hq,← Category.assoc,atValue_map]
  change atValue (algebraMap K F (x n (u b))) ≫ _ = _
  rw [hn b]
  rfl

local notation "K₀" => (⊥ : IntermediateField K (AlgebraicClosure K))

omit [∀ b, IsOpenImmersion (j b)] in
include hs hq hx in
theorem inside_field : VojtaUse.interior i hi M x (commonOpen q j) := by
  let _ : NumberField K₀ := NumberField.of_module_finite K _
  exact inside M f P z m i hi u x q j hs hq hx K₀

include hs hq hx in
theorem no_hit :
    ∀ᶠ n in atTop, ∀ w, ¬ Hit M (boundary M f q j)
      (definitionField i hi (x n)).desc w := by
  let _ : NumberField K₀ := NumberField.of_module_finite K _
  filter_upwards [inside_field M f P z m i hi u x q j hs hq hx] with n h
  rintro w ⟨hw,y,hy,hc⟩
  have he : closure (M.j '' boundary M f q j) ⊆ (commonOpen q j)ᶜ :=
    closure_minimal (Set.disjoint_left.mp (boundary_disjoint M f q j).symm)
      (open_common q j).isClosed_compl
  exact he hc (h w hw y hy)

include hs hq hx in
theorem zero_count :
    ∀ᶠ n in atTop, count M (boundary M f q j) (definitionField i hi (x n)).desc = 0 := by
  filter_upwards [no_hit M f P z m i hi u x q j hs hq hx] with n h
  simp [count,h]

end RPH.ModelHeight
