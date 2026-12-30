module

public import RPH.KummerDomain
public import Mathlib.AlgebraicGeometry.Properties

@[expose] public section


/-! The finite test for all power pullbacks of an integral affine fibre. -/
noncomputable section
open scoped Classical
open Multiplicative AlgebraicGeometry
namespace RPH.Kummer
variable {s n : ℕ} {R A : Type} [CommRing R] [IsDomain R] [CommRing A] [Algebra R A]

def parameters (t : Lattice s →* Rˣ) (i : Fin s) : R :=
  t (ofAdd (Pi.single i 1))

def generic (L : Type) [Field L] [Algebra R L] (t : Lattice s →* Rˣ) : Lattice s →* Lˣ :=
  (Units.map (algebraMap R L).toMonoidHom).comp t

def integral (t : Lattice s →* Rˣ) (n : ℕ) : Prop :=
  ∀ (B : Type) [CommRing B] [Algebra R B] (x : Fin s → B), Represents (parameters t) n x →
    AlgebraicGeometry.IsIntegral (Spec (CommRingCat.of B))

theorem integral_iff (L : Type) [Field L] [Algebra R L] [IsFractionRing R L]
    (t : Lattice s →* Rˣ) (hn : 0 < n) :
    integral t n ↔ maximal (generic L t) n := by
  let Ω := AlgebraicClosure L
  have h (B : Type) [CommRing B] [Algebra R B] (x : Fin s → B)
      (hx : Represents (parameters t) n x) (r : Fin s → Ωˣ) (hr : lifted (generic L t) r n) :
      AlgebraicGeometry.IsIntegral (Spec (CommRingCat.of B)) ↔
        Module.finrank L (rootField L r) = n^s :=
    (affine_isIntegral_iff _).trans (chart_degree hx hn r hr)
  constructor
  · intro he r hr
    obtain ⟨B,_,_,_,x,hx,_⟩ := exists_chart (parameters t) hn
    exact (h B x hx r hr).mp (he B x hx)
  intro he B _ _ x hx
  obtain ⟨r,hr⟩ := roots_exist (generic L t) n hn
  exact (h B x hx r hr).mpr (he r hr)

theorem finite_integral (C L : Type) [Field C] [IsAlgClosed C] [CharZero C]
    [Field L] [CharZero L] [Algebra C L] [Algebra.EssFiniteType C L]
    [Algebra R L] [IsFractionRing R L] (t : Lattice s →* Rˣ) :
    ∃ P : Finset ℕ, (∀ p ∈ P, p.Prime) ∧
      ((∀ n : ℕ, 0 < n → integral t n) ↔
       ∀ p ∈ P, ∀ u : Fin s → Fin p, (∃ i, (u i).val ≠ 0) →
        ¬ ∃ y : Lˣ, generic L t (ofAdd (residue u)) = y^p) := by
  obtain ⟨P,hp,h⟩ := finite_powers C (generic L t)
  refine ⟨P,hp, Iff.trans ?_ h⟩
  exact forall_congr' fun n => forall_congr' fun hn => integral_iff L t hn

end RPH.Kummer
