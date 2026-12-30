module

public import RPH.CoeffArithmetic
public import RPH.SimplePrimeRows

@[expose] public section


/-! Interpret each of the projected coordinates in the Laurent ring. -/
noncomputable section
open scoped Classical
open Finset
namespace RPH.SimplePrime
open Sparse Coordinate CharacterChange
variable {k s J d l c : ℕ} {K : Type} [Field K] [NumberField K]
  {a : ℕ → Fin k → ℝ}

theorem row_image (f : LocalFrame a K) (P : Projection.Split (f.W c) d l) :
    fieldMap f.s ∘ rows f P = f.pullback P.π c 1 := by
  funext j
  have h (u : Fin f.s → ℤ) :
      fieldMap f.s (GenericLaurent.torusMon ℂ 0 u) = ∏ i, coord i ^ u i := by
    have he : GenericLaurent.torusMon ℂ 0 u = vecMon u 1 1 := by rw [phase_eq]; rfl
    rw [he,field_vec,map_one,one_mul,zpow_one]
  simp only [Function.comp_apply,rows,map_sum,map_mul,AlgHom.commutes,h,LocalFrame.pullback,
    pow_one,coord,pol]

theorem image_split {I : Type} [Fintype I] (w : I → Fin s → ℤ) (A : Fin J → I → Fin d → ℂ)
    (N : ℕ) :
    fieldMap s ∘ splitRows w N A 0 = Coeff.family w A N := by
  funext j
  simp only [Function.comp_apply,splitRows,map_sum,map_add,field_vec,zpow_natCast,
    Pi.zero_apply,map_zero,zero_mul,add_zero,Coeff.family,expansion]

theorem row_identity {I : Type} [Fintype I] (f : LocalFrame a K)
    (P : Projection.Split (f.W c) d l) (w : I → Fin f.s → ℤ) (A : Fin J → I → Fin d → ℂ)
    (he : f.pullback P.π c 1 = Coeff.family w A 1) :
    rows f P = splitRows w 1 A 0 := by
  have hi : Function.Injective (fieldMap f.s) :=
    (FreeClosure.emb_inj _).comp (torusEquiv f.s).injective
  funext j
  exact hi (congrFun ((row_image f P).trans (he.trans (image_split w A 1).symm)) j)

end RPH.SimplePrime
