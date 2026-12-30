module

public import RPH.FreeClosureTorus

@[expose] public section


/-! Injectivity of the common power substitution on the localized torus. -/
noncomputable section
open scoped Classical
open MvPolynomial
namespace RPH.Sparse
open FreeClosure

theorem power_injective {s : ℕ} (n : ℕ) (hn : 0 < n) :
    Function.Injective (atUnits (fun i : Fin s => Y i ^ n)) := by
  let f := atUnits (fun i : Fin s => Y i ^ n)
  let j := algebraMap (Params s ℂ) (A s)
  have hj : Function.Injective j := IsLocalization.injective (A s) (den_le s)
  have he : f.toRingHom.comp j = j.comp (expand n).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro c
      change f (algebraMap ℂ (A s) c) = j (expand n (C c))
      rw [AlgHom.commutes,expand_C]
      rfl
    intro i
    change (↑(push f (Y i)) : A s) = j (expand n (X i))
    rw [expand_X,map_pow,show push f (Y i) = Y i ^ n from atUnits_Y _ i,Units.val_pow_eq_pow_val]
    rfl
  apply (injective_iff_map_eq_zero f).mpr
  intro p hp
  obtain ⟨⟨u,v⟩,hu⟩ := IsLocalization.surj (Submonoid.powers (den s)) p
  change p * j v.val = j u at hu
  have h : f.toRingHom.comp j u = 0 := by
    change f (j u) = 0
    rw [← hu,map_mul,hp,zero_mul]
  rw [he] at h
  change j (expand n u) = 0 at h
  have h' : u = 0 := (map_eq_zero_iff _ (expand_injective hn)).mp ((map_eq_zero_iff j hj).mp h)
  rw [h',map_zero] at hu
  exact (mul_eq_zero.mp hu).resolve_right (IsLocalization.map_units (A s) v).ne_zero

end RPH.Sparse
