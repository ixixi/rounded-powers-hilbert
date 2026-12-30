module

public import RPH.OrderedSmallFieldCover

@[expose] public section


/-! Every coefficient comparison gives pullbacks of the represented
ordered covers on all three sides of the triangle of constants. -/
noncomputable section
namespace RPH.Ordered.SmallField
open Geometric Polynomial
variable {d s : ℕ} {K S ι : Type} [Field K] [Field S]

def Pulls (σ : K →+* S) (r : MvPolynomial ι K) (t : MvPolynomial ι S) : Prop :=
  ∃ b : Away r →+* Away t, Square (MvPolynomial.map σ)
    (algebraMap (MvPolynomial ι K) (Away r)) (algebraMap (MvPolynomial ι S) (Away t)) b ∧ Extends b

theorem compare_covers {hd : d ≤ s} {j : Params d ℂ →+* S} {u : K →+* S} {σ : S →+* ℂ}
    {b : Bool} {P : (Params s ℂ)[X]} {Q : (Residual d s K)[X]} (h : Comparison hd j u σ b P Q) :
    let r := avoid b Q
    let t := freeze hd j (avoid b P)
    let v := avoid b (Q.map (MvPolynomial.map (σ.comp u)))
    Pulls u r t ∧ Pulls (σ.comp u) r v ∧ Pulls σ t v := by
  obtain ⟨_,_,_,_,hs,hc,he⟩ := h
  exact ⟨open_cover hs,open_cover hc,open_cover he⟩

end RPH.Ordered.SmallField
