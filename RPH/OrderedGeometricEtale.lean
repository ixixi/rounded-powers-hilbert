module

public import RPH.OrderedGeometricCharts
public import RPH.OrderedGeometricAvoid

@[expose] public section


/-! Finite étaleness on the actual geometric open and the full functor
of points of that same open. -/
noncomputable section
open Polynomial
namespace RPH.Ordered.Geometric
open Family FreeClosure
variable {s N : ℕ} {B D : Type} [CommRing B] [CommRing D] [Algebra D B]
  {i : Params s ℂ →+* D} {u : A s →+* B} {l : ℂˣ}

theorem regular_map (b : Bool) (N : ℕ) {Z : Type} [CommRing Z] (φ : D →+* Z) (z : Fin s → Z) :
    regularRule b ((ordinary s).map i) s N φ z ↔
      regularRule b (ordinary s) s N (φ.comp i) z := by
  simp only [regularRule,Free,Orders,Pair,map_map]

theorem product_map (N : ℕ) (l ρ : ℂˣ) {Z : Type} [CommRing Z] (φ : D →+* Z)
    (z : Fin (s+1) → Z) :
    Product ((fixed s ↑(ρ^N)).map i) (s+1) N (Units.map i.toMonoidHom (fullProduct s l ρ)) φ z ↔
    Product (fixed s ↑(ρ^N)) (s+1) N (fullProduct s l ρ) (φ.comp i) z := by
  simp only [Product,Free,Orders,map_map]; rfl

theorem regular_etale [IsDomain D] [CharZero D] (b : Bool) (hs : 0 < s)
    (hn : 0 < N) (hl : l^N = -1)
    (sq : Square (params (topE s (project b N ∘ @Y s))) i u (algebraMap D B))
    (hu : IsUnit (i (avoid b (ordinary s)))) :
    Models (regularRule b ((ordinary s).map i) s N) (u ∘ scaled l Y) ∧
      Algebra.Etale D B ∧ Module.Finite D B := by
  have ho := Joint.shape (R := Params s ℂ) hs MvPolynomial.X
  have hm : (ordinary s).Monic := ho.1
  have hd : ((ordinary s).map i).natDegree = s := (hm.natDegree_map _).trans ho.2
  obtain ⟨hp,hc⟩ := (avoid_iff b hm i).mp hu
  have hx := sq.models (G := regularRule b ((ordinary s).map i) s N)
    (ordinary_presented b hn hl s) (fun _ _ φ z => regular_map b N φ z) (by
      intro Z _ φ z hz
      cases b
      · exact unit_lift hz hn hc
      · exact ((pair_ring hn).mp hz).1)
  refine ⟨hx,transfer_etale hx ?_⟩
  cases b
  · exact free_etale (hm.map _) hd hp hc hn (is_unit_nat i hn)
  · simp only [ite_true] at hc
    exact pair_etale (hm.map _) hd hp hc.1 hc.2 hn (is_unit_nat i hn)

theorem prescribed_constant (s : ℕ) (hl : l^N = -1) (ρ : ℂˣ) :
    (fixed s ↑(ρ^N)).eval 0 = (-1 : Params s ℂ)^(s+1) * (fullProduct s l ρ).val^N := by
  have h : (-1 : ℂ)^(s+1) * ((↑(l^(s+1)*ρ) : ℂ)^N) = (↑(ρ^N) : ℂ) := by
    rw [← Units.val_pow_eq_pow_val,mul_pow,pow_right_comm,hl,Units.val_mul,
      Units.val_pow_eq_pow_val,Units.val_neg,Units.val_one,← mul_assoc,← mul_pow,
      neg_mul_neg,one_mul,one_pow,one_mul]
  rw [fixed_zero,← h,map_mul,map_pow,map_neg,map_one,map_pow]
  rfl

theorem prescribed_etale [IsDomain D] [CharZero D] (hn : 0 < N) (hl : l^N = -1)
    (ρ : ℂˣ) (e : Fin (s+1) ≃ Index s)
    (sq : Square (params (topE s (prodVars s N ρ))) i u (algebraMap D B))
    (hu : IsUnit (i (avoid false (fixed s ↑(ρ^N))))) :
    Models (Product ((fixed s ↑(ρ^N)).map i) (s+1) N (Units.map i.toMonoidHom (fullProduct s l ρ)))
      (u ∘ (scaled l (lifted s ρ) ∘ e)) ∧ Algebra.Etale D B ∧ Module.Finite D B := by
  have ho := Joint.shape (R := Params s ℂ) (Nat.succ_pos s)
    (Fin.snoc MvPolynomial.X (MvPolynomial.C ↑(ρ^N)))
  have hm : (fixed s ↑(ρ^N)).Monic := ho.1
  have hd : ((fixed s ↑(ρ^N)).map i).natDegree = s+1 := (hm.natDegree_map _).trans ho.2
  obtain ⟨hp,hc⟩ := (avoid_iff false hm i).mp hu
  have hx := sq.models (G := Product ((fixed s ↑(ρ^N)).map i) (s+1) N
    (Units.map i.toMonoidHom (fullProduct s l ρ))) (product_presented hl ρ e)
    (fun _ _ φ z => product_map N l ρ φ z)
    (fun _ _ _ _ hz => unit_lift hz.1 hn hc)
  refine ⟨hx,transfer_etale hx (product_etale (hm.map _) hd hp ?_ hn (is_unit_nat i hn))⟩
  rw [← map_zero i,eval_map_apply,prescribed_constant s hl ρ,map_mul,map_pow,map_neg,map_one,map_pow]
  rfl

end RPH.Ordered.Geometric
