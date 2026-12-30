module

public import RPH.FinitePrimeKernel
public import RPH.FiniteSquares
public import Mathlib.Algebra.CharP.Frobenius

@[expose] public section


/-! Correctness of the modular quintic test. Slot bounds are proved
before reading the packed integers as coefficients in a field. -/
open RPH.FinitePrimeKernel
noncomputable section
namespace RPH.FinitePrimeSound
variable {p : ℕ} {L : Type} [CommRing L]

def pack (v : V) := v.a+4294967296*(v.b+4294967296*(v.c+4294967296*(v.d+4294967296*v.e)))
def bounded (v : V) (k : ℕ) := v.a < k ∧ v.b < k ∧ v.c < k ∧ v.d < k ∧ v.e < k
def tame (v : V) := v.a ≤ 90001 ∧ v.b ≤ 180001 ∧ v.c ≤ 270001 ∧
  v.d ≤ 360001 ∧ v.e ≤ 450001
def val (v : V) (z : L) := (v.a:L) + v.b*z + v.c*z^2 + v.d*z^3 + v.e*z^4

theorem digits_pack {v : V} (h : bounded v 4294967296) (p : ℕ) :
    digits p (pack v) = v.res p := by
  unfold bounded at h
  simp only [digits,pack,V.res,V.mk.injEq]
  refine ⟨?_,?_,?_,?_,?_⟩ <;> apply congrArg (·%p) <;> omega

theorem res_bounded (v : V) (hp : 0 < p) : bounded (v.res p) p :=
  ⟨Nat.mod_lt _ hp,Nat.mod_lt _ hp,Nat.mod_lt _ hp,Nat.mod_lt _ hp,Nat.mod_lt _ hp⟩

theorem val_res (v : V) (z : L) (p : ℕ) [CharP L p] : val (v.res p) z = val v z := by
  simp only [val,V.res,← CharP.natCast_eq_natCast_mod L p]

def rotate (p : ℕ) (f v : V) : V :=
  let t := v.e%p
  ⟨t*(p-f.a),v.a+t*(p-f.b),v.b+t*(p-f.c),v.c+t*(p-f.d),v.d+t*(p-f.e)⟩

theorem rotate_tame (hp : 0 < p) (hc : p < 300) (f v : V) (h : tame v) :
    tame (rotate p f v) := by
  have hb (x : ℕ) : v.e % p * (p-x) ≤ 90000 :=
    Nat.mul_le_mul ((Nat.mod_lt _ hp).le.trans hc.le) ((Nat.sub_le _ _).trans hc.le)
  unfold tame at h ⊢
  simp only [rotate]
  have h₁ := hb f.a
  have h₂ := hb f.b
  have h₃ := hb f.c
  have h₄ := hb f.d
  have h₅ := hb f.e
  omega

theorem rotate_pack (p : ℕ) (f v : V) (h : tame v) :
    Xmul p (code p f) (pack v) = pack (rotate p f v) := by
  unfold tame at h
  have hi : pack v / 340282366920938463463374607431768211456 = v.e := by unfold pack;omega
  have hlo : pack v % 340282366920938463463374607431768211456 =
      v.a+4294967296*(v.b+4294967296*(v.c+4294967296*v.d)) := by unfold pack;omega
  rw [Xmul,hi,hlo]
  simp only [code,pack,rotate]
  ring

theorem rotate_val [CharP L p] {f : V} (hf : bounded f p)
    {z : L} (hz : z^5 + val f z = 0) (v : V) :
    val (rotate p f v) z = val v z * z := by
  have hb (a : ℕ) (h : a < p) : ((p-a:ℕ):L) = -(a:L) := by
    rw [Nat.cast_sub h.le,CharP.cast_eq_zero L p,zero_sub]
  rcases hf with ⟨ha,hb',hc,hd,he⟩
  simp only [val,rotate,Nat.cast_add,Nat.cast_mul,hb _ ha,hb _ hb',hb _ hc,hb _ hd,hb _ he,
    ← CharP.natCast_eq_natCast_mod L p]
  unfold val at hz
  linear_combination -(v.e : L) * hz

theorem power_ok [CharP L p] (hp : 0 < p) (hc : p < 300)
    {f : V} (hf : bounded f p) {z : L} (hz : z^5 + val f z = 0) (n : ℕ) :
    ∃ v : V, power p (code p f) n = pack v ∧ tame v ∧ val v z = z^n := by
  induction n with
  | zero => exact ⟨⟨1,0,0,0,0⟩,rfl,by simp [tame],by simp [val]⟩
  | succ n ih =>
    obtain ⟨v,hv,ht,he⟩ := ih
    refine ⟨rotate p f v,?_,rotate_tame hp hc f v ht,?_⟩
    · change Xmul p _ (power p _ n) = _
      rw [hv,rotate_pack p f v ht]
    · rw [rotate_val hf hz,he,pow_succ]

def combine (v a b c d : V) : V :=
  ⟨v.a+v.b*a.a+v.c*b.a+v.d*c.a+v.e*d.a,
   v.b*a.b+v.c*b.b+v.d*c.b+v.e*d.b,
   v.b*a.c+v.c*b.c+v.d*c.c+v.e*d.c,
   v.b*a.d+v.c*b.d+v.d*c.d+v.e*d.d,
   v.b*a.e+v.c*b.e+v.d*c.e+v.e*d.e⟩

theorem combine_pack (v a b c d : V) :
    blend v (pack a) (pack b) (pack c) (pack d) = pack (combine v a b c d) := by
  simp only [combine,pack,blend]
  ring

theorem combine_bound {v a b c d : V} (hc : p < 300) (hv : bounded v p)
    (ha : tame a) (hb : tame b) (hc' : tame c) (hd : tame d) :
    bounded (combine v a b c d) 4294967296 := by
  have h {x y : ℕ} (hx : x < p) (hy : y ≤ 450001) : x*y ≤ 135000300 :=
    Nat.mul_le_mul (hx.le.trans hc.le) hy
  unfold tame at ha hb hc' hd
  rcases hv with ⟨hv₁,hv₂,hv₃,hv₄,hv₅⟩
  have hh (i j k t : ℕ) (hi : i ≤ 450001) (hj : j ≤ 450001) (hk : k ≤ 450001) (ht : t ≤ 450001) :
      v.b*i + v.c*j + v.d*k + v.e*t < 4294967296 := by
    have h₁ := h hv₂ hi
    have h₂ := h hv₃ hj
    have h₃ := h hv₄ hk
    have h₄ := h hv₅ ht
    omega
  refine ⟨?_,hh _ _ _ _ (by omega) (by omega) (by omega) (by omega),
    hh _ _ _ _ (by omega) (by omega) (by omega) (by omega),
    hh _ _ _ _ (by omega) (by omega) (by omega) (by omega),
    hh _ _ _ _ (by omega) (by omega) (by omega) (by omega)⟩
  simp only [combine]
  have h₁ := h hv₂ (show a.a ≤ 450001 by omega)
  have h₂ := h hv₃ (show b.a ≤ 450001 by omega)
  have h₃ := h hv₄ (show c.a ≤ 450001 by omega)
  have h₄ := h hv₅ (show d.a ≤ 450001 by omega)
  omega

theorem combine_val (v a b c d : V) (z : L) :
    val (combine v a b c d) z =
      v.a+v.b*val a z+v.c*val b z+v.d*val c z+v.e*val d z := by
  simp only [val,combine,Nat.cast_add,Nat.cast_mul]
  ring

theorem frob_ok [CharP L p] [Fact (Nat.Prime p)] (hc : p < 300)
    {f : V} (hf : bounded f p) {z : L} (hz : z^5 + val f z = 0) (m : ℕ) :
    val (digits p (frob p (code p f) m)) z = val (digits p m) z ^ p := by
  have hp := (Fact.out : Nat.Prime p).pos
  have hv : bounded (digits p m) p :=
    ⟨Nat.mod_lt _ hp,Nat.mod_lt _ hp,Nat.mod_lt _ hp,Nat.mod_lt _ hp,Nat.mod_lt _ hp⟩
  obtain ⟨a,ha,ha',ea⟩ := power_ok hp hc hf hz p
  obtain ⟨b,hb,hb',eb⟩ := power_ok hp hc hf hz (2*p)
  obtain ⟨c,hc₁,hc',ec⟩ := power_ok hp hc hf hz (3*p)
  obtain ⟨d,hd,hd',ed⟩ := power_ok hp hc hf hz (4*p)
  rw [frob,ha,hb,hc₁,hd,combine_pack,digits_pack (combine_bound hc hv ha' hb' hc' hd'),
    val_res,combine_val,ea,eb,ec,ed]
  conv_rhs => rw [← frobenius_def]
  simp only [val,map_add,map_mul,map_natCast,map_pow]
  simp only [frobenius_def,← pow_mul,Nat.mul_comm p]

theorem iterate_ok [CharP L p] [Fact (Nat.Prime p)] (hc : p < 300)
    {f : V} (hf : bounded f p) {z : L} (hz : z^5 + val f z = 0) (m : ℕ) :
    val (digits p (FinitePrimeKernel.iterate p (code p f) m)) z = z^(p^m) := by
  induction m with
  | zero =>
    change val (digits p (pack x)) z = _
    rw [digits_pack (v := x) (by simp [bounded,x]),val_res]
    simp [x,val]
  | succ m ih =>
    change val (digits p (frob p (code p f) (FinitePrimeKernel.iterate p (code p f) m))) z = _
    rw [frob_ok hc hf hz,ih,← pow_mul,pow_succ]

end RPH.FinitePrimeSound
