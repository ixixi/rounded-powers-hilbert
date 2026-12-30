module

@[expose] public section
/-! The modular checker uses fixed-size base-2^32 slots. Each slot of
a reduced power is bounded by 5*300^2+1. A Frobenius step forms a
linear combination with five scalar coefficients below 300, so no
carry can enter the next slot. -/
noncomputable section
namespace RPH.FinitePrimeKernel
def value (m : Nat) : Nat := 3^m / 2^m

def primes : List Nat := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293]

structure V where
  a : Nat
  b : Nat
  c : Nat
  d : Nat
  e : Nat
deriving BEq

def x : V := ⟨0,1,0,0,0⟩
def V.res (v : V) (p : Nat) : V := ⟨v.a%p,v.b%p,v.c%p,v.d%p,v.e%p⟩
def coeffs (m : Nat) : V := ⟨value (5*m),value (4*m),value (3*m),value (2*m),value m⟩

def linear (p : Nat) (f : V) (t : Nat) :=
  (((((t + f.e)*t + f.d)*t + f.c)*t + f.b)*t + f.a) % p == 0

def digits (p : Nat) (n : Nat) : V :=
  ⟨n%4294967296%p,(n/4294967296)%4294967296%p,
    (n/18446744073709551616)%4294967296%p,
    (n/79228162514264337593543950336)%4294967296%p,
    (n/340282366920938463463374607431768211456)%4294967296%p⟩

def code (p : Nat) (f : V) : Nat :=
  (p-f.a)+4294967296*((p-f.b)+4294967296*((p-f.c)+4294967296*((p-f.d)+4294967296*(p-f.e))))

def Xmul (p f v : Nat) : Nat :=
  (v%340282366920938463463374607431768211456)*4294967296 +
    ((v/340282366920938463463374607431768211456)%p)*f

def power (p f : Nat) : Nat → Nat := Nat.rec 1 (fun _ t => Xmul p f t)

def blend (v : V) (a b c d : Nat) : Nat :=
  v.a+v.b*a+v.c*b+v.d*c+v.e*d

def frob (p f v : Nat) :=
  blend (digits p v) (power p f p) (power p f (2*p)) (power p f (3*p)) (power p f (4*p))

def iterate (p f : Nat) : Nat → Nat := Nat.rec 4294967296 (fun _ t => frob p f t)

def witness (g : V) (p : Nat) (n : Nat) :=
  let f := g.res p
  (Nat.rec true (fun t h => !linear p f t && h) p) && (digits p (iterate p (code p f) n) == x)

def cert (m : Nat) (n : Nat) := primes.find? (fun p => witness (coeffs m) p n)
def both (m : Nat) := (cert m 5,cert m 6)

def validRow (m p q : Nat) : Bool :=
  (cert m 5 == some p) && (cert m 6 == some q) &&
  (if m == 1 then p == 2 && q == 5 else true) &&
  (p < 271) && (if m == 3841 then q == 271 else q < 271)

def scan (m : Nat) : List (Nat × Nat) → Bool
  | [] => true
  | (p,q)::rest => validRow m p q && scan (m+1) rest

def block (i : Nat) (rows : List (Nat × Nat)) : Bool :=
  rows.length == 200 && scan (200*i+1) rows

end RPH.FinitePrimeKernel
