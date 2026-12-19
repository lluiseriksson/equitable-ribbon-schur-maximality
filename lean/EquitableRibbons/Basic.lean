namespace EquitableRibbons

/-- Sum of squared entries for a triple, used as primary potential for n=2 and m=4. -/
def sqSum3 (a b c : Nat) : Nat := a * a + b * b + c * c

/-- Sum of squared entries for a quadruple, used as primary potential for n=3 and m=5. -/
def sqSum4 (a b c d : Nat) : Nat := a * a + b * b + c * c + d * d

/-- L1 potential on a list of integer prefix sums. -/
def l1Psi : List Int → Nat
  | [] => 0
  | x :: xs => x.natAbs + l1Psi xs

/-- Update a single entry of a list at index `i`. -/
def listUpdate {α : Type} : List α → Nat → (α → α) → List α
  | [], _, _ => []
  | x :: xs, 0, f => f x :: xs
  | x :: xs, i + 1, f => x :: listUpdate xs i f

/-- Binary cell-transfer condition for adjacent swap delta . 1 . 0 . gamma <=_s delta . 0 . 1 . gamma,
    translating Theorem 3.1 of Tom and van Willigenburg (EJC 2018) to binary words (0 <-> a, 1 <-> a'). -/
def prefixDiffOk : List Nat → List Nat → Int → Bool
  | [], _, _ => true
  | _, [], _ => true
  | d :: ds, g :: gs, acc =>
      let acc' := acc + (d : Int) - (g : Int)
      (acc' ≥ 0) && prefixDiffOk ds gs acc'

def prefixDiffStrictLast : List Nat → List Nat → Int → Bool
  | _, [], _ => false
  | [], _, _ => false
  | d :: _ds, [g], acc => (acc + (d : Int) - (g : Int)) > 0
  | d :: ds, g :: gs, acc =>
      let acc' := acc + (d : Int) - (g : Int)
      (acc' ≥ 0) && prefixDiffStrictLast ds gs acc'

def cellTrOk (delta gamma : List Nat) : Bool :=
  let ds := delta.reverse
  if gamma.length ≥ ds.length then
    prefixDiffOk ds gamma 0
  else if gamma.length > 0 then
    prefixDiffStrictLast ds gamma 0
  else
    false

/-- Exact binary representation of P_{R,S} for R = n+m, S = R*a - m + 1 via Lemma 1.6. -/
def boxDiagWord (n m : Nat) : List Nat :=
  let R := n + m
  (List.range R).map fun idx =>
    let i := idx + 1
    -- i is in {ceil(t*R/(n+1)) : t in Z} iff floor(((i-1)*(n+1))/R) < floor((i*(n+1))/R)
    if ((i - 1) * (n + 1)) / R < (i * (n + 1)) / R then
      if i == R then 0 else 1
    else
      0

end EquitableRibbons