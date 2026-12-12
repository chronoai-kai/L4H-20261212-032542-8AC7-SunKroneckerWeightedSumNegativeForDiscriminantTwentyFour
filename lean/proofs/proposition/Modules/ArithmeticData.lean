import Mathlib.Init

def chi24 (n : Nat) : Int :=
  let r := n % 24
  if r = 1 ∨ r = 5 ∨ r = 19 ∨ r = 23 then 1
  else if r = 7 ∨ r = 11 ∨ r = 13 ∨ r = 17 then -1
  else 0

def chiPrefix (n : Nat) : Int :=
  let r := n % 24
  if 1 ≤ r ∧ r ≤ 4 then 1
  else if r = 5 ∨ r = 6 then 2
  else if 7 ≤ r ∧ r ≤ 10 then 1
  else if 13 ≤ r ∧ r ≤ 16 then -1
  else if r = 17 ∨ r = 18 then -2
  else if 19 ≤ r ∧ r ≤ 22 then -1
  else 0

def coprimeSixPrefix (n : Nat) : Nat :=
  2 * (n / 6) + (if 1 ≤ n % 6 then 1 else 0) + (if 5 ≤ n % 6 then 1 else 0)

def balancedSum (term : Nat → Int) : Nat → Nat → Nat → Int
  | 0, start, count => if count = 0 then 0 else term (start + 1)
  | fuel + 1, start, count =>
      if count ≤ 1 then
        if count = 0 then 0 else term (start + 1)
      else
        let half := count / 2
        balancedSum term fuel start half +
          balancedSum term fuel (start + half) (count - half)

def weightedTerm (weight : Int) (value : Unit → Int) : Int :=
  if weight = 0 then 0 else weight * value ()

def hyperbolaSum (n : Nat) (value : Nat → Int) : Int :=
  let pivot := max 1 n.sqrt
  let small (d : Nat) := weightedTerm (chi24 d) (fun _ => value (n / d))
  let large (q : Nat) :=
    weightedTerm (chiPrefix (n / q) - chiPrefix (max pivot (n / (q + 1)))) (fun _ => value q)
  balancedSum small 13 1 (pivot - 1) + balancedSum large 13 0 (n / (pivot + 1))
