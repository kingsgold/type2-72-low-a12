import Init

/- Rank-11 projection on twelve cycles, with the fixed dodecad in the code.
   A nonconstant even support t has two fixed lifts (h,12-h), neither 0 nor
   12.  Pairing t with its complement leaves one baseline and at most one
   alternative.  Here we verify the integer reduction, not the orbit library. -/
namespace FrameBound

theorem nonconstant_options (t h : Nat) (even : t % 2 = 0)
    (pos : 0 < h) (proper : h < 12) (typeII : (5*t+h) % 4 = 0) :
    (t % 4 = 0 ∧ (h = 4 ∨ h = 8)) ∨
    (t % 4 = 2 ∧ (h = 2 ∨ h = 6 ∨ h = 10)) := by omega

def cost (f : Nat → Nat) (h : Nat) := f h + f (12 - h)

theorem complement (f : Nat → Nat) (h : Nat) (le : h ≤ 12) :
    cost f (12-h) = cost f h := by
  unfold cost
  rw [show 12 - (12 - h) = h by omega, Nat.add_comm]

-- The complement uses the SAME choice of {2,10} versus {6,6}.
theorem delta (t h : Nat) (even : t % 2 = 0) (pos : 0 < h) (proper : h < 12)
    (typeII : (5*t+h) % 4 = 0) (f g : Nat → Nat) :
    let actual := cost f h + cost g (12-h)
    let first := if t % 4 = 0 then cost f 4 + cost g 4 else cost f 6 + cost g 6
    let second := if t % 4 = 0 then first else cost f 2 + cost g 2
    (actual = first ∨ actual = second) ∧ min first second ≤ actual := by
  dsimp only
  rw [complement g h (by omega)]
  rcases nonconstant_options t h even pos proper typeII with ⟨ht, rfl|rfl⟩ | ⟨ht, rfl|rfl|rfl⟩ <;>
    simp [ht, cost, Nat.add_comm, Nat.add_left_comm] <;> omega

-- Summing independent minima is admissible even when the 66 pair choices
-- are coupled by the frame. Use signed differences; never subtract in Nat.
structure Choice where
  a : Nat
  b : Nat
  selected : Bool

def actual (c : Choice) := if c.selected then c.b else c.a
def addend (c : Choice) : Int := if c.selected then (c.b : Int) - c.a else 0

theorem sum_delta (xs : List Choice) :
    ((xs.map actual).sum : Int) = ((xs.map Choice.a).sum : Int) + (xs.map addend).sum ∧
    (xs.map (fun x => min x.a x.b)).sum ≤ (xs.map actual).sum := by
  induction xs with
  | nil => simp
  | cons c rest ih =>
    cases h : c.selected <;> simp only [List.map_cons, List.sum_cons] <;>
      simp only [actual, addend, h, Bool.false_eq_true, ↓reduceIte] at * <;> omega

theorem cap (x y : Nat) :
    min 337 (x+y) = min 337 (min 337 x + min 337 y) := by omega

theorem reject (xs : List Choice) (limit : Nat)
    (bad : limit < (xs.map (fun x => min x.a x.b)).sum) :
    limit < (xs.map actual).sum := Nat.lt_of_lt_of_le bad (sum_delta xs).2

end FrameBound

#print axioms FrameBound.nonconstant_options
#print axioms FrameBound.complement
#print axioms FrameBound.delta
#print axioms FrameBound.sum_delta
#print axioms FrameBound.cap
#print axioms FrameBound.reject
