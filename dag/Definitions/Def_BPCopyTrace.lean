import Definitions.Def_WE_CircuitSAT

namespace AdvancedEncryption.WE.BPCopyTrace

open SigabaNeo
abbrev Row := Bool × Bool × Bool
abbrev GateClaim := (Nat × Nat) × Bool

/-- Each row has separate left, right, and output bits. The last component pins the final wire. -/
def occurrences : List GateClaim → List Bool → Bool → List Row × Bool
  | [], _, last => ([], last)
  | (g, z) :: gs, wires, _ =>
    let tail := occurrences gs (wires ++ [z]) z
    ((wires.getD g.1 true, wires.getD g.2 true, z) :: tail.1, tail.2)

/-- The primary-input header retains even unused primary inputs. -/
def address (x : List Bool) (ys : List GateClaim) : List Bool × List Row × Bool :=
  (x, occurrences ys (true :: x) true)

/-- The oblivious program checks one local triple at a time, then the output pin. -/
def accepts (a : List Row × Bool) : Prop :=
  (∀ r ∈ a.1, r.2.2 = !(r.1 && r.2.1)) ∧ a.2 = true

theorem recover (ys : List GateClaim) (wires : List Bool) (last : Bool) :
    (occurrences ys wires last).1.map (fun r => r.2.2) = ys.map Prod.snd := by
  induction ys generalizing wires last with
  | nil => rfl
  | cons head ys ih =>
    rcases head with ⟨g,z⟩
    simp [occurrences, ih]

theorem accepts_cons (g : Nat × Nat) (z : Bool) (ys : List GateClaim) (wires : List Bool) (last : Bool) :
    accepts (occurrences ((g,z)::ys) wires last) ↔
    z = !(wires.getD g.1 true && wires.getD g.2 true) ∧
      accepts (occurrences ys (wires ++ [z]) z) := by
  simp [accepts, occurrences, and_assoc]

theorem sound (ys : List GateClaim) (wires : List Bool) (last : Bool)
    (h : accepts (occurrences ys wires last)) :
    ((ys.map Prod.fst).foldl estep (wires, last)).2 = true := by
  induction ys generalizing wires last with
  | nil => exact h.2
  | cons head ys ih =>
    rcases head with ⟨g,z⟩
    obtain ⟨hz,ht⟩ := (accepts_cons g z ys wires last).mp h
    subst z
    exact ih _ _ ht

def honest : GateList → List Bool → Bool → List GateClaim
  | [], _, _ => []
  | g::gs, wires, last =>
    let s := estep (wires,last) g
    (g,s.2)::honest gs s.1 s.2

theorem honest_gates (gs : GateList) (wires : List Bool) (last : Bool) :
    (honest gs wires last).map Prod.fst = gs := by
  induction gs generalizing wires last with
  | nil => rfl
  | cons g gs ih => simp [honest, ih]

theorem honest_accepts (gs : GateList) (wires : List Bool) (last : Bool) :
    accepts (occurrences (honest gs wires last) wires last) ↔
    (gs.foldl estep (wires,last)).2 = true := by
  induction gs generalizing wires last with
  | nil => simp [honest, accepts, occurrences]
  | cons g gs ih =>
    simp only [honest, accepts_cons, estep, true_and, List.foldl_cons]
    exact ih _ _

/-- Nearest rounding on canonical nonnegative representatives; the instances below have no ties. -/
def roundMod (x q p : Nat) : Nat := ((2 * (x % q) * p + q) / (2 * q)) % p

/-- One scalar Figure 2 coordinate with zero input tag and zero PRF offset. -/
def scalarStep (a s : Nat) : Nat := roundMod (15 - roundMod (s * a) 45 15) 15 5

end AdvancedEncryption.WE.BPCopyTrace
