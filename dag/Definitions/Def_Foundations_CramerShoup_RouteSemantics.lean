import Definitions.Def_Foundations_CramerShoup_Router

/-!
# Semantics of tuple routing

A routing instruction records its register transformation and the precondition
for running it. Sequential composition propagates both through the store.
-/

namespace Foundations.CSM
open SigabaNeo SigabaNeo.Tape SigabaNeo.Lattices.Algo Cslib Turing
open SigabaNeo.Tape.Prog
open ElGamalM

def peel : List Bool → List Bool × List Bool
  | false :: tail => ([],tail)
  | true :: b :: tail => let p := peel tail; (b::p.1,p.2)
  | _ => ([],[])

theorem peel_frame (x tail : List Bool) : peel (MultiTapeTM.frame x ++ tail) = (x,tail) := by
  induction x with
  | nil => rfl
  | cons b x ih =>
    change ((b :: (peel (MultiTapeTM.frame x ++ tail)).1), (peel (MultiTapeTM.frame x ++ tail)).2) = _
    rw [ih]

theorem peel_single (x : List Bool) : peel (MultiTapeTM.frame x) = (x,[]) := by
  simpa using peel_frame x []

structure Move (n : ℕ) where
  block : Route n
  act : Store 42 → Store 42
  ready : Store 42 → Prop
  law : ∀ s, ready s → run block.prog s = act s

namespace Move
variable {n : ℕ}

def seq (a b : Move n) : Move n where
  block := a.block.seq b.block
  act s := b.act (a.act s)
  ready s := a.ready s ∧ b.ready (a.act s)
  law s h := by rw [Route.seq, run_seq, a.law s h.1, b.law _ h.2]

def read (o i : Fin 42) (hoi : o ≠ i) (ho : o ≠ 41) (hi : i ≠ 41) : Move n where
  block := Route.read o i
  act s := Function.update (Function.update s o (peel (s i)).1) i (peel (s i)).2
  ready s := s i = MultiTapeTM.frame (peel (s i)).1 ++ (peel (s i)).2 ∧
    s o = [] ∧ s 41 = [] ∧ (peel (s i)).1.length < n
  law s h := Route.run_read hoi ho hi s _ _ h.1 h.2.1 h.2.2.1 h.2.2.2

def write (o i : Fin 42) (hoi : o ≠ i) : Move n where
  block := Route.write o i
  act s := Function.update (Function.update s o (s o ++ MultiTapeTM.frame (s i))) i []
  ready s := (s i).length ≤ n
  law s h := Route.run_write hoi s _ _ rfl rfl h

def copy (o i : Fin 42) : Move n where
  block := Route.copy o i
  act s := Function.update s o (s i)
  ready _ := True
  law s _ := Route.run_copy o i s rfl

def literal (o : Fin 42) (w : List Bool) : Move n where
  block := Route.literal o w
  act s := Function.update s o w
  ready s := s o = [] ∧ w.length ≤ n
  law s h := Route.run_literal o s w h.2 h.1

def clear (o : Fin 42) : Move n where
  block := Route.clear o
  act s := Function.update s o []
  ready _ := True
  law _ _ := rfl

noncomputable def machine (C : CramerShoup.Comp) (m : Move (Nb C)) : Machine := m.block.machine C

theorem run_machine (C : CramerShoup.Comp) (m : Move (Nb C)) (x : List Bool) (hx : x.length ≤ nn C)
    (h : m.ready (inputStore 0 x)) :
    (m.machine C).run x = PMF.pure (m.act (inputStore 0 x) 1) := by
  rw [machine, Route.run_machine_le C m.block hx, m.law _ h]

end Move

/-- Extract the sole output field of an arbitrary component. Invalid output words decode to the empty word. -/
def unboxRoute (C : CramerShoup.Comp) : Route (Nb C) :=
  (Route.copy 30 0).seq (Route.decode.seq (Route.copy 1 31))

noncomputable def unboxM (C : CramerShoup.Comp) : Machine := (unboxRoute C).machine C

theorem run_unboxM (C : CramerShoup.Comp) (x : List Bool) (h : x.length ≤ Nb C) :
    (unboxM C).run x = PMF.pure (StreamCipher.dec1 x) := by
  have hx : x.length ≤ nn C := by unfold nn; omega
  rw [unboxM, Route.run_machine_le C _ hx]
  simp only [unboxRoute, Route.seq, run_seq, Route.copy, run_prim, Prim.apply, Function.update_self]
  rw [Route.decode_out] <;> simp [inputStore, h]

theorem cost_unboxM (C : CramerShoup.Comp) (t : ℕ) : (unboxM C).cost ≤ KMX * X C t ^ 4 :=
  Route.cost C t _ (by change 27 ≤ 1000; decide)

end Foundations.CSM
