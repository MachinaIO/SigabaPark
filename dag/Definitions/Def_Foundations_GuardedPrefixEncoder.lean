import Definitions.Def_Foundations_GuardedPrefixPacket

/-! One tape machine encodes a runtime query, scans its serialized history and emits the routing packet. -/
namespace Foundations.GuardedPrefixEncoder
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib Turing GlueP GGMHM ElGamalM
open GuardedPrefixHistory (history bit)
open GuardedPrefixTape (W)

def dup (C : ℕ) : Prog 42 := .prim (.copy 4 2) ⨾ frmL 41 (C+1) [4,1,2,3]
def order (C : ℕ) := frmL (41 : Fin 42) (C+1) [2,3,1,4]
noncomputable def before (C : ℕ) := parseM [1,2,3] (dup C) (C+2) (8*C+8)
noncomputable def after (C : ℕ) := parseM [1,2,3,4] (order C) (C+2) (8*C+8)
noncomputable def machine (B t C : ℕ) (E : Machine) := (Carry.carry (before C) E (after C) (8*C+8)).andThenLin
  (GuardedPrefixPacket.machine B t C)

theorem law (B t C : ℕ) (E : Machine) (closed : Bool) (q e : W) (xs : List (W × W))
    (enc : E.run q=PMF.pure e) (a : q.length≤C) (b : e.length≤C) (c : (history xs).length≤C)
    (ht : xs.length≤t) (hw : ∀ z ∈ xs,z.1.length<B ∧ z.2.length<B) :
    (machine B t C E).run (encodeTuple [[closed],q,history xs]) =
      PMF.pure (if closed || bit q e xs then [] else encodeTuple [e,history ((q,e)::xs)]) := by
  let h := history xs
  have cf : (dup C).CoinFree := SchnorrM.SchnorrImpl.cf_seq rfl (cf_frmL ..)
  have start : (before C).run (encodeTuple [[closed],q,h])=PMF.pure (encodeTuple [q,[closed],q,h]) := by
    rw [before,run_parseM _ (by unfold Reserved;decide) _ (show (dup C).LoopFree from ⟨trivial,lf_frmL ..⟩) cf _ _ _ rfl
      (by intro z hz;simp at hz;rcases hz with rfl|rfl|rfl <;> (first | omega | simp [h] <;> omega))
      (by simp [GGM.length_encodeTuple',h];omega)]
    apply congrArg PMF.pure
    simp only [dup,run_seq,run_prim]
    rw [run_frmL 41 (C+1) [4,1,2,3] _ (by decide) (by decide) (by
      intro i hi;simp at hi;rcases hi with rfl|rfl|rfl|rfl <;> simp [Prim.apply,h,ld,updApp] <;> omega)]
    simp [ld,updApp,Prim.apply]
  have stop : (after C).run (encodeTuple [e,[closed],q,h])=PMF.pure (encodeTuple [[closed],q,e,h]) := by
    rw [after,order,run_parseM _ (by unfold Reserved;decide) _ (lf_frmL ..) (cf_frmL ..) _ _ _ rfl
      (by intro z hz;simp at hz;rcases hz with rfl|rfl|rfl|rfl <;> (first | omega | simp [h] <;> omega))
      (by simp [GGM.length_encodeTuple',h];omega)]
    apply congrArg PMF.pure
    rw [run_frmL 41 (C+1) [2,3,1,4] _ (by decide) (by decide) (by
      intro i hi;simp at hi;rcases hi with rfl|rfl|rfl|rfl <;> simp [h,ld,updApp] <;> omega)]
    simp [ld,updApp]
  rw [machine,Machine.run_andThenLin,Carry.run_carry_tuple _ _ _ _ _ _ _ start
    (by simp [GGM.length_encodeTuple',h];omega),enc,PMF.pure_bind,stop,PMF.pure_bind]
  exact GuardedPrefixPacket.law B t C closed q e xs a b c ht hw

theorem cost (B t C : ℕ) (E : Machine) :
    (machine B t C E).cost≤500000*(Carry.carryFactor (before C) (after C) (8*C+8)*E.cost)*
      (GuardedPrefixPacket.machine B t C).cost := by
  apply (Machine.cost_andThenLin_le_mul ..).trans
  gcongr
  exact Carry.cost_carry_le ..
end Foundations.GuardedPrefixEncoder
