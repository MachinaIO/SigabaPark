import Definitions.Def_Foundations_GuardedPrefixTransition
import Definitions.Def_Foundations_ECBCCallerStages

/-! Native composition of the guarded-prefix history scan and routing decision. -/
namespace Foundations.GuardedPrefixPacket
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib Turing GlueP GGMHM ElGamalM
open GuardedPrefixHistory (history words bit)
open GuardedPrefixTransition (route pass_law)
open GuardedPrefixTape (W)

def prepare (C : ℕ) : Prog 42 := .prim (.copy 7 3) ⨾ .prim (.copy 8 4) ⨾ .prim (.copy 9 5) ⨾ frmL 6 C [7,8,9] ⨾ frmL 41 (6*C+4) [6,1,3,4,5]
theorem flags (C : ℕ) : (prepare C).LoopFree ∧ (prepare C).CoinFree :=
  ⟨⟨trivial,trivial,trivial,lf_frmL ..,lf_frmL ..⟩,SchnorrM.SchnorrImpl.cf_seq rfl (SchnorrM.SchnorrImpl.cf_seq rfl (SchnorrM.SchnorrImpl.cf_seq rfl (SchnorrM.SchnorrImpl.cf_seq (cf_frmL ..) (cf_frmL ..))))⟩
noncomputable def pre (C : ℕ) := parseM [1,3,4,5] (prepare C) (C+2) (8*C+8)
noncomputable def post (C : ℕ) := parseM [2,1,3,4,5] (route C) (C+2) (10*C+12)
noncomputable def machine (B t C : ℕ) :=
  Carry.carry (pre C) (GuardedPrefixMachine.machine B t C) (post C) (24*C+24)

theorem prep (C : ℕ) (closed : Bool) (q e h : W) (a : q.length≤C) (b : e.length≤C) (c : h.length≤C) :
    (pre C).run (encodeTuple [[closed],q,e,h])=PMF.pure (encodeTuple [encodeTuple [q,e,h],[closed],q,e,h]) := by
  rw [pre,run_parseM _ (by unfold Reserved;decide) _ (flags ..).1 (flags ..).2 _ _ _ rfl
    (by intro z hz;simp at hz;rcases hz with rfl|rfl|rfl|rfl <;> (first | omega | simp <;> omega))
    (by simp [GGM.length_encodeTuple'];omega)]
  apply congrArg PMF.pure
  simp only [prepare,run_seq,run_prim]
  rw [run_frmL_full 6 C [7,8,9] _ (by decide) (by decide) (by
    intro i hi;simp at hi;rcases hi with rfl|rfl|rfl <;> simp [Prim.apply,ld,updApp] <;> omega)]
  rw [run_frmL 41 (6*C+4) [6,1,3,4,5] _ (by decide) (by decide) (by
    intro i hi;simp at hi;rcases hi with rfl|rfl|rfl|rfl|rfl <;> simp [Prim.apply,ld,updApp,clrL,GGM.length_encodeTuple'] <;> omega)]
  simp [Prim.apply,ld,updApp,clrL]

theorem law (B t C : ℕ) (closed : Bool) (q e : W) (xs : List (W × W))
    (a : q.length≤C) (b : e.length≤C) (c : (history xs).length≤C) (ht : xs.length≤t)
    (hw : ∀ z ∈ xs,z.1.length<B ∧ z.2.length<B) :
    (machine B t C).run (encodeTuple [[closed],q,e,history xs]) =
      PMF.pure (if closed || bit q e xs then [] else encodeTuple [e,history ((q,e)::xs)]) := by
  rw [machine,Carry.run_carry_tuple _ _ _ _ _ _ _ (prep C closed q e _ a b c)
    (by simp [GGM.length_encodeTuple'];omega),GuardedPrefixMachine.law B t C q e xs a b c ht hw,PMF.pure_bind]
  rw [post,run_parseM _ (by unfold Reserved;decide) _ (GuardedPrefixTransition.flags ..).1
    (GuardedPrefixTransition.flags ..).2 _ _ _ rfl
    (by intro z hz;simp at hz;rcases hz with rfl|rfl|rfl|rfl|rfl <;> (first | omega | simp <;> omega))
    (by simp [GGM.length_encodeTuple'];omega)]
  apply congrArg PMF.pure
  rw [route,run_ifBit]
  cases closed <;> cases hb : bit q e xs <;>
    simp [Prim.apply,ld,updApp,hd,run_ifBit,run_prim,Prim.apply,hb] <;>
    apply (pass_law C _ q e (history xs) (by simp [Prim.apply,ld,updApp]) (by simp [Prim.apply,ld,updApp])
      (by simp [Prim.apply,ld,updApp]) (by simp [Prim.apply,ld,updApp]) (by simp [Prim.apply,ld,updApp]) a b c).trans <;>
    simp [history,words,encodeTuple_cons]

theorem budget (B t C : ℕ) :
    (machine B t C).cost ≤ 250000000000 *
      (KM*(8*C+8+4*(8*(C+2)+2)+(prepare C).pcount+2)^2) *
      (KM*(10*C+12+5*(8*(C+2)+2)+(route C).pcount+2)^2) * Carry.onFirstFactor (24*C+24) *
      (KM*(6*C+3+3*(8*(C+1)+2)+(GuardedPrefixHistory.scan B t).pcount+2)^2) := by
  apply (Carry.cost_carry_le ..).trans
  unfold Carry.carryFactor
  gcongr
  · exact cost_parseM_le _ (flags ..).1 _ _
  · exact cost_parseM_le _ (GuardedPrefixTransition.flags ..).1 _ _
  · exact GuardedPrefixMachine.budget ..
end Foundations.GuardedPrefixPacket
