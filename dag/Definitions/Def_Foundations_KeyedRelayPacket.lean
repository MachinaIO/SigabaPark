import Definitions.Def_Foundations_NMAC_ForwardHandler
import Definitions.Def_Foundations_NonceTagVerifier

/-! # Package a closed keyed evaluator for an oracle relay
The transformer extracts the raw query, executes the supplied machine, and
frames its result with a public reply limit and an empty local state. -/
namespace Foundations.KeyedRelayPacket
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib Turing
open GlueP ElGamalM GGMHM
abbrev W := List Bool

def outP (S B : ℕ) : Prog 42 :=
  frmL 3 B [0] ⨾ NumberKit.emitW 3 (List.replicate S true) ⨾ frmL 41 (2*B+1+S) [3,4]

theorem flags (S B : ℕ) : (outP S B).LoopFree ∧ (outP S B).CoinFree :=
  ⟨⟨lf_frmL ..,DHM.lf_emitW ..,lf_frmL ..⟩,SchnorrM.SchnorrImpl.cf_seq (cf_frmL ..)
    (SchnorrM.SchnorrImpl.cf_seq (NumberKit.coinFree_emitW ..) (cf_frmL ..))⟩

theorem out (S B : ℕ) (x : W) (hx : x.length ≤ B) :
    (outP S B).run (inputStore 0 x) 41=encodeTuple [NMAC.ComparePhase.request x S,[]] := by
  simp only [outP,run_seq]
  rw [run_frmL_full 3 B [0] _ (by decide) (by decide) (by intro i hi;simp at hi;subst i;simpa [inputStore] using hx),
    NumberKit.run_emitW,run_frmL 41 _ _ _ (by decide) (by decide) (by
      intro i hi;simp at hi;rcases hi with rfl|rfl <;> simp [clrL,inputStore,encodeTuple_single,Prog.length_frame] <;> omega)]
  simp [clrL,inputStore,encodeTuple_single,NMAC.ComparePhase.request]

noncomputable def packet (M : Machine) (T S B : ℕ) :=
  (parseM [1,2] (.prim (.copy 41 1)) (T+1) (2*T+2)).andThenLin
    (M.andThenLin (boundedM (outP S B) B))

theorem packet_law (M : Machine) (T S B : ℕ) (q x : W) (hq : q.length ≤ T) (hx : x.length ≤ B)
    (hm : M.run q=PMF.pure x) :
    (packet M T S B).run (encodeTuple [q,[]]) = PMF.pure (encodeTuple [NMAC.ComparePhase.request x S,[]]) := by
  rw [packet,Machine.run_andThenLin,run_parseM [1,2] (by unfold Reserved;decide) (.prim (.copy 41 1)) trivial rfl _ _ _ rfl
    (by intro x hx;simp at hx;rcases hx with rfl|rfl <;> simp <;> omega) (by simp [GGM.length_encodeTuple'];omega)]
  simp only [run_prim,Prim.apply,Function.update_self,ld,updApp,PMF.pure_bind]
  change (M.andThenLin _).run q=_
  rw [Machine.run_andThenLin,hm,PMF.pure_bind,run_boundedM _ (flags ..).1 (flags ..).2,
    List.take_of_length_le (by omega),out _ _ _ hx]

end Foundations.KeyedRelayPacket
