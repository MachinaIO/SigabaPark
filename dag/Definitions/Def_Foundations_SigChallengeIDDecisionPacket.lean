import Definitions.Def_Foundations_SigChallengeIDFirstWitnessTape

/-! # Returning from verifier evaluation to the serialized session packet
The verifier can return an arbitrary word. Exactly the one-bit word containing
true is accepted. A closed or malformed request returns the empty decision.
-/
namespace Foundations.SigChallengeIDDecisionPacket
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib Turing GlueP
open SigChallengeIDControlPorts (W)
open SigChallengeIDJournalFrame (word outer)
open SigChallengeIDPacketRetirement (halves spare zero)
open SigChallengeIDVerifierJournal (row)
open SigChallengeIDFirstWitnessTape (extra savedWord retain)
def returned (q token st z reply : W) : Store 24 :=
  Function.update (halves (outer q token st) (spare z)) 18 reply
def prepare : Prog 24 :=
  .prim (.tail 1) ⨾ .prim (.snocHead 14 1) ⨾ .prim (.tail 1) ⨾ .prim (.copy 12 1) ⨾ .prim (.clear 1) ⨾
  .prim (.copy 13 17) ⨾ .prim (.clear 17) ⨾ .prim (.snoc 16 true) ⨾ .prim (.eq 18 16 15) ⨾
  .prim (.clear 16) ⨾ .prim (.clear 18)
def program (B : ℕ) : Prog 24 := .ifBlank 1 (.prim (.clear 17) ⨾ .prim (.clear 18))
  (prepare ⨾ SigChallengeIDFirstWitnessTape.program B)

theorem prepare_run (q st c z reply : W) (attempt : Bool) :
    prepare.run (returned q (row (some (c,attempt))) st z reply)=
      halves (outer q [] st) (extra c z attempt (reply==encBit true)) := by
  funext i;fin_cases i <;> simp [prepare,returned,halves,outer,Inline.layout,spare,zero,row,extra,ld,updApp,run_seq,run_prim,Prim.apply,encBit]
  by_cases e : reply=[true] <;> simp [e]

theorem valid_run (B : ℕ) (q vk rows live c z reply : W) (old : Option (W × W)) (p t attempt : Bool)
    (hv : vk.length≤B) (hs : (savedWord old).length≤B) (hj : rows.length+1≤B) (hl : live.length≤B)
    (hp : (encodeTuple [c,z]).length≤B) :
    let ok := reply==encBit true
    (program B).run (returned q (row (some (c,attempt))) (word p t vk (savedWord old) rows live) z reply)=
      halves (outer q (encBit ok) (word p t vk (savedWord (retain old attempt ok c z)) rows live)) zero := by
  dsimp only
  rw [program,run_ifBlank,if_neg (by change ¬(true::_)=[];simp),run_seq,prepare_run]
  exact SigChallengeIDFirstWitnessTape.law B q vk rows live c z old p t attempt _ hv hs hj hl hp
theorem invalid_run (B : ℕ) (q st z reply : W) :
    (program B).run (returned q [] st z reply)=halves (outer q [] st) zero := by
  rw [program,run_ifBlank,if_pos (show returned q [] st z reply 1=[] from rfl)]
  funext i;fin_cases i <;> rfl

end Foundations.SigChallengeIDDecisionPacket
