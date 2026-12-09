import Definitions.Def_Foundations_AKECAAdaptivePorts
import Definitions.Def_Foundations_SigChallengeIDControlPorts
import Definitions.Def_Foundations_Merkle_ProgramBounds

/-! # Native certificate assembly and registration journal update for AKE1
The input is a completed authority signing call, with its payload and returned
stamp framed as two fields. The port emits the four-field wire certificate
and appends the exact submitted pair to the private chronological journal.
-/
namespace Foundations.AKECertJournalPort
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib Turing ElGamalM GlueP GGMHM
open AKEPartner AKEOneFlows AKEOneSessions AKECAOracle
open SigChallengeIDControlPorts (tapes)
open MultiTapeTM (frame)

def pair (u : Public) (tag : W) := encodeTuple [payload u,tag]
def journal (j : Journal) := j.flatMap (fun z => encodeTuple [z.1,z.2])

def post (B : ℕ) : Prog 6 :=
  .prim (.copy 3 0) ⨾ appendP 2 3 B ⨾ .prim (.copy 3 0) ⨾ rdN 1 3 4 (B+1) ⨾ appendP 1 3 B

theorem shapes (B : ℕ) : (post B).LoopFree ∧ (post B).CoinFree := by
  have a := coinFree_appendP (2 : Fin 6) 3 B
  have b := cf_rdN (1 : Fin 6) 3 4 (B+1)
  have c := coinFree_appendP (1 : Fin 6) 3 B
  refine ⟨⟨trivial,loopFree_appendP ..,trivial,lf_rdN ..,loopFree_appendP ..⟩,?_⟩
  simp only [CoinFree] at *
  simp [post,coinFreeB,a,b,c]

theorem update (B : ℕ) (u : Public) (tag : W) (j : Journal) (fits : (pair u tag).length≤B) :
    (post B).run (tapes (pair u tag) [] (journal j))=
      tapes (pair u tag) (certWord ⟨u,tag⟩) (journal (j++[(payload u,tag)])) := by
  have wire : pair u tag=frame (payload u)++frame tag := by simp [pair,encodeTuple_cons,encodeTuple_nil]
  have capP : (payload u).length<B+1 := by simp [wire] at fits;omega
  have capT : (frame tag).length≤B := by rw [wire,List.length_append] at fits;omega
  simp only [post,run_seq,run_prim,Prim.apply,run_appendP (by decide : (2:Fin 6)≠3)]
  rw [run_rdN (o:=1) (x:=3) (d:=4) (by decide) (by decide) (by decide) (payload u) (frame tag)
    _ _ (by simpa [SigChallengeIDControlPorts.tapes,Inline.layout] using wire) (by simp [SigChallengeIDControlPorts.tapes,Inline.layout]) capP]
  rw [run_appendP (by decide : (1:Fin 6)≠3)]
  funext i;fin_cases i <;> simp [SigChallengeIDControlPorts.tapes,Inline.layout,List.take_of_length_le fits,List.take_of_length_le capT,
    List.drop_eq_nil_of_le capT,journal,pair,payload,certWord,encodeTuple_cons,encodeTuple_nil,List.append_assoc] <;> simpa [pair,payload,encodeTuple_cons,encodeTuple_nil] using fits

theorem realizes {ops : ℕ} {S : Type} (O : Fin ops × W → StateT S PMF W) (B : ℕ)
    (u : Public) (tag : W) (j : Journal) (fits : (pair u tag).length≤B) (space : (journal j).length≤B) :
    Relay.FwdRuns O (SigChallengeIDControlPorts.port ops (post B) B) (tapes (pair u tag) [] (journal j))
      (fun s => PMF.pure (tapes (pair u tag) (certWord ⟨u,tag⟩) (journal (j++[(payload u,tag)])),s)) :=
  SigChallengeIDControlPorts.realizes O _ (shapes B).1 (shapes B).2 _ _ _ _ _ fits space (update B u tag j fits)

end Foundations.AKECertJournalPort
