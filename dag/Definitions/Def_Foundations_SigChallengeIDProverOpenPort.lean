import Definitions.Def_Foundations_SigChallengeIDSlotOpening

/-! # Prover allocation on the shared identification host

The state packet contains the phase bit, public key, saved candidate,
a framed verifier journal and one live bit per allocated prover. The actual
prover-open request ignores its input, returns the next index and an empty
first message, and preserves every verifier-journal bit. After the phase
change it returns the empty word and preserves the packet.
-/
namespace Foundations.SigChallengeIDProverOpenPort
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Turing ElGamalM Cslib
open SigChallengeIDControlPorts (W port realizes pack)
open SigChallengeIDSlotOpening (bits bank countP tally)
open MultiTapeTM (frame)

def packet (vk saved journal : W) (s : ID.GameState) :=
  pack s.impersonating vk saved (frame journal++bits s.provers)

def skipP (B : ℕ) : Prog 6 := rdN 4 3 5 (B+1) ⨾ .prim (.clear 4)

theorem skip_law (B : ℕ) (w rest : W) (s : Store 6) (h : s 3=frame w++rest)
    (hw : w.length≤B) (h4 : s 4=[]) (h5 : s 5=[]) :
    (skipP B).run s=Function.update s 3 rest := by
  rw [skipP,run_seq,run_rdN (by decide) (by decide) (by decide) w rest _ _ h h5 (by omega),run_prim]
  funext i;fin_cases i <;> simp [Prim.apply,h4]

def program (B : ℕ) : Prog 6 := .ifBit 2 (Prog.nop 1)
  (.prim (.copy 3 2) ⨾ .prim (.tail 3) ⨾ skipP B ⨾ skipP B ⨾ skipP B ⨾ countP B ⨾
    .prim (.snoc 1 false) ⨾ .prim (.snoc 1 false) ⨾ .prim (.snoc 2 true))

def reply (s : ID.GameState) : W × ID.GameState :=
  if s.impersonating then ([],s) else (encodeTuple [unary s.provers.length,[]],{s with provers := s.provers++[some []]})

theorem law (B : ℕ) (q vk saved journal : W) (s : ID.GameState)
    (hv : vk.length≤B) (hs : saved.length≤B) (hj : journal.length≤B) (hp : s.provers.length≤B) :
    (program B).run (bank q [] (packet vk saved journal s)) =
      bank q (reply s).1 (packet vk saved journal (reply s).2) := by
  rcases H : s.impersonating with _|_
  · let S := bank q [] (packet vk saved journal s)
    let reg (w : W) := Function.update S 3 w
    have move : (Prim.tail 3).apply ((Prim.copy 3 2).apply S) =
        reg (frame vk++(frame saved++(frame journal++bits s.provers))) := by
      funext i;fin_cases i <;> simp [reg,S,bank,SigChallengeIDControlPorts.tapes,Inline.layout,packet,pack,Prim.apply,List.append_assoc]
    have next (w tail : W) (hw : w.length≤B) : (skipP B).run (reg (frame w++tail))=reg tail := by
      rw [skip_law B w tail _ (by simp [reg]) hw (by rfl) (by rfl)]
      simp [reg]
    change (program B).run S=_
    rw [program,run_ifBit,if_neg (by simp [S,bank,SigChallengeIDControlPorts.tapes,Inline.layout,packet,pack,H]),
      run_seq,run_prim,run_seq,run_prim,move,run_seq,next _ _ hv,run_seq,next _ _ hs,run_seq,next _ _ hj,
      run_seq,SigChallengeIDSlotOpening.count_law _ _ (by simpa [reg,bits] using hp)]
    funext i;fin_cases i <;> simp [S,reg,reply,H,packet,pack,bank,SigChallengeIDControlPorts.tapes,Inline.layout,
      run_seq,run_prim,Prim.apply,bits,encodeTuple_cons,encodeTuple_nil,tally,frame,List.append_assoc]
  · simp [program,run_ifBit,run_nop,reply,packet,pack,bank,SigChallengeIDControlPorts.tapes,Inline.layout,H]

theorem shape (B : ℕ) : (program B).LoopFree ∧ (program B).CoinFree := by
  have a := cf_rdN (4:Fin 6) 3 5 (B+1)
  have b := SigChallengeIDSlotOpening.count_shape B
  refine ⟨?_,?_⟩
  · simp [program,skipP,Prog.nop,LoopFree,lf_rdN,b.1]
  · have h := b.2
    simp only [CoinFree] at *
    simp [program,skipP,Prog.nop,coinFreeB, *]

theorem size (B : ℕ) : (program B).pcount≤40*(B+2) := by
  have h := SigChallengeIDSlotOpening.count_size B
  simp [program,skipP,Prog.nop,pcount,pcount_rdN]; omega

theorem forwards {ops : ℕ} {U : Type} (O : Fin ops × W → StateT U PMF W) (B T : ℕ)
    (q vk saved journal : W) (s : ID.GameState) (hv : vk.length≤B) (hs : saved.length≤B)
    (hj : journal.length≤B) (hp : s.provers.length≤B) (hq : q.length≤T) (ht : (packet vk saved journal s).length≤T) :
    Relay.FwdRuns O (port ops (program B) T) (bank q [] (packet vk saved journal s))
      (fun u => PMF.pure (bank q (reply s).1 (packet vk saved journal (reply s).2),u)) :=
  realizes O _ (shape B).1 (shape B).2 _ _ _ _ _ hq ht (law B q vk saved journal s hv hs hj hp)

theorem simulation (atk : ID.Attack) (ha : atk.probeProver=true) (n : ℕ) (sig : W → PMF W)
    (dec : W → W → PMF W) (q : W) (s : ID.GameState) :
    SigChallengeIDSession.handler atk n sig dec (1,q) s = PMF.pure (reply s) := by
  cases h : s.impersonating <;> simp [SigChallengeIDSession.handler,reply,h,ha]

end Foundations.SigChallengeIDProverOpenPort
