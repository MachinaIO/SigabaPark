import Definitions.Def_Foundations_Impl_GenericThresholdDecC_PacketGuard

/-! # Server that enforces canonical ciphertext framing

The public guard replaces invalid requests with a fixed dummy packet before
the underlying decryption machine runs. The suffix determines whether the
machine releases the result or returns the rejection word.
-/
namespace Foundations.GenericThresholdDecC.ServerGuard
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Turing MultiTapeTM
open ElGamalM GlueP GGMHM GenericThresholdSig

def postP (T : ℕ) : Prog 42 :=
  rdN 1 0 39 (T+1) ⨾ .ifBit 0 (.prim (.copy 41 1)) (putW 41 (encodeTuple [[]]))
noncomputable def post (T : ℕ) := boundedM (postP T) (2*T+2)

theorem shape (T : ℕ) : (postP T).LoopFree ∧ (postP T).CoinFree := by
  have r := cf_rdN (1:Fin 42) 0 39 (T+1)
  have b := coinFree_putW (41:Fin 42) (encodeTuple [[]])
  exact ⟨⟨lf_rdN ..,trivial,loopFree_putW ..⟩,by
    simp only [Prog.CoinFree] at *
    exact SchnorrM.SchnorrImpl.cf_seq r (by simpa [Prog.CoinFree,Prog.coinFreeB] using b)⟩

theorem post_run (T : ℕ) (w f : Word) (hw : w.length ≤ T) (hf : f.length ≤ 1) :
    (post T).run (frame w ++ f) = PMF.pure (if hd f then w else encodeTuple [[]]) := by
  rw [post,run_boundedM _ (shape ..).1 (shape ..).2,List.take_of_length_le (by simp;omega),postP,run_seq,
    run_rdN (by decide) (by decide) (by decide) w f _ _ (by simp [inputStore]) (by simp [inputStore]) (by omega)]
  cases he : hd f <;> simp [run_ifBit,he,run_prim,Prim.apply,run_putW,inputStore]

noncomputable def server (N n b : ℕ) (M : Machine) :=
  (PacketGuard.machine N n b).andThenLin ((Carry.onFirst M (2*N+2)).andThenLin (post M.time))

theorem run_server (N n b : ℕ) (M : Machine) (a sk c d : Word) :
    let x := encodeTuple [a,sk,c,d]
    (server N n b M).run x = if x.length ≤ N ∧ VectorGuard.check n b c = true then
      M.run x else PMF.pure (encodeTuple [[]]) := by
  intro x
  rw [server,Machine.run_andThenLin,PacketGuard.machine_run,PMF.pure_bind]
  by_cases h : x.length ≤ N ∧ VectorGuard.check n b c = true
  · have hx := h.1
    have len : (frame x ++ [true]).length ≤ 2*N+2 := by simp; omega
    rw [if_pos h,if_pos h,Machine.run_andThenLin,Carry.run_onFirst M (2*N+2) x [true] len,PMF.bind_map]
    trans (M.run x).bind PMF.pure
    swap
    · exact PMF.bind_pure _
    apply Cslib.Probability.PMF.bind_congr_on_support
    intro w hw
    simpa [hd] using post_run M.time w [true] (MLoop.length_le_time_of_mem_run M x w hw) (by decide)
  · rw [if_neg h,if_neg h,Machine.run_andThenLin]
    rw [show frame ([] : Word) = frame [] ++ [] from rfl,Carry.run_onFirst M (2*N+2) [] [] (by simp),PMF.bind_map]
    trans (M.run []).bind (fun _ => PMF.pure (encodeTuple [[]]))
    · apply Cslib.Probability.PMF.bind_congr_on_support
      intro w hw
      simpa [hd] using post_run M.time w [] (MLoop.length_le_time_of_mem_run M [] w hw) (by decide)
    · exact PMF.bind_const ..

theorem deterministic (N n b : ℕ) (M : Machine) (hm : M.Deterministic) : (server N n b M).Deterministic := by
  apply Carry.deterministic_andThenLin _ _ (deterministic_boundedM _ (PacketGuard.shape ..).2 _)
  apply Carry.deterministic_andThenLin _ _ (Carry.deterministic_onFirst _ hm _)
  exact deterministic_boundedM _ (shape ..).2 _
end Foundations.GenericThresholdDecC.ServerGuard
