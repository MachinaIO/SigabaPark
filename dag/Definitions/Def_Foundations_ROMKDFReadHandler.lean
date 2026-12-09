import Definitions.Def_Foundations_ROMKDFCacheReply
/-! # Tape implementation of the terminal log service -/
namespace Foundations.ROMKDF.ReadHandler
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib Turing GlueP ElGamalM GGMHM ROM
open CacheEncoding

def prog (B T : ℕ) : Prog 42 :=
  .prim (.copy 40 1) ⨾ rdL 1 8 B [11,24,25] ⨾ mvL 5 24 (LogPort.cap T) ⨾ frmL 41 B [5,40]

theorem lf (B T : ℕ) : (prog B T).LoopFree :=
  ⟨trivial,lf_rdL ..,lf_mvL ..,lf_frmL ..⟩
theorem cf (B T : ℕ) : (prog B T).CoinFree := by
  unfold prog
  repeat' first | exact cf_rdL .. | exact cf_mvL .. | exact cf_frmL .. | rfl | apply EtMR.cf_seq2

noncomputable def machine (h : ROM.Params) (N L T : ℕ) :=
  let B := room h N L
  parseM [10,1] (prog B T) B B

theorem law (h : ROM.Params) (N L T : ℕ) (q : Word) (s : State) (hq : q.length≤L+1)
    (ok : BoundedHost.Good h N L s) :
    (machine h N L T).run (encodeTuple [q,enc N s]) =
      PMF.pure (encodeTuple [(log s).take (LogPort.cap T),enc N s]) := by
  let B := room h N L
  have hs := size h N L s ok
  have hB : (enc N s).length < B := by dsimp [B,room]; omega
  rw [machine,run_parseM _ (by unfold Reserved;decide) _ (lf ..) (cf ..) _ _ _ rfl
    (by simp only [List.mem_cons,List.not_mem_nil,or_false];rintro w (rfl|rfl) <;> unfold room <;> omega)
    (by rw [PRFMAC.length_two];unfold room;omega)]
  let c := cache s
  let l := log s
  let rem := unary (N-s.publicLog.length)
  change PMF.pure (run (prog B T) (ld [10,1] [q,enc N s]) 41) = _
  have hlen : (encodeTuple [c,l,rem]).length < B := hB
  rw [PRFMAC.length_three] at hlen
  rw [prog,run_seq,run_prim,run_seq,run_rdL (by decide) B [11,24,25] [c,l,rem] [] _ rfl
    (by decide) (by decide) (by simp only [List.mem_cons,List.not_mem_nil,or_false]; rintro w (rfl|rfl|rfl) <;> omega)
    (by simp [ld,updApp,Prim.apply,enc,c,l,rem]) (by simp [ld,updApp,Prim.apply]),
    run_seq,run_mvL (by decide)]
  generalize eq : Function.update _ (24 : Fin 42) _ = u
  have v5 : u 5=l.take (LogPort.cap T) := by simp [← eq,updApp,ld,Prim.apply]
  have v40 : u 40=enc N s := by simp [← eq,updApp,ld,Prim.apply]
  have v41 : u 41=[] := by simp [← eq,updApp,ld,Prim.apply]
  rw [run_frmL _ _ _ _ (by decide) (by decide) (by
    simp only [List.mem_cons,List.not_mem_nil,or_false];rintro i (rfl|rfl)
    · rw [v5]; exact (List.length_take_le' ..).trans (by omega)
    · rw [v40]; exact hB.le)]
  simp [v41,v5,v40,l]

def bound (h : ROM.Params) (N L T : ℕ) :=
  let B := room h N L
  KM*(B+2*(8*B+2)+3*(8*B+2)+2*LogPort.cap T+2*(5*B+2)+7)^2

theorem cost (h : ROM.Params) (N L T : ℕ) : (machine h N L T).cost ≤ bound h N L T := by
  apply (cost_parseM_le _ (lf ..) _ _).trans
  unfold bound
  simp only [prog,pcount,pcount_rdL,pcount_mvL,pcount_frmL,List.length_cons,List.length_nil]
  apply Nat.mul_le_mul_left; apply Nat.pow_le_pow_left; omega

end Foundations.ROMKDF.ReadHandler
