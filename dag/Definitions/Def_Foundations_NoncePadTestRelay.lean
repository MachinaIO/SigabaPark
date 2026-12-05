import Definitions.Def_Foundations_NoncePadTestPacket
import Definitions.Def_Foundations_ParallelReplyRelay

/-! A pad-only native machine answers adaptive runtime tag tests under one sampled hash key. -/
namespace Foundations.NoncePadTestRelay
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Turing Cslib GlueP GGMHM ElGamalM
open NonceWordFilter (W)
open NoncePadTestPacket (before request compare)
def code (C : ℕ) (q : W) := (parseP [1,2,3] (before C) (C+1)).run (inputStore 0 q) 41
theorem code_law (C : ℕ) (q : W) (hq : q.length≤C) : (request C).run q=PMF.pure (code C q) := by
  apply run_pM
  · apply lf_parseP;exact ⟨trivial,loopFree_appendP ..⟩
  · exact EtMR.cf_seq2 (cf_rdL ..) (EtMR.cf_seq2 (by rfl) (coinFree_appendP ..))
  · omega
def C (A : Machine 1) (L : ℕ) := A.time+L+1
noncomputable def checker (A : Machine 1) (L : ℕ) := ParallelReplyRelay.machine (compare (C A L)) A L
noncomputable def width (A : Machine 1) (L : ℕ) := (checker A L).time+C A L
noncomputable def inner (A : Machine 1) (L : ℕ) :=
  let M := request (width A L)
  KeyedMachineRelay.reduction M (checker A L) M.time L
noncomputable def machine (p : MAC.Params) (f : PRF.Params) (h : ℕ) (eps : ℚ) (H : Impl UHF.sig) (A : Machine 1) :=
  NoncePadCompiler.compiled p f h eps H (inner A f.outLen)
noncomputable def oracle {σ : Type} (A : Machine 1) (L : ℕ) (tag : Fin 1 × W → StateT σ PMF W) :=
  ParallelReplyRelay.oracle (compare (C A L)) L (fun q s => tag (0,code (width A L) q.2) s)
theorem inner_law {σ : Type} (A : Machine 1) (L : ℕ) (tag : Fin 1 × W → StateT σ PMF W)
    (ht : ∀ q s,∀ z∈(tag (0,q) s).support,z.1.length≤L) (x : W) (s : σ) :
    (inner A L).runWith tag x s=A.runWith (oracle A L tag) x s := by
  let D := checker A L
  let K := width A L
  let O := fun (q : Fin 1 × W) (s : σ) => tag (0,code K q.2) s
  have eval (q : W) (hq : q.length≤D.time) := code_law K q (hq.trans (Nat.le_add_right D.time (C A L)))
  have h := KeyedMachineRelay.law (request K) (code K) D (request K).time L eval (by
    intro q hq;apply MLoop.length_le_time_of_mem_run _ q _;rw [eval q hq];simp) tag (fun q => ht _) x s
  refine h.2.trans ?_
  have st := Relay.runWith_stateMap O (EncodedPRFForward.joined tag (code K)) (fun u => ((),u))
    (fun q u => rfl) (D.machine.runOracle D.time x) s
  change (D.runWith _ x ((),s)).map _=_
  have eq : ((D.runWith (EncodedPRFForward.joined tag (code K)) x ((),s)).map fun z => (z.1,z.2.2))=D.runWith O x s := by
    unfold Machine.runWith;rw [st,PMF.map_comp];exact PMF.map_id _
  exact eq.trans (ParallelReplyRelay.run _ _ _ _ _ _)
theorem sampled (p : MAC.Params) (f : PRF.Params) (h : ℕ) (eps : ℚ) (H : Impl UHF.sig) (A : Machine 1)
    (pad : Fin 1 × W → StateT Unit PMF W) (x : W) :
    (machine p f h eps H A).runWith pad x ()=(uniformWord h).bind fun k =>
      (A.runWith (oracle A f.outLen (CWR.ORf p f h eps H pad)) [] (some k,())).map fun z => (z.1,z.2.2) := by
  rw [machine,NoncePadCompiler.sampled]
  apply congrArg (PMF.bind _);funext k
  rw [inner_law _ _ _ (fun q s z hz => (CWR.ORf_state p f h eps H pad (0,q) s z hz).1)]
theorem canonical {σ : Type} (A : Machine 1) (L : ℕ) (tag : Fin 1 × W → StateT σ PMF W)
    (ht : ∀ q s,∀ z∈(tag (0,q) s).support,z.1.length≤L) (m t v : W) (s : σ)
    (hq : (encodeTuple [m,t,v]).length≤A.time) :
    oracle A L tag (0,encodeTuple [m,t,v]) s = (tag (0,v++m) s).map fun z => ([decide (z.1=t)],z.2) := by
  let K := width A L
  let N := C A L
  have big : N≤K := Nat.le_add_left ..
  have raw : (encodeTuple [m,t,v]).length≤N := hq.trans (by dsimp [N,C];omega)
  have sizes := raw
  simp only [GGM.length_encodeTuple',List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,List.length_cons,List.length_nil] at sizes
  have hm : m.length≤N := by omega
  have ht' : t.length≤N := by omega
  have hv : v.length≤N := by omega
  have eq := (code_law K _ (raw.trans big)).symm.trans (NoncePadTestPacket.request_law K m t v (hm.trans big) (ht'.trans big) (hv.trans big))
  have dest : code K (encodeTuple [m,t,v])=v++m := by
    have mem : code K (encodeTuple [m,t,v])∈(PMF.pure (code K (encodeTuple [m,t,v]))).support := by simp
    rwa [eq,PMF.mem_support_pure_iff] at mem
  unfold oracle ParallelReplyRelay.oracle
  dsimp only
  rw [dest]
  conv_rhs => rw [←PMF.bind_pure_comp]
  apply Probability.PMF.bind_congr_on_support
  intro z hz
  have ha := ht (v++m) s z hz
  simp only [List.take_of_length_le ha,Function.comp_apply]
  rw [NoncePadTestPacket.compare_law N z.1 m t v (ha.trans (by dsimp [N,C];omega)) hm ht' hv,PMF.pure_map]
theorem cost (p : MAC.Params) (f : PRF.Params) (h : ℕ) (eps : ℚ) (H : Impl UHF.sig) (A : Machine 1) :
    let L := f.outLen
    let M := request (width A L)
    (machine p f h eps H A).cost ≤ NoncePadCompiler.factor p f h eps H*
      (KeyedMachineRelay.overhead M (checker A L).time M.time L*
        (ParallelReplyRelay.factor (NoncePadTestPacket.compare (C A L)) A.time L*A.cost)) := by
  intro L M
  apply (NoncePadCompiler.cost p f h eps H (inner A L)).trans
  apply Nat.mul_le_mul_left
  exact (InlineFwd.cost_fwdMachine_le _ ..).trans (Nat.mul_le_mul_left _ (ParallelReplyRelay.cost _ _ _))
end Foundations.NoncePadTestRelay
