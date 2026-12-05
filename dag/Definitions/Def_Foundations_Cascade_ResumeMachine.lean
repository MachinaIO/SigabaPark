import Definitions.Def_Foundations_Cascade_ResumeRoutes
import Definitions.Def_Foundations_Cascade_PublicPacketCost
import Definitions.Def_Foundations_Cascade_SplitQuery
import Definitions.Def_Foundations_Cascade_SelectCell

/-! # Closed cascade resumption machine

Resumption opens the private packet, checks the prefix gate and clock, then
either returns the empty or cached answer or evaluates one fresh cascade path.
The long path selects an existing or new node, dispatches on its tag, runs the
keyed cascade and writes both caches before returning.
-/
namespace Foundations.Cascade.ResumeMachine
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib Turing
open PacketChain ShamirRoot Yao.PrepWriter PacketRoute NMAC GlueP GGMHM
open ResumeRoutes
abbrev Word := List Bool

noncomputable def idStage (N : ℕ) : Stage :=
  ⟨pM (.prim (.copy 41 0)) N,_,cost_pM_le _ (show (Prog.prim (.copy (41 : Fin 42) 0)).LoopFree from trivial) N⟩

theorem id_run (N : ℕ) (x : Word) (h : x.length≤N) : (idStage N).M.run x=PMF.pure x := by
  change (pM (.prim (.copy 41 0)) N).run x=_
  rw [run_pM_law _ (show (Prog.prim (.copy (41 : Fin 42) 0)).LoopFree from trivial) _ _ h,law_prim,PMF.pure_map]
  simp [run_prim,Prim.apply,inputStore]

/-- On a width-bounded reply, a blank after dropping k-1 bits means that the
reply is short. At width zero both alternatives are the empty word. -/
def blankAfter (r : Fin 40) (off : ℕ) (a b : Writer) : Writer where
  value := fun e => if ((e r).drop off)=[] then a.value e else b.value e
  bound := off+5+a.bound+b.bound
  code := fun d => .prim (.copy 40 (port r)) ⨾ dropL 40 off ⨾
    .ifBlank 40 (.prim (.clear 40) ⨾ a.code d) (.prim (.clear 40) ⨾ b.code d)
  run_code := by
    intro d s hs
    simp only [run_seq,run_prim,Prim.apply,run_dropL,Function.update_self,Function.update_idem,run_ifBlank]
    have h : Function.update s (40 : Fin 42) [] = s := by rw [← hs,Function.update_eq_self]
    by_cases hh : (s (port r)).drop off=[] <;> simp [hh,env,run_seq,run_prim,Prim.apply,Function.update_idem,h,a.run_code _ _ hs,b.run_code _ _ hs]
  lf := fun d => ⟨trivial,lf_dropL ..,⟨trivial,a.lf d⟩,trivial,b.lf d⟩
  cf := by intro d; have h := cf_dropL (40 : Fin 42) off; have ha := a.cf d; have hb := b.cf d
           simp_all [CoinFree,coinFreeB]
  count := by intro d; simp only [pcount,pcount_dropL]
              have ha := a.count d;have hb := b.count d
              rw [Nat.mul_add,Nat.mul_add];nlinarith [Nat.zero_le ((2^d)*(off+5))]

def fixed (k N : ℕ) := blankAfter 2 (k-1) (lit (unary k)) (field N 2)

def openFixedW (k N : ℕ) :=
  cat (framed (field N 1)) (cat (framed (fixed k N)) (field N 3))
noncomputable def openFixed (k N : ℕ) := route N [1,2,3] (openFixedW k N)

theorem openFixed_run (k N : ℕ) (q a ctx : Word) (ha : a.length≤k)
    (hi : (encodeTuple [q,a,ctx]).length≤N) :
    (openFixed k N).M.run (encodeTuple [q,a,ctx]) =
      PMF.pure (MultiTapeTM.frame q ++ (MultiTapeTM.frame (PacketKernels.repair k a) ++ ctx)) := by
  rw [openFixed,route_run _ _ _ _ (by unfold Reserved;decide) (by decide) (by decide) rfl hi]
  have h (v : Word) (hv : v∈[q,a,ctx]) := (field_len _ _ hv).trans hi
  have he : (if a.drop (k-1)=[] then unary k else a)=PacketKernels.repair k a := by
    by_cases hk : k=0
    · subst k
      obtain rfl := List.length_eq_zero_iff.mp (by omega : a.length=0)
      rfl
    · by_cases hw : a.length=k
      · simp [List.drop_eq_nil_iff,hw,hk,PacketKernels.repair];omega
      · simp [List.drop_eq_nil_iff,show a.length≤k-1 by omega,PacketKernels.repair,hw]
  simp only [List.drop_eq_nil_iff] at he
  simp (config:={decide:=true}) [openFixedW,cat,framed,fixed,blankAfter,lit,field,slice,env,port,ld,updApp,Function.update_apply,
    List.take_of_length_le (h q (by simp)),List.take_of_length_le (h a (by simp)),List.take_of_length_le (h ctx (by simp)),he]

noncomputable def child (k T N : ℕ) : Stage :=
  ⟨ChildPacket.machine k (N+1) T (N+k),_,ChildPacket.cost_machine ..⟩

noncomputable def readRandom (k T N : ℕ) : Stage :=
  chain (first N (child k T N)) (fun b => chain (childJoin b) childJob)

noncomputable def readCell (k T N : ℕ) : Stage :=
  chain (cellSplit N) (fun b => chain (cellBranch b)
    (fun c => PacketBranch.stage c (idStage c) (readRandom k T c)))

noncomputable def core (s k n ell : ℕ) (f : Impl PRF.sig) : Stage :=
  ⟨Forward.core s k n ell f,_,le_rfl⟩

noncomputable def evalCell (s k n ell T : ℕ) (f : Impl PRF.sig) (N : ℕ) : Stage :=
  chain (readCell k T N) (fun b => carry (keyJob b) (fun _ => core s k n ell f) doneCell)

noncomputable def select (k T N : ℕ) : Stage :=
  ⟨SelectCell.machine k (N+1) T (N+k+1) N,_,SelectCell.cost_machine ..⟩

noncomputable def putNode (T N : ℕ) : Stage :=
  ⟨CacheWrite.machine (N+1) N T N,_,CacheWrite.cost_machine ..⟩

noncomputable def updateNode (T N : ℕ) : Stage :=
  chain (longWrite N) (fun b => chain (nodeParts b) (fun c => carry (nodePut c) (putNode T) ResumeRoutes.nodeOut))

noncomputable def long (s k n ell T : ℕ) (f : Impl PRF.sig) (N : ℕ) : Stage :=
  carry (longPrep N) (select k T) (fun b => carry (longEval b) (evalCell s k n ell T f) (updateNode T))

noncomputable def short (k N : ℕ) : Stage :=
  ⟨parseCM [1] k (frmL 41 (N+k) [38,1]) (N+1) N,_,cost_parseCM_le _ _ (lf_frmL ..) _ _⟩

theorem short_run (k N : ℕ) (ns : Word) (hi : (encodeTuple [ns]).length≤N) :
    (short k N).M.run (encodeTuple [ns]) = (uniformWord k).map fun a => encodeTuple [a,ns] := by
  have hn := (field_len [ns] ns (by simp)).trans hi
  rw [short,run_parseCM _ (by unfold Reserved;decide) _ _ (lf_frmL ..) (cf_frmL ..) _ _ _ rfl (by simp;omega) hi]
  apply Probability.PMF.map_congr_on_support
  intro r hr
  have hk := BitString.length_of_mem_support_uniformList hr
  rw [run_frmL _ _ _ _ (by decide) (by decide) (by
    simp (config:={decide:=true}) [ld,updApp,Function.update_apply];omega)]
  rfl

noncomputable def dispatch (s k n ell T : ℕ) (f : Impl PRF.sig) (N : ℕ) : Stage :=
  chain (expandSplit N) (fun b => chain (depthArgs b)
    (fun c => PacketBranch.stage c (short k c) (long s k n ell T f c)))

noncomputable def split (n ell : ℕ) : Stage :=
  ⟨SplitQuery.machine n ell,_,SplitQuery.cost_machine ..⟩

noncomputable def fresh (s k n ell T : ℕ) (f : Impl PRF.sig) (N : ℕ) : Stage :=
  carry (splitArgs N) (fun _ => split n ell) (fun b => carry (dispatchArgs b) (dispatch s k n ell T f)
    (fun c => chain (writeHistory c) save))

noncomputable def gate (p : PrefixFreePRF.Params) (T : ℕ) : Stage :=
  ⟨QueryGate.machine p (T+p.maxBlocks*(2*p.blockLen+1)) T,_,QueryGate.cost_machine ..⟩

noncomputable def look (T N : ℕ) : Stage :=
  ⟨RedLookup.lookupM (N+1) T N,_,RedLookup.cost_lookupM ..⟩

noncomputable def lookupAndRun (s k n ell T : ℕ) (f : Impl PRF.sig) (N : ℕ) : Stage :=
  carry (lookupArgs N) (look T) (fun b => chain (expandLookup b) (fun c => chain (ResumeRoutes.guard c)
    (fun m => PacketBranch.stage m (idStage m) (fresh s k n ell T f m))))

noncomputable def stage (s k n ell s' T : ℕ) (f : Impl PRF.sig) (N : ℕ) : Stage :=
  chain (openPhase N) (fun b => chain (openFixed k b) (fun c => chain (openHistory c)
    (fun m => carry (gateArgs m) (fun _ => gate (cp (prfP s k n) ell s') T) (lookupAndRun s k n ell T f))))

end Foundations.Cascade.ResumeMachine
