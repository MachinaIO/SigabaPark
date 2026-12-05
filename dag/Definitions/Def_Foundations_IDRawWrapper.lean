import Definitions.Def_Foundations_IDRawPorts
/-! # A total whole-run wrapper for runtime initialization
The raw state consists entirely of words. The cost of the postprocessors bounds
any output or next state, even on an input outside the protocol language. -/
namespace Foundations.IDRawWrapper
open SigabaNeo Cslib IDWholeRelay
abbrev W := List Bool
structure Code (n m : ℕ) where
  pre : Fin n → Machine
  post : Fin n → Machine
  port : Fin n → Fin m
  lim : ℕ
def budget {n m : ℕ} (c : Code n m) := ∑ j,(c.post j).time
noncomputable def ready {n m : ℕ} (c : Code n m) (N : ℕ) : Ports n m :=
  let f := fun j => IDRawPorts.clean (c.pre j)
  let base := GlueP.wordMP []
  ⟨IDCarrier.scan base (IDCarrier.all f c.post), f,c.post,IDCarrier.preFit base f c.post,IDCarrier.postFit base f c.post,c.port,c.lim,N+budget c⟩
noncomputable def machine {n m : ℕ} (c : Code n m) (A : Machine n) (w : W) :=
  wrapper (ready c w.length) A w (budget c)
noncomputable def joint {n m : ℕ} {τ : Type} (c : Code n m) (O : Fin m × W → StateT τ PMF W)
    (q : Fin n × W) (s : W × τ) :=
  IDRawPorts.step (c.pre q.1) (c.post q.1) (c.port q.1) c.lim O q.2 s.1 s.2
private theorem short : ∀ w : W,(Turing.MultiTapeTM.unframe w).length≤w.length
  | true :: _ :: xs => by simp only [Turing.MultiTapeTM.unframe,List.length_cons];have := short xs;omega
  | [] | [true] | false :: _ => by simp [Turing.MultiTapeTM.unframe]
theorem bounds {n m : ℕ} {τ : Type} (c : Code n m) (O : Fin m × W → StateT τ PMF W)
    (q : Fin n × W) (s : W × τ) (v : W × W × τ) (hv : v∈(joint c O q s).support) :
    v.1.length≤budget c ∧ v.2.1.length≤budget c := by
  obtain ⟨w,_,hv⟩ := (PMF.mem_support_bind_iff ..).mp hv
  obtain ⟨a,ha,rfl⟩ := (PMF.mem_support_map_iff ..).mp hv
  have fit (x z : W) (hz : z∈((c.post q.1).run x).support) :
      (IDReturnFrames.response z).length≤budget c ∧ (IDReturnFrames.saved z).length≤budget c := by
    have lim := (MLoop.length_le_time_of_mem_run _ _ _ hz).trans
      (Finset.single_le_sum (f:=fun j => (c.post j).time) (fun j _ => Nat.zero_le _) (Finset.mem_univ q.1))
    exact ⟨(short _).trans lim,(short _).trans ((HashSignS.length_dropFrame_le _).trans lim)⟩
  unfold IDSessionHandler.serve at ha
  split at ha
  · obtain ⟨b,hb,rfl⟩ := (PMF.mem_support_map_iff ..).mp ha
    obtain ⟨z,hz,rfl⟩ := (PMF.mem_support_map_iff ..).mp hb
    exact fit _ _ hz
  · obtain ⟨b,hb,ha⟩ := (PMF.mem_support_bind_iff ..).mp ha
    obtain ⟨t,ht,rfl⟩ := (PMF.mem_support_map_iff ..).mp ha
    obtain ⟨z,hz,rfl⟩ := (PMF.mem_support_map_iff ..).mp ht
    exact fit _ _ hz
theorem run {n m : ℕ} {τ : Type} (c : Code n m) (A : Machine n) (w x : W)
    (O : Fin m × W → StateT τ PMF W) (t : τ) :
    (machine c A w).runWith O x t=(A.runWith (joint c O) x (w,t)).map fun a => (a.1,a.2.2) := by
  apply InlineFwd.runWith_fwdMachine _ A w _ _ O id (fun v : W => v.length≤w.length+budget c) (joint c O)
  · intro j;apply Finset.single_le_sum (fun j _ => Nat.zero_le _) (Finset.mem_univ j)
  · intro j q st hq hs
    exact IDRawPorts.physical _ _ _ _ _ _ _ _ _ _ _ hq hs O
  · intro j q st t _ _ v hv
    have b := bounds c O (j,q) (st,t) v hv
    exact ⟨by omega,b.1⟩
  · exact Nat.le_add_right .. 
  · rfl
end Foundations.IDRawWrapper
