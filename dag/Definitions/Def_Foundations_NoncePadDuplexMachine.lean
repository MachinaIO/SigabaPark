import Definitions.Def_Foundations_NoncePadDuplexWire
import Definitions.Def_Foundations_NoncePadVerified

/-! A common pad-only machine for adaptive signing and verification commands under the same sampled hash key. -/
namespace Foundations.NoncePadDuplexMachine
open SigabaNeo Cslib NonceWordFilter
open NoncePadDuplexWire (request pre post code)
def cap (A : Machine 1) (L : ℕ) := A.time+L+1
noncomputable def check (A : Machine 1) (L : ℕ) := ParallelReplyRelay.machine (post (cap A L)) A L
noncomputable def width (A : Machine 1) (L : ℕ) := (check A L).time+cap A L
noncomputable def driver (A : Machine 1) (L : ℕ) :=
  let M := pre (width A L)
  KeyedMachineRelay.reduction M (check A L) M.time L
noncomputable def machine (p : MAC.Params) (f : PRF.Params) (h : ℕ) (eps : ℚ) (H : Impl UHF.sig) (A : Machine 1) :=
  NoncePadCompiler.compiled p f h eps H (driver A f.outLen)
noncomputable def oracle {σ : Type} (A : Machine 1) (L : ℕ) (tag : Fin 1 × W → StateT σ PMF W) :=
  ParallelReplyRelay.oracle (post (cap A L)) L (fun q s => tag (0,code (width A L) q.2) s)
theorem inner {σ : Type} (A : Machine 1) (L : ℕ) (tag : Fin 1 × W → StateT σ PMF W)
    (ht : ∀ q s,∀ z∈(tag (0,q) s).support,z.1.length≤L) (x : W) (s : σ) :
    (driver A L).runWith tag x s=A.runWith (oracle A L tag) x s := by
  let D := check A L
  let K := width A L
  let O := fun (q : Fin 1 × W) (s : σ) => tag (0,code K q.2) s
  have ev (q : W) (hq : q.length≤D.time) := NoncePadDuplexWire.raw K q (hq.trans (Nat.le_add_right D.time (cap A L)))
  have h := KeyedMachineRelay.law (pre K) (code K) D (pre K).time L ev (by
    intro q hq;apply MLoop.length_le_time_of_mem_run _ q _;rw [ev q hq];simp) tag (fun q => ht _) x s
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
  rw [inner _ _ _ (fun q s z hz => (CWR.ORf_state p f h eps H pad (0,q) s z hz).1)]
theorem command {σ : Type} (A : Machine 1) (L : ℕ) (tag : Fin 1 × W → StateT σ PMF W)
    (ht : ∀ q s,∀ z∈(tag (0,q) s).support,z.1.length≤L) (sign : Bool) (m t v : W) (s : σ)
    (fit : (request sign m t v).length≤A.time) :
    oracle A L tag (0,request sign m t v) s =
      (tag (0,v++m) s).map fun z => (if sign then z.1 else [decide (z.1=t)],z.2) := by
  let K := width A L
  let N := cap A L
  have big : N≤K := Nat.le_add_left ..
  have bound : (request sign m t v).length≤N := fit.trans (by dsimp [N,cap];omega)
  have sizes := bound
  simp [request,GGM.length_encodeTuple'] at sizes
  have hm : m.length≤N := by omega
  have ht' : t.length≤N := by omega
  have hv : v.length≤N := by omega
  have eq := (NoncePadDuplexWire.raw K _ (bound.trans big)).symm.trans
    (NoncePadDuplexWire.pack K sign m t v (hm.trans big) (ht'.trans big) (hv.trans big))
  have dest : code K (request sign m t v)=v++m := by
    have mem : code K (request sign m t v)∈(PMF.pure (code K (request sign m t v))).support := by simp
    rwa [eq,PMF.mem_support_pure_iff] at mem
  unfold oracle ParallelReplyRelay.oracle
  dsimp only
  rw [dest]
  conv_rhs => rw [←PMF.bind_pure_comp]
  apply Probability.PMF.bind_congr_on_support
  intro z hz
  have ha := ht (v++m) s z hz
  simp only [List.take_of_length_le ha,Function.comp_apply]
  rw [NoncePadDuplexWire.answer N z.1 sign m t v (ha.trans (by dsimp [N,cap];omega)) hm ht' hv,PMF.pure_map]
theorem packaged (bits h : ℕ) (f : PRF.Params) (lens : Finset ℕ) (eps : ℚ) (H : Impl UHF.sig)
    (F : Impl PRF.sig) (wf : PRF.WellFormed f F) (A : Machine 1) (sign : Bool) (k j m t v : W)
    (hk : k.length=h) (hj : j.length=f.keyLen) (hm : m.length∈lens) (hv : v.length=f.inLen)
    (fit : (request sign m t v).length≤A.time) :
    let p := NonceTagSecurity.base bits h f lens
    let O := CWR.ORf p f h eps H (PRF.evalOracle f.inLen (PRF.eval f F j))
    let P := NonceTagMachine.params p f
    let I := NonceTagMachine.system p f h eps H F
    oracle A f.outLen O (0,request sign m t v) (some k,()) =
      (if sign then NonceMAC.sign P I (k++j) m v else
        (NonceMAC.accepts P I (k++j) m t v).map encBit).map fun b => (b,some k,()) := by
  intro p O P I
  rw [command A _ O (fun q s z hz => (CWR.ORf_state p f h eps H _ (0,q) s z hz).1) _ _ _ _ _ fit]
  dsimp only [O,p,P,I]
  rw [NoncePadSigning.signs bits h f lens eps H F wf k j m v hk hj hm hv,
    NonceTagMachine.verify_law p f h eps H F _ _ _ _ (by simp [p,NonceTagSecurity.base,hk,hj]) hm hv]
  cases sign <;> simp [PMF.map_comp,Function.comp_def,encBit,p]
theorem cost (p : MAC.Params) (f : PRF.Params) (h : ℕ) (eps : ℚ) (H : Impl UHF.sig) (A : Machine 1) :
    let L := f.outLen
    let M := pre (width A L)
    (machine p f h eps H A).cost ≤ NoncePadCompiler.factor p f h eps H*
      (KeyedMachineRelay.overhead M (check A L).time M.time L*
        (ParallelReplyRelay.factor (post (cap A L)) A.time L*A.cost)) := by
  intro L M
  apply (NoncePadCompiler.cost p f h eps H (driver A L)).trans
  apply Nat.mul_le_mul_left
  exact (InlineFwd.cost_fwdMachine_le _ ..).trans (Nat.mul_le_mul_left _ (ParallelReplyRelay.cost _ _ _))
end Foundations.NoncePadDuplexMachine
