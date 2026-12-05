import Definitions.Def_Foundations_SigmaPublicSampler
import Definitions.Def_Foundations_SchnorrIDC_Machines
import Definitions.Def_Foundations_Impl_SchnorrIDC_Spec
import Definitions.Def_Foundations_IDNativeInstances
import Definitions.Def_Foundations_IDHonestReply
/-! # The generated Schnorr key and publicly simulated transcript stream
The two native protocols use the same encoded group statement. On arbitrary
commitments the bounded verifier uses cutW. Only the analytic decoding of a
public key uses the inverse of an injective encoding. -/
namespace Foundations.SchnorrGeneratedViews
open SigabaNeo Cslib DLog Schnorr SchnorrID NumberKit SigmaProtocol SigmaVariableRelay
abbrev W := List Bool
def statement (P : ZpParams) (hv : P.Valid) (a : ℕ) : (rel P).Y := by
  letI := fact_p hv
  refine ⟨(Schnorr.gen P^a).val,lt_two_pow_width P (ZMod.val_lt _),a,?_⟩
  rw [Schnorr.gen,←Nat.cast_pow,ZMod.val_natCast]
noncomputable def decode (P : ZpParams) (hv : P.Valid) : W → (rel P).Y :=
  letI : Nonempty (rel P).Y := ⟨statement P hv 0⟩
  Function.invFun (rel P).encY
theorem decoded (P : ZpParams) (hv : P.Valid) (a : ℕ) : decode P hv (vkOf P a)=statement P hv a := by
  letI : Nonempty (rel P).Y := ⟨statement P hv 0⟩
  exact Function.leftInverse_invFun (rel P).encY.injective (statement P hv a)
noncomputable abbrev J (P : ZpParams) (p : Params) (t : ℕ) := SchnorrM.SchnorrImpl.impl P p t
noncomputable abbrev I (P : ZpParams) (p : Params) (d : ID.Params) (t : ℕ) :=
  SchnorrIDM.IDImpl.implI P d p.chalLen t
noncomputable def sampler (P : ZpParams) (p : Params) (d : ID.Params) (t : ℕ) :=
  let H := (ID.paramsWord d).length
  IDFixedChallengeRelay.publicSampler H P.width p.chalLen (adapter (J P p t) (paramsWord (rel P) p) H P.width p.chalLen)
theorem key (P : ZpParams) (p : Params) (d : ID.Params) (t : ℕ) (hv : P.Valid)
    (k : W × W) (hk : k∈(ID.gen d (I P p d t)).support) :
    ∃ a : ℕ,a<P.q ∧ k=(vkOf P a,sc P a) := by
  have L := SchnorrIDM.IDImpl.lawsC (p:=d) (ℓ:=p.chalLen) (t:=t) hv
  rw [L.gen,PMF.mem_support_map_iff] at hk
  obtain ⟨a,ha,rfl⟩ := hk
  exact ⟨a,Schnorr.lt_of_mem_support_expSampler hv.2.1.pos ha,rfl⟩
theorem law (P : ZpParams) (p : Params) (d : ID.Params) (t : ℕ) (hv : P.Valid)
    (cap : 2^p.chalLen≤P.q) (a : ℕ) : IDDirectBridge.Laws d (I P p d t) p.chalLen (vkOf P a) (cutW P)
      (Accepting p (J P p t) (decode P hv (vkOf P a))) := by
  rw [decoded]
  have L := SchnorrIDM.IDImpl.lawsC (p:=d) (ℓ:=p.chalLen) (t:=t) hv
  have S := SchnorrM.SchnorrImpl.laws p t hv cap
  refine ⟨L.verify1 a,?_⟩
  intro u c z len b hb
  exact (L.verify2 a u c z len b hb).trans (S.verify (statement P hv a) u c z len).symm
theorem sample (P : ZpParams) (p : Params) (d : ID.Params) (t : ℕ) (hv : P.Valid)
    (cap : 2^p.chalLen≤P.q) (a : ℕ) : (sampler P p d t).run (IDRelayGame.input d (vkOf P a))=simTr P p.chalLen t a := by
  have len : (vkOf P a).length=P.width := length_grp_width _
  unfold sampler
  rw [←len,IDFixedChallengeRelay.sampled]
  unfold simTr
  apply Probability.PMF.bind_congr_on_support
  intro c hc
  have n := BitString.length_of_mem_support_uniformList hc
  have run := SigmaVariableRelay.run (rel P) p (J P p t) (ID.paramsWord d) c (statement P hv a)
  change (adapter _ _ _ (vkOf P a).length c.length).run (encodeTuple [c,ID.paramsWord d,vkOf P a])=_ at run
  rw [n,(SchnorrM.SchnorrImpl.laws p t hv cap).simulate _ _ n,PMF.map_comp] at run
  simpa only [Function.comp_def,len,statement] using run
def width (P : ZpParams) (h : ℕ) := 2*(P.width+h+(Nat.log2 P.q+1))+3
private theorem trLen (P : ZpParams) (b a : ℕ) (c : W) :
    (encodeTuple [grp P b,c,sc P a]).length=width P c.length := by
  simp [GGM.length_encodeTuple',grp,sc,DLog.GroupDesc.encScalar,DLog.ZpParams.desc,bitsLE,width];omega
theorem fits (P : ZpParams) (p : Params) (d : ID.Params) (t : ℕ) (hv : P.Valid)
    (cap : 2^p.chalLen≤P.q) (a : ℕ) (ha : a<P.q) (w : W) (hw : w∈((sampler P p d t).run (IDRelayGame.input d (vkOf P a))).support) :
    w.length≤IDHonestReply.limit (I P p d t) := by
  rw [sample P p d t hv cap a,simTr,PMF.mem_support_bind_iff] at hw
  obtain ⟨c,hc,hh⟩ := hw
  obtain ⟨z,_,rfl⟩ := (PMF.mem_support_map_iff ..).mp hh
  rw [trLen,BitString.length_of_mem_support_uniformList hc]
  let K := I P p d t
  obtain ⟨w,hw⟩ := (IDTranscript.transcript d K (vkOf P a) (sc P a)).support_nonempty
  have max := IDHonestReply.transcript d K (vkOf P a) (sc P a) w hw
  rw [IDTranscript.transcript,honest_transcriptC hv (SchnorrIDM.IDImpl.lawsC hv) ha,PMF.mem_support_bind_iff] at hw
  obtain ⟨b,_,hc'⟩ := hw
  obtain ⟨c',h',rfl⟩ := (PMF.mem_support_map_iff ..).mp hc'
  simpa only [trLen,BitString.length_of_mem_support_uniformList h'] using max
end Foundations.SchnorrGeneratedViews
