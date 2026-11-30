import Definitions.Def_Foundations_NonceCBCChallenge
import Definitions.Def_Foundations_NonceChallengeUniform
import Mathlib.Data.Set.Finite.List

namespace Foundations.NonceCBCMaskHost
open SigabaNeo Cslib Probability.PMF NonceSealTape NonceChallengeHost
open NonceDerivedCipher (nonce)

noncomputable def challenger (p : NonceCipher.Params) (E : Cipher.Params) (q : BlockCipher.Params)
    (L : ℕ) (k : W) (B : Impl BlockCipher.sig) (b : Bool) (A : Machine 1) :=
  machine p E (NonceCBCChallenge.impl E q L k B) q.blockLen true b A

noncomputable def workload (p : NonceCipher.Params) (E : Cipher.Params) (q : BlockCipher.Params) (L T e a : ℕ) :=
  budget p E T q.blockLen (NonceCBCChallenge.factor E q L*e^6) a

theorem cost (p : NonceCipher.Params) (E : Cipher.Params) (q : BlockCipher.Params)
    (L : ℕ) (k : W) (B : Impl BlockCipher.sig) (b : Bool) (A : Machine 1) (hk : k.length=q.keyLen) :
    (challenger p E q L k B b A).cost≤workload p E q L A.time (B.machine BlockCipher.Alg.enc).cost A.cost := by
  apply (NonceChallengeHost.cost p E _ _ true b A).trans
  have h := NonceCBCChallenge.cost E q L k B hk
  dsimp only [workload,budget,NonceChallengeAdaptive.workload,NonceChallengeExchange.scale,
    NonceChallengeReply.budget,NonceSealTape.glueBudget,NonceSealTape.width,Carry.onFirstFactor,RevocationTree.Call.singleCost]
  gcongr

theorem averaged (p : NonceCipher.Params) (E : Cipher.Params) (q : BlockCipher.Params) (F : PRF.Params)
    (L : ℕ) (B : Impl BlockCipher.sig) (hc : BlockCipher.Correct q B) (hi : F.inLen=p.nonceLen)
    (ho : F.outLen=q.blockLen) (ml : ∀ m,NonceCipher.IsMsg p m → CTR.blocks q.blockLen m≤L)
    (md : ∀ m,NonceCipher.IsMsg p m → CTR.blocks q.blockLen m*q.blockLen=m.length)
    (b : Bool) (A : Machine 1) (law : PMF (W → PMF W))
    (hf : ∀ f∈law.support,∀ z,z.length=F.inLen → ∀ k∈(f z).support,k.length=F.outLen) :
    (uniformWord q.keyLen).bind (fun k => PRF.prfExp F law (challenger p E q L k B b A)) =
      (MaskedNonceCBC.game p q B law b A).map (fun z => (z.1,())) := by
  unfold MaskedNonceCBC.game
  rw [PMF.map_bind]
  apply bind_congr_on_support
  intro k hk
  unfold PRF.prfExp
  rw [PMF.map_bind]
  apply bind_congr_on_support
  intro f h
  apply observed
  apply NonceChallengeExperiment.step
  intro l r iv hl eq hv us
  have hr : NonceCipher.IsMsg p r := by change r.length∈p.msgLens;rw [←eq];exact hl
  have hm : NonceCipher.IsMsg p (if b then r else l) := by cases b <;> assumption
  have hlen : iv.length=F.inLen := hv.trans hi.symm
  simp only [NonceChallengeExchange.answer,ite_true,PRF.evalOracle,hlen,PMF.bind_map,Function.comp_def,PMF.map_comp,
    NonceDerivedCipher.nonce_index _ _ hv,PMF.map_bind]
  apply bind_congr_on_support
  intro z hz
  have ha := (hf f h iv hlen z hz).trans ho
  rw [List.take_of_length_le ha.le,NonceCBCChallenge.encrypt E q L k B hc
    (BitString.length_of_mem_support_uniformList hk) z _ ha (ml _ hm) (md _ hm)]
  simp [NonceChallengeReply.publish,Function.comp_def]

theorem gap (p : NonceCipher.Params) (E : Cipher.Params) (q : BlockCipher.Params) (F : PRF.Params)
    (L : ℕ) (I : Impl PRF.sig) (B : Impl BlockCipher.sig) (hc : BlockCipher.Correct q B)
    (hw : PRF.WellFormed F I) (hi : F.inLen=p.nonceLen) (ho : F.outLen=q.blockLen)
    (ml : ∀ m,NonceCipher.IsMsg p m → CTR.blocks q.blockLen m≤L)
    (md : ∀ m,NonceCipher.IsMsg p m → CTR.blocks q.blockLen m*q.blockLen=m.length)
    (b : Bool) (A : Machine 1) :
    ∃ k : W, k.length=q.keyLen ∧ let C := challenger p E q L k B b A
      C.cost≤workload p E q L A.time (B.machine BlockCipher.Alg.enc).cost A.cost ∧
      |outputsOne (MaskedNonceCBC.game p q B (PRF.realFun F I) b A)-
        outputsOne (MaskedNonceCBC.game p q B (PRF.idealFun F) b A)| ≤
      |outputsOne (PRF.prfExp F (PRF.realFun F I) C)-outputsOne (PRF.prfExp F (PRF.idealFun F) C)| := by
  classical
  let μ := uniformWord q.keyLen
  let X := fun k => PRF.prfExp F (PRF.realFun F I) (challenger p E q L k B b A)
  let Y := fun k => PRF.prfExp F (PRF.idealFun F) (challenger p E q L k B b A)
  let score := fun k => |outputsOne (X k)-outputsOne (Y k)|
  have fin : μ.support.Finite := (List.finite_length_le Bool q.keyLen).subset
    (fun _ h => (BitString.length_of_mem_support_uniformList h).le)
  obtain ⟨k,hk,hmax⟩ := fin.toFinset.exists_max_image score (by simpa using μ.support_nonempty)
  have hk' : k.length=q.keyLen := BitString.length_of_mem_support_uniformList (by simpa using hk : k∈μ.support)
  refine ⟨k,hk',cost _ _ _ _ _ _ _ _ hk',?_⟩
  have x := averaged p E q F L B hc hi ho ml md b A (PRF.realFun F I) (by
    intro f h z hl w ha; obtain ⟨k,hk,rfl⟩ := (PMF.mem_support_map_iff ..).mp h
    exact hw k z (BitString.length_of_mem_support_uniformList hk) hl w ha)
  have y := averaged p E q F L B hc hi ho ml md b A (PRF.idealFun F) (by
    intro f h z _ w ha; obtain ⟨g,_,rfl⟩ := (PMF.mem_support_map_iff ..).mp h
    rw [(PMF.mem_support_pure_iff ..).mp ha];exact PRF.funWord_length _)
  have hx := (congrArg outputsOne x).trans (NonceChallengeSecurity.erase _ (fun _ => ()))
  have hy := (congrArg outputsOne y).trans (NonceChallengeSecurity.erase _ (fun _ => ()))
  rw [←hx,←hy]
  exact CSKit.abs_outer_bind_sub_le μ X Y {z | z.1=[true]} (fun u hu => hmax u (by simpa using hu))

end Foundations.NonceCBCMaskHost
