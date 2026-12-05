import Definitions.Def_Foundations_NonceCBCCipher

namespace Foundations.NonceCBCGame
open SigabaNeo Cslib Probability.PMF FreshNonceHybrid NonceDerivedCipher
open NonceSealTape (W)
open NonceCBCKeyWire (params)

theorem fixed (s : ℕ) (F : PRF.Params) (q : BlockCipher.Params) (E : Cipher.Params) (L : ℕ)
    (I : Impl PRF.sig) (B : Impl BlockCipher.sig) (hf : PRF.WellFormed F I) (hc : BlockCipher.Correct q B)
    (ho : F.outLen=q.blockLen) (ml : ∀ m,Cipher.IsMsg E m → CTR.blocks q.blockLen m≤L)
    (md : ∀ m,Cipher.IsMsg E m → CTR.blocks q.blockLen m*q.blockLen=m.length)
    (a k : W) (ha : a.length=F.keyLen) (hk : k.length=q.keyLen) (b : Bool) (A : Machine 1) :
    let p := NonceCBCKeyWire.params s F q E
    (A.runWith (handler (NonceCounterSchedule.Game.parse p b) (fun i m =>
      (PRF.eval F I a (nonce F.inLen i)).bind fun iv =>
        CBC.chainW (BlockCipher.enc q B k) iv (CBC.chunks q.blockLen (CTR.blocks q.blockLen m) m)))
      (NonceCipher.paramsWord p) []).map (fun z => (z.1,z.2.map (nonce F.inLen))) =
      A.runWith (NonceCipher.ncpaOracle p (NonceCBCCipher.impl s F q E L I B) b (a++k)) (NonceCipher.paramsWord p) [] := by
  intro p
  let out := NonceCBCCipher.impl s F q E L I B
  apply ProbOracleComp.runWith_map_state _ (NonceCipher.ncpaOracle p out b (a++k)) (List.map (nonce F.inLen))
  intro query used
  rcases h : decodeArgs 3 query.2 with _ | ⟨_ | ⟨x,_ | ⟨y,_ | ⟨v,_ | ⟨w,rest⟩⟩⟩⟩⟩ <;>
    simp only [handler,NonceCounterSchedule.Game.parse,NonceCipher.ncpaOracle,h,PMF.pure_map] <;> try exact PMF.pure_map _ _
  by_cases hv : NonceCipher.IsMsg p x ∧ NonceCipher.IsMsg p y ∧ x.length=y.length ∧ v.length=p.nonceLen
  · let i := BitString.equivFin F.inLen (PRF.wordFun F.inLen v)
    have hi : nonce F.inLen i = v := nonce_index _ _ hv.2.2.2
    have hu : v ∈ used.map (nonce F.inLen) ↔ i ∈ used := by
      rw [← hi,List.mem_map]
      exact ⟨fun ⟨j,hj,e⟩ => (nonce_inj _ e) ▸ hj, fun hj => ⟨_,hj,rfl⟩⟩
    have hm : Cipher.IsMsg E (if b then y else x) := by cases b <;> simp [hv.1,hv.2.1];exact hv.1;exact hv.2.1
    have he := NonceCBCCipher.enc s F q E L I B hf hc ho a k (if b then y else x) v ha hk hv.2.2.2 (ml _ hm) (md _ hm)
    have idx : (BitString.equivFin (NonceCBCKeyWire.params s F q E).nonceLen) (PRF.wordFun (NonceCBCKeyWire.params s F q E).nonceLen v) = i := rfl
    dsimp only [p,out] at *
    simp only [hv,if_true,Option.pure_def,idx, hv.1,hv.2.1,hv.2.2.1,hv.2.2.2,true_and,hu]
    split
    next hused =>
      have hh : i ∈ used := hused
      simp only [hh,not_true_eq_false,ite_false]
      exact PMF.pure_map _ _
    next hfresh =>
      have hh : i ∉ used := hfresh
      simp only [hh,not_false_eq_true,ite_true,hi,he,CTRI.eval_eq_outF,PMF.pure_bind]
      let D := CBC.chainW (BlockCipher.enc q B k) (key F I a v) (CBC.chunks q.blockLen (CTR.blocks q.blockLen (if b then y else x)) (if b then y else x))
      change PMF.map (fun z : List Bool × List (Fin (2^F.inLen)) => (z.1,z.2.map (nonce F.inLen)))
        (D.map (fun w => (w,i::used))) = D.map (fun w => (w,v::used.map (nonce F.inLen)))
      rw [PMF.map_comp]
      simp only [Function.comp_def,List.map_cons,hi,key]
  · have hn : ¬(NonceCipher.IsMsg p x ∧ NonceCipher.IsMsg p y ∧ x.length=y.length ∧ v.length=p.nonceLen ∧
          v ∉ used.map (nonce F.inLen)) := fun e => hv ⟨e.1,e.2.1,e.2.2.1,e.2.2.2.1⟩
    dsimp only [p] at *
    simp only [hv,hn,if_false]
    exact PMF.pure_map _ _

theorem real (s : ℕ) (F : PRF.Params) (q : BlockCipher.Params) (E : Cipher.Params) (L : ℕ)
    (I : Impl PRF.sig) (B : Impl BlockCipher.sig) (hf : PRF.WellFormed F I) (hc : BlockCipher.Correct q B)
    (ho : F.outLen=q.blockLen) (ml : ∀ m,Cipher.IsMsg E m → CTR.blocks q.blockLen m≤L)
    (md : ∀ m,Cipher.IsMsg E m → CTR.blocks q.blockLen m*q.blockLen=m.length)
    (b : Bool) (A : Machine 1) :
    let p := NonceCBCKeyWire.params s F q E
    (MaskedNonceCBC.game p q B (PRF.realFun F I) b A).map (fun z => (z.1,z.2.map (nonce F.inLen))) =
      NonceCipher.ncpaExp p (NonceCBCCipher.impl s F q E L I B) b A := by
  intro p
  rw [MaskedNonceCBC.game,PRF.realFun,NonceCipher.ncpaExp,show uniformWord p.keyLen=_ from BitString.uniformList_add F.keyLen q.keyLen,
    PMF.bind_bind,PMF.map_bind]
  simp only [PMF.bind_map,Function.comp_def,PMF.map_bind]
  rw [PMF.bind_comm]
  apply bind_congr_on_support
  intro a ha
  apply bind_congr_on_support
  intro k hk
  exact fixed s F q E L I B hf hc ho ml md a k (BitString.length_of_mem_support_uniformList ha)
    (BitString.length_of_mem_support_uniformList hk) b A

end Foundations.NonceCBCGame
