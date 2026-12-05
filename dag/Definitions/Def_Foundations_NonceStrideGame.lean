import Definitions.Def_Foundations_NonceStrideCipher
import Definitions.Def_Foundations_NonceCounterQueryBound
import Definitions.Def_Foundations_NonceDerivedGame

namespace Foundations.NonceStrideGame
open SigabaNeo Cslib FreshNonceHybrid NonceCounterSchedule NonceCounterSchedule.Game
open NonceCounterWire (params)
open NonceDerivedCipher (nonce nonce_index nonce_inj)
open NonceStrideMultiply (base)

theorem input_list (q : PRF.Params) (v L : ℕ) (hn : 2^v*L ≤ 2^q.inLen) (x : List Bool) (hx : x.length=v) :
    inputs q _ L hn (BitString.equivFin v (PRF.wordFun v x)) =
      (List.range' 0 L).map (CTR.ctrW q.inLen (base q.inLen L x)) := by
  apply List.ext_getElem
  · simp [inputs]
  · intro j h₁ h₂
    have hj : j < L := by simpa [inputs] using h₁
    let a := BitString.equivFin v (PRF.wordFun v x)
    let b : Fin L := ⟨j,hj⟩
    have h := NonceStrideMultiply.address q.inLen v L x hx hn b
    have g := NonceCounterSchedule.address q.inLen (2^v) (2^v) L hn (Function.Embedding.refl _) a b
    have eq : addresses q.inLen _ L hn (finProdFinEquiv (a,b)) = CTR.ctr q.inLen (PRF.wordFun q.inLen (base q.inLen L x)) j := by
      apply (BitString.equivFin _).injective
      apply Fin.ext
      change (BitString.equivFin _ (schedule _ _ _ _ _ _ _)).val = _
      rw [g]
      simpa only [CTR.ctrW,PRF.wordFun_funWord,Function.Embedding.refl_apply] using h.symm
    simpa [inputs,a,b,CTR.ctrW] using congrArg PRF.funWord eq

theorem collect_pad (q : PRF.Params) (f : List Bool → PMF (List Bool)) (x : List Bool) (j L : ℕ) :
    PRFOutputBlocks.collect q f ((List.range' j L).map (CTR.ctrW q.inLen x)) = CTR.padW q.inLen f x j L := by
  induction L generalizing j with
  | zero => rfl
  | succ L ih =>
    simp only [List.range'_succ,List.map_cons,PRFOutputBlocks.collect,CTR.padW,ih,PRF.evalOracle,
      CTRR.length_ctrW,ite_true,PMF.map_comp,Function.comp_def]
    simp <;> rfl

theorem reply_enc (p : Cipher.Params) (q : PRF.Params) (v L : ℕ) (f : Impl PRF.sig)
    (hf : PRF.WellFormed q f) (hk : p.keyLen=q.keyLen) (hn : 2^v*L ≤ 2^q.inLen) (ho : 0<q.outLen)
    (k m x : List Bool) (hK : k.length=p.keyLen) (hm : Cipher.IsMsg p m) (hx : x.length=v) :
    reply q _ L hn (PRF.eval q f k) (BitString.equivFin v (PRF.wordFun v x)) m =
      NonceCipher.enc (params p v) (NonceStrideCipher.impl p q v L f) k m x := by
  rw [reply,input_list _ _ _ _ _ hx,collect_pad,NonceStrideCipher.law _ _ _ _ _ hf hk hn _ _ _ hK hm hx]
  simp [CTRPad.rounds,ho.ne']

theorem real (p : Cipher.Params) (F : PRF.Params) (v L : ℕ) (I : Impl PRF.sig)
    (hf : PRF.WellFormed F I) (hk : p.keyLen=F.keyLen) (hn : 2^v*L ≤ 2^F.inLen) (ho : 0<F.outLen)
    (b : Bool) (A : Machine 1) :
    (hybrid (params p v) F L hn (PRF.realFun F I) b A).map (fun z => (z.1,z.2.map (nonce v))) =
      NonceCipher.ncpaExp (params p v) (NonceStrideCipher.impl p F v L I) b A := by
  let P := params p v
  let M := NonceStrideCipher.impl p F v L I
  unfold NonceCounterSchedule.Game.hybrid
  rw [PRF.realFun,PMF.bind_map,PMF.map_bind,NonceCipher.ncpaExp]
  change (uniformWord F.keyLen).bind _ = (uniformWord p.keyLen).bind _
  rw [hk]
  apply Probability.PMF.bind_congr_on_support
  intro k hK
  have hK' := (BitString.length_of_mem_support_uniformList hK).trans hk.symm
  apply ProbOracleComp.runWith_map_state _ (NonceCipher.ncpaOracle P M b k) (List.map (nonce v))
  intro q used
  rcases h : decodeArgs 3 q.2 with _ | ⟨_ | ⟨x,_ | ⟨y,_ | ⟨z,_ | ⟨w,rest⟩⟩⟩⟩⟩ <;>
    simp only [handler,parse,NonceCipher.ncpaOracle,h] <;> try exact PMF.pure_map _ _
  by_cases hv : NonceCipher.IsMsg P x ∧ NonceCipher.IsMsg P y ∧ x.length=y.length ∧ z.length=P.nonceLen
  · let i := BitString.equivFin v (PRF.wordFun v z)
    have hi : nonce v i=z := nonce_index _ _ hv.2.2.2
    have hu : z ∈ used.map (nonce v) ↔ i ∈ used := by
      rw [← hi,List.mem_map]
      exact ⟨fun ⟨j,hj,e⟩ => (nonce_inj _ e) ▸ hj,fun hj => ⟨_,hj,rfl⟩⟩
    have hm : Cipher.IsMsg p (if b then y else x) := by cases b; exact hv.1; exact hv.2.1
    have he : reply F _ L hn (PRF.eval F I k) i (if b then y else x) =
        NonceCipher.enc P M k (if b then y else x) z := reply_enc _ _ _ _ _ hf hk hn ho _ _ _ hK' hm hv.2.2.2
    have idx : (BitString.equivFin (params p v).nonceLen) (PRF.wordFun (params p v).nonceLen z) = i := rfl
    dsimp only [P,M] at *
    simp only [hv,ite_true,Option.pure_def,idx,hv.1,hv.2.1,hv.2.2.1,hv.2.2.2,true_and,hu]
    split
    next hused =>
      have hh : i ∈ used := hused
      simp only [hh,not_true_eq_false,ite_false]
      exact PMF.pure_map _ _
    next hfresh =>
      have hh : i ∉ used := hfresh
      simp only [hh,not_false_eq_true,ite_true,he]
      let D := NonceCipher.enc P M k (if b then y else x) z
      change PMF.map (fun r : List Bool × List (Fin (2^v)) => (r.1,r.2.map (nonce v)))
        ((reply F (2^v) L hn (PRF.eval F I k) i (if b then y else x)).map (fun w => (w,i::used))) = D.map (fun w => (w,z::used.map (nonce v)))
      rw [he,PMF.map_comp]
      simp only [Function.comp_def,List.map_cons,hi,D,P,M]
  · have hz : ¬(NonceCipher.IsMsg P x ∧ NonceCipher.IsMsg P y ∧ x.length=y.length ∧ z.length=P.nonceLen ∧
          z ∉ used.map (nonce v)) := fun e => hv ⟨e.1,e.2.1,e.2.2.1,e.2.2.2.1⟩
    dsimp only [P] at *
    simp only [hv,hz,ite_false]
    exact PMF.pure_map _ _

end Foundations.NonceStrideGame
