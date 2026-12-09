import Definitions.Def_Foundations_NonceDerivedCipher

namespace Foundations.NonceDerivedCipher
open Cslib SigabaNeo FreshNonceHybrid Probability.PMF

def nonce (n : ℕ) (i : Fin (2^n)) := PRF.funWord ((BitString.equivFin n).symm i)

theorem nonce_index (n : ℕ) (v : List Bool) (h : v.length = n) :
    nonce n (BitString.equivFin n (PRF.wordFun n v)) = v := by
  subst n
  simp [nonce,PRF.funWord_wordFun]

theorem nonce_inj (n : ℕ) : Function.Injective (nonce n) := by
  intro i j h
  exact (BitString.equivFin n).symm.injective (List.ofFn_injective h)

noncomputable def hybrid (s : ℕ) (F : PRF.Params) (E : Cipher.Params) (J : Impl Cipher.sig)
    (law : PMF (List Bool → PMF (List Bool))) (b : Bool) (A : Machine 1) :=
  let p := params s F E
  law.bind fun f => A.runWith (handler (NonceCounterSchedule.Game.parse p b)
    (fun i m => (f (nonce F.inLen i)).bind fun z => Cipher.enc E J z m)) (NonceCipher.paramsWord p) []

theorem real (s : ℕ) (F : PRF.Params) (E : Cipher.Params) (I : Impl PRF.sig) (J : Impl Cipher.sig)
    (det : (J.machine Cipher.Alg.enc).Deterministic) (hf : PRF.WellFormed F I) (b : Bool) (A : Machine 1) :
    (hybrid s F E J (PRF.realFun F I) b A).map (fun z => (z.1,z.2.map (nonce F.inLen))) =
      NonceCipher.ncpaExp (params s F E) (impl s F E I J det) b A := by
  let p := params s F E
  let out := impl s F E I J det
  rw [hybrid,PRF.realFun,PMF.bind_map,PMF.map_bind,NonceCipher.ncpaExp]
  apply bind_congr_on_support
  intro k hk
  have hk' := BitString.length_of_mem_support_uniformList hk
  apply ProbOracleComp.runWith_map_state _ (NonceCipher.ncpaOracle p out b k) (List.map (nonce F.inLen))
  intro q used
  rcases h : decodeArgs 3 q.2 with _ | ⟨_ | ⟨x,_ | ⟨y,_ | ⟨v,_ | ⟨w,rest⟩⟩⟩⟩⟩ <;>
    simp only [handler,NonceCounterSchedule.Game.parse,NonceCipher.ncpaOracle,h,PMF.pure_map] <;> try exact PMF.pure_map _ _
  by_cases hv : NonceCipher.IsMsg p x ∧ NonceCipher.IsMsg p y ∧ x.length=y.length ∧ v.length=p.nonceLen
  · let i := BitString.equivFin F.inLen (PRF.wordFun F.inLen v)
    have hi : nonce F.inLen i = v := nonce_index _ _ hv.2.2.2
    have hu : v ∈ used.map (nonce F.inLen) ↔ i ∈ used := by
      rw [← hi,List.mem_map]
      exact ⟨fun ⟨j,hj,e⟩ => (nonce_inj _ e) ▸ hj, fun hj => ⟨_,hj,rfl⟩⟩
    have hm : Cipher.IsMsg E (if b then y else x) := by cases b <;> simp [hv.1,hv.2.1];exact hv.1;exact hv.2.1
    have he := enc s F E I J det hf k (if b then y else x) v hk' hm hv.2.2.2
    have idx : (BitString.equivFin (params s F E).nonceLen) (PRF.wordFun (params s F E).nonceLen v) = i := rfl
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
      let D := Cipher.enc E J (key F I k v) (if b then y else x)
      change PMF.map (fun z : List Bool × List (Fin (2^F.inLen)) => (z.1,z.2.map (nonce F.inLen)))
        (D.map (fun w => (w,i::used))) = D.map (fun w => (w,v::used.map (nonce F.inLen)))
      rw [PMF.map_comp]
      simp only [Function.comp_def,List.map_cons,hi,key]
  · have hn : ¬(NonceCipher.IsMsg p x ∧ NonceCipher.IsMsg p y ∧ x.length=y.length ∧ v.length=p.nonceLen ∧
          v ∉ used.map (nonce F.inLen)) := fun e => hv ⟨e.1,e.2.1,e.2.2.1,e.2.2.2.1⟩
    dsimp only [p] at *
    simp only [hv,hn,if_false]
    exact PMF.pure_map _ _

theorem ideal (s : ℕ) (F : PRF.Params) (E : Cipher.Params) (J : Impl Cipher.sig)
    (hlen : F.outLen=E.keyLen) (b : Bool) (A : Machine 1) :
    hybrid s F E J (PRF.idealFun F) b A =
      A.runWith (handler (NonceCounterSchedule.Game.parse (params s F E) b)
        (fun _ m => Cipher.cipherLaw E J m)) (NonceCipher.paramsWord (params s F E)) [] := by
  let e := (BitString.equivFin F.inLen).symm.toEmbedding
  let D := fun _ : Fin (2^F.inLen) => uniformOfFintype (BitString F.outLen)
  let ans := fun z : BitString F.outLen => Cipher.enc E J (PRF.funWord z)
  have fresh := FreshNonceHybrid.empty D (NonceCounterSchedule.Game.parse (params s F E) b) ans
    (A.machine.runOracle A.time (NonceCipher.paramsWord (params s F E)))
  have tab : (uniformOfFintype (PRF.Funs F.inLen F.outLen)).map (fun f j => f (e j)) =
      uniformOfFintype (Fin (2^F.inLen) → BitString F.outLen) := uniformOfFintype_pi_map_comp_embedding _
  simp only [D,pi_uniformOfFintype,← tab,PMF.bind_map,Function.comp_def] at fresh
  have hu : uniformWord E.keyLen = (uniformOfFintype (BitString F.outLen)).map PRF.funWord := by
    rw [← hlen]
    rfl
  simp only [hybrid,PRF.idealFun,PMF.bind_map,Function.comp_def,PRF.applyFun,nonce,PRF.wordFun_funWord,
    PMF.pure_bind,Machine.runWith,e,Equiv.coe_toEmbedding,ans,Cipher.cipherLaw,hu,params] at fresh ⊢
  exact fresh

end Foundations.NonceDerivedCipher
