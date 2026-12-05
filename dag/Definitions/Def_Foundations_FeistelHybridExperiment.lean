import Definitions.Def_Foundations_FeistelHybridChallenger

namespace Foundations.FeistelHybridExperiment
open SigabaNeo Cslib Crypto.LubyRackoff FeistelThreeGame FeistelThreeTape
open FeistelHybridRounds (W next oracle)
open FeistelHybridDriver (output)
open FeistelHybridChallenger (machine outer factor)

def lift {n : ℕ} (F : Fin 3 → BitString n → BitString n) (j : Fin 3) (w : W) :=
  PRF.funWord (F j (PRF.wordFun n w))

private theorem roundWord {n : ℕ} (F : Fin 3 → BitString n → BitString n) (j : Fin 3)
    (z : BitString n × BitString n) :
    next (lift F j) (PRF.funWord z.1,PRF.funWord z.2) =
      (PRF.funWord (feistelRound (F j) z).1,PRF.funWord (feistelRound (F j) z).2) := by
  rcases z with ⟨l,r⟩
  simp only [next,lift,PRF.wordFun_funWord,feistelRound,Prod.mk.injEq,true_and]
  have h := CBC.wordFun_xorWord_funWord (PRF.funWord l) (PRF.funWord_length l) (F j r)
  rw [PRF.wordFun_funWord,add_comm] at h
  rw [←h]
  have hl : (OTP.xorWord (PRF.funWord l) (PRF.funWord (F j r))).length=n := by simp [PRF.funWord]
  exact (hl ▸ PRF.funWord_wordFun _).symm

theorem packet {n : ℕ} (F : Fin 3 → BitString n → BitString n) (z : BitString n × BitString n) :
    output n (lift F) (pairWord z) = pairWord (feistel3 (F 0) (F 1) (F 2) z) := by
  let l := PRF.funWord z.1
  let r := PRF.funWord z.2
  have hl : l.length=n := PRF.funWord_length _
  have hr : r.length=n := PRF.funWord_length _
  have ht : (l++r).take n=l := hl ▸ List.take_left
  have hd : (l++r).drop n=r := hl ▸ List.drop_left
  change output n (lift F) (l++r)=_
  simp only [output,List.length_append,hl,hr,ite_true,ht,hd]
  dsimp only [l,r]
  rw [roundWord,roundWord,roundWord]
  rfl

theorem host (n : ℕ) (F : Fin 3 → BitString n → BitString n) :
    outer n (lift F)=PRF.evalOracle (n+n)
      (BlockCipher.applyPerm ((halves n).permCongr (feistel3 (F 0) (F 1) (F 2)))) := by
  funext q s
  by_cases h : q.2.length=n+n
  · let z := (halves n).symm (PRF.wordFun (n+n) q.2)
    have hz : pairWord z=q.2 := by
      rw [←FeistelNativeGame.halves_word,Equiv.apply_symm_apply]
      exact h ▸ PRF.funWord_wordFun _
    simp only [outer,PRF.evalOracle,h,ite_true,BlockCipher.applyPerm,PMF.pure_map,Equiv.permCongr_apply]
    change PMF.pure (output n (lift F) q.2,s)=PMF.pure (PRF.funWord ((halves n) (feistel3 (F 0) (F 1) (F 2) z)),s)
    rw [FeistelNativeGame.halves_word,←packet,hz]
  · simp [outer,output,PRF.evalOracle,h]

theorem observed (u k n : ℕ) (hn : 0<n) (F : Fin 3 → BitString n → BitString n) (A : Machine 1) :
    (machine n A).cost≤factor n*A.cost ∧
    ((machine n A).runWith (oracle (lift F)) (BlockCipher.paramsWord (bcParams u k n)) ()).map FeistelNativeGame.bit =
      OracleComp.interpret (OracleComp.sumHandler ProbComp.unifOracle
        fun x => PMF.pure (feistel3 (F 0) (F 1) (F 2) x)) (observer u k n A) := by
  refine ⟨FeistelHybridChallenger.cost ..,?_⟩
  rw [FeistelHybridChallenger.run n hn (lift F) (fun j x _ => PRF.funWord_length _) A,host]
  exact FeistelNativeGame.observed ..

end Foundations.FeistelHybridExperiment
