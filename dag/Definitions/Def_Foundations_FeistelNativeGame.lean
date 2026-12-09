import Definitions.Def_Foundations_FeistelThreeTape

/-! Match the compiled three-round cipher's native chosen-plaintext games
to the typed Feistel experiments on the same adaptive adversary. -/
namespace Foundations.FeistelNativeGame
open Cslib SigabaNeo Crypto.LubyRackoff FeistelThreeGame FeistelThreeTape Probability.PMF

theorem halves_word (n : ℕ) (z : BitString n × BitString n) :
    PRF.funWord (halves n z) = pairWord z := by
  change List.ofFn _ = List.ofFn _ ++ List.ofFn _
  rw [List.ofFn_add]
  congr 1 <;> congr 1 <;> funext i
  · change Sum.elim z.1 z.2 ((finSumFinEquiv.symm (Fin.castAdd n i))) = _
    rw [finSumFinEquiv_symm_apply_castAdd]
    rfl
  · change Sum.elim z.1 z.2 ((finSumFinEquiv.symm (Fin.natAdd n i))) = _
    rw [finSumFinEquiv_symm_apply_natAdd]
    rfl

def keys {k : ℕ} (a : Fin 3 → BitString k) := PRF.funWord (a 0) ++ PRF.funWord (a 1) ++ PRF.funWord (a 2)

theorem keys_uniform (k : ℕ) :
    (uniformOfFintype (Fin 3 → BitString k)).map keys = uniformWord (3*k) := by
  change _ = (uniformOfFintype (BitString (3*k))).map PRF.funWord
  rw [← uniformOfFintype_map_equiv (PRFOutputBlocks.flattenEquiv 3 k),PMF.map_comp]
  congr 1
  funext a
  rw [Function.comp_apply,PRFOutputBlocks.flatten_eq]
  simp [keys,List.ofFn_succ,List.append_assoc]

theorem encrypt (u s k n : ℕ) (I : Impl PRF.sig) (hf : PRF.WellFormed (params s k n) I)
    (a : Fin 3 → BitString k) (z : BitString n × BitString n) :
    BlockCipher.enc (bcParams u k n) (impl u s k n I) (keys a) (pairWord z) =
      PMF.pure (pairWord (feistel3Cipher (round s k n I) a z)) := by
  rw [BlockCipher.enc,Glue.out1_eq_map _ _ rfl]
  change PMF.map _ ((mode u s k n I false).run _) = _
  rcases z with ⟨l,r⟩
  unfold keys
  rw [run _ _ _ _ _ hf (a 0) (a 1) (a 2) l r false,PMF.pure_map]
  simp [feistel3Cipher,PRFMAC.dec1_encodeTuple_single]

theorem word_oracle (n : ℕ) (f : Equiv.Perm (BitString n × BitString n)) :
    PRF.evalOracle (n+n) (BlockCipher.applyPerm ((halves n).permCongr f)) =
      (codec n).wordOracle (fun x => (StateT.lift (PMF.pure (f x)) : StateT Unit PMF _)) := by
  funext q s
  rcases q with ⟨o,w⟩
  by_cases hw : w.length = n+n
  · simp [PRF.evalOracle,hw,OracleCodec.wordOracle,codec,PRPSwitch.codec,OracleCodec.comap,
      OracleCodec.withOp,OracleCodec.bitString,BlockCipher.applyPerm,StateT.lift,StateT.map,Functor.map,PRF.funWord]
    rfl
  · simp [PRF.evalOracle,hw,OracleCodec.wordOracle,codec,PRPSwitch.codec,OracleCodec.comap,
      OracleCodec.withOp,OracleCodec.bitString]
    rfl

def bit (r : List Bool × Unit) := decide (r.1=[true])

theorem observed (u k n : ℕ) (A : Machine 1) (π : Equiv.Perm (BitString n × BitString n)) :
    (A.runWith (PRF.evalOracle (n+n) (BlockCipher.applyPerm ((halves n).permCongr π)))
      (BlockCipher.paramsWord (bcParams u k n)) ()).map bit =
    OracleComp.interpret (OracleComp.sumHandler ProbComp.unifOracle fun x => PMF.pure (π x))
      (observer u k n A) := by
  rw [word_oracle,Machine.runWith,← OracleCodec.runWith_adapt,ProbOracleComp.runWith_lift]
  simp [observer,OracleComp.interpret_map,PMF.map_comp,Function.comp_def,bit]
  rfl

theorem key_oracle (u s k n : ℕ) (I : Impl PRF.sig) (hf : PRF.WellFormed (params s k n) I)
    (a : Fin 3 → BitString k) :
    PRF.evalOracle (n+n) (BlockCipher.enc (bcParams u k n) (impl u s k n I) (keys a)) =
    PRF.evalOracle (n+n) (BlockCipher.applyPerm ((halves n).permCongr (feistel3Cipher (round s k n I) a))) := by
  apply PRPSwitch.evalOracle_congr
  intro x hx
  let z := (halves n).symm (PRF.wordFun _ x)
  have h : PRF.funWord (PRF.wordFun (n+n) x) = x := hx ▸ PRF.funWord_wordFun x
  have hz : pairWord z = x := by rw [← halves_word];exact ((congrArg PRF.funWord ((halves n).apply_symm_apply _)).trans h)
  rw [← hz,encrypt _ _ _ _ _ hf,BlockCipher.applyPerm,← halves_word n z,PRF.wordFun_funWord,
    Equiv.permCongr_apply,Equiv.symm_apply_apply,halves_word]

theorem real (u s k n : ℕ) (I : Impl PRF.sig) (hf : PRF.WellFormed (params s k n) I) (A : Machine 1) :
    (BlockCipher.bcExp (bcParams u k n) (BlockCipher.realPerm (bcParams u k n) (impl u s k n I)) A).map bit =
    ProbComp.eval (Crypto.PRP.realExperiment (feistel3Cipher (round s k n I)) (observer u k n A)) := by
  rw [Crypto.PRF.eval_realExperiment,BlockCipher.bcExp,BlockCipher.realPerm,PMF.bind_map,PMF.map_bind]
  change (uniformWord (3*k)).bind _ = _
  rw [← keys_uniform,PMF.bind_map]
  apply congrArg _
  funext a
  change (A.runWith (PRF.evalOracle (n+n) _) _ ()).map bit = _
  rw [key_oracle _ _ _ _ _ hf]
  exact observed ..

theorem ideal (u k n : ℕ) (A : Machine 1) :
    (BlockCipher.bcExp (bcParams u k n) (BlockCipher.idealPerm (bcParams u k n)) A).map bit =
      ProbComp.eval (Crypto.PRP.idealExperiment (observer u k n A)) := by
  rw [Crypto.PRP.eval_idealExperiment,BlockCipher.bcExp,BlockCipher.idealPerm,PMF.bind_map,PMF.map_bind]
  change (uniformOfFintype (Equiv.Perm (BitString (n+n)))).bind (fun π =>
    (A.runWith (PRF.evalOracle (n+n) (BlockCipher.applyPerm π)) (BlockCipher.paramsWord (bcParams u k n)) ()).map bit) = _
  rw [← uniformOfFintype_map_equiv (halves n).permCongr,PMF.bind_map]
  exact congrArg _ (funext (fun π => observed u k n A π))

end Foundations.FeistelNativeGame
