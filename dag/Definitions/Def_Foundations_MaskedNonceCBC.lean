import Definitions.Def_Foundations_NonceMaskReduction

/-! Fresh-nonce CBC under a PRF-derived IV and an independent block cipher key. -/
namespace Foundations.MaskedNonceCBC
open SigabaNeo Cslib Probability.PMF FreshNonceHybrid NonceMaskReduction
open NonceCounterSchedule.Game (parse)
open NonceDerivedCipher (nonce)

noncomputable def evalBlock (p : BlockCipher.Params) (E : Impl BlockCipher.sig) (k m : Word) : ProbComp Word := do
  let M := E.machine BlockCipher.Alg.enc
  let y ← M.machine.run (ProbComp.uniform Bool) (fun o => o.elim0) M.time (encodeTuple [BlockCipher.paramsWord p,k,m])
  return (decodeTuple (BlockCipher.sig BlockCipher.Alg.enc).outputs.length y).getD 0 []

theorem block_law (p : BlockCipher.Params) (E : Impl BlockCipher.sig) (k m : Word) :
    ProbComp.eval (evalBlock p E k m) = BlockCipher.enc p E k m := by
  simp only [evalBlock,ProbComp.eval_bind,ProbComp.eval_pure,BlockCipher.enc,out1,Impl.run,PMF.map_comp,
    ← PMF.bind_pure_comp,PMF.bind_bind,PMF.pure_bind,Function.comp_def]
  rfl

def chain (f : Word → ProbComp Word) : Word → List Word → ProbComp Word
  | _,[] => pure []
  | iv,x::xs => do
    let c ← f (OTP.xorWord x iv)
    let rest ← chain f c xs
    return c++rest

theorem chain_law (f : Word → ProbComp Word) (iv : Word) (xs : List Word) :
    ProbComp.eval (chain f iv xs) = CBC.chainW (fun x => ProbComp.eval (f x)) iv xs := by
  induction xs generalizing iv with
  | nil => simp [chain,CBC.chainW]
  | cons x xs ih => simp [chain,CBC.chainW,ProbComp.eval_bind,ih,PMF.bind_pure_comp]

noncomputable def localCBC (p : BlockCipher.Params) (E : Impl BlockCipher.sig) (k : Word) : Local :=
  fun iv m => chain (evalBlock p E k) iv (CBC.chunks p.blockLen (CTR.blocks p.blockLen m) m)

theorem local_law (p : BlockCipher.Params) (E : Impl BlockCipher.sig) (k iv m : Word) :
    ProbComp.eval (localCBC p E k iv m) =
      CBC.chainW (BlockCipher.enc p E k) iv (CBC.chunks p.blockLen (CTR.blocks p.blockLen m) m) := by
  simp [localCBC,chain_law,block_law]

noncomputable def game (p : NonceCipher.Params) (q : BlockCipher.Params) (E : Impl BlockCipher.sig)
    (mask : PMF (Word → PMF Word)) (b : Bool) (A : Machine 1) :=
  (uniformWord q.keyLen).bind fun k => mask.bind fun f =>
    A.runWith (handler (parse p b) (fun i m => (f (nonce p.nonceLen i)).bind fun iv =>
      CBC.chainW (BlockCipher.enc q E k) iv (CBC.chunks q.blockLen (CTR.blocks q.blockLen m) m)))
      (NonceCipher.paramsWord p) []

noncomputable def program (p : NonceCipher.Params) (q : BlockCipher.Params) (E : Impl BlockCipher.sig)
    (b : Bool) (A : Machine 1) : Program (Word × List (Fin (2^p.nonceLen))) := do
  let k ← ProbOracleComp.sample (BitString.sampleList q.keyLen)
  translate p b (localCBC q E k) (A.machine.runOracle A.time (NonceCipher.paramsWord p)) []

theorem program_game (p : NonceCipher.Params) (q : BlockCipher.Params) (E : Impl BlockCipher.sig)
    (mask : PMF (Word → PMF Word)) (b : Bool) (A : Machine 1) :
    mask.bind (fun f => (ProbOracleComp.runWith (PRF.evalOracle p.nonceLen f) (program p q E b A) ()).map Prod.fst) =
      game p q E mask b A := by
  rw [game,PMF.bind_comm]
  apply congrArg _
  funext f
  simp only [program,ProbOracleComp.runWith_sample_bind,BitString.eval_sampleList,PMF.map_bind,
    simulate,local_law,Machine.runWith,uniformWord]

theorem calls_bound (p : NonceCipher.Params) (q : BlockCipher.Params) (E : Impl BlockCipher.sig)
    (b : Bool) (A : Machine 1) : ProbOracleComp.IsQueryBounded (program p q E b A) A.time := by
  have h := OracleComp.IsCostBounded.bind
    (ProbOracleComp.IsQueryBounded.sample (spec := fun _ : Query => Word) (BitString.sampleList q.keyLen))
    (fun k => calls p b (localCBC q E k) (Turing.MultiTapePTM.query_bounds_runOracle A.machine A.time (NonceCipher.paramsWord p)).1 [])
  simpa only [program,Nat.zero_add] using h

theorem drop_iv (n : ℕ) (g : Word → PMF Word) (m : Word) :
    (CBC.encLaw n g m).map (List.drop n) =
    (uniformWord n).bind (fun iv => CBC.chainW g iv (CBC.chunks n (CTR.blocks n m) m)) := by
  rw [CBC.encLaw,PMF.map_bind]
  apply Probability.PMF.bind_congr_on_support
  intro iv hv
  have hi : iv.length=n := BitString.length_of_mem_support_uniformList hv
  rw [PMF.map_comp]
  have comp : (List.drop n) ∘ (iv ++ ·) = (id : Word → Word) := by
    funext c
    simp [Function.comp_def,←hi]
  rw [comp,PMF.map_id]

theorem ideal (p : NonceCipher.Params) (q : BlockCipher.Params) (F : PRF.Params) (E : Impl BlockCipher.sig)
    (hn : F.inLen=p.nonceLen) (ho : F.outLen=q.blockLen) (b : Bool) (A : Machine 1) :
    game p q E (PRF.idealFun F) b A = (uniformWord q.keyLen).bind (fun k =>
      A.runWith (handler (parse p b) (fun _ m => (CBC.encLaw q.blockLen (BlockCipher.enc q E k) m).map
        (List.drop q.blockLen))) (NonceCipher.paramsWord p) []) := by
  rcases F with ⟨fs,fk,fi,fo⟩
  change fi=p.nonceLen at hn
  change fo=q.blockLen at ho
  subst fi
  subst fo
  unfold game
  apply congrArg _
  funext k
  let ans := fun iv : BitString q.blockLen => fun m : Word =>
    CBC.chainW (BlockCipher.enc q E k) (PRF.funWord iv) (CBC.chunks q.blockLen (CTR.blocks q.blockLen m) m)
  let e := (BitString.equivFin p.nonceLen).symm.toEmbedding
  let D := fun _ : Fin (2^p.nonceLen) => uniformOfFintype (BitString q.blockLen)
  have fresh := FreshNonceHybrid.empty D (parse p b) ans (A.machine.runOracle A.time (NonceCipher.paramsWord p))
  have tab : (uniformOfFintype (PRF.Funs p.nonceLen q.blockLen)).map (fun f j => f (e j)) =
      uniformOfFintype (Fin (2^p.nonceLen) → BitString q.blockLen) := uniformOfFintype_pi_map_comp_embedding _
  simp only [D,pi_uniformOfFintype,←tab,PMF.bind_map,Function.comp_def] at fresh
  have hu : uniformWord q.blockLen = (uniformOfFintype (BitString q.blockLen)).map PRF.funWord := by rfl
  simp only [PRF.idealFun,PMF.bind_map,Function.comp_def,PRF.applyFun,nonce,PRF.wordFun_funWord,
    PMF.pure_bind,Machine.runWith,e,Equiv.coe_toEmbedding,ans,drop_iv,hu] at fresh ⊢
  exact fresh

end Foundations.MaskedNonceCBC
