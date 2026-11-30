import Definitions.Def_Foundations_NonceTagJobs

/-! # Deterministic nonce-based Carter–Wegman signing and verification
The first stage routes the caller-supplied nonce to the PRF. The existing
arithmetic tail adds the hash and PRF outputs modulo two to the tag width. -/
namespace Foundations.NonceTagMachine
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib Turing
open GlueP ElGamalM GGMHM CWM
open ElGamalM.ElG SchnorrM SchnorrM.SchnorrImpl
open HashAuthTape (Word)
open NonceTagJobs (prepare)

def params (p : MAC.Params) (f : PRF.Params) : NonceMAC.Params :=
  ⟨p.secBits,p.keyLen,p.msgLens,f.inLen⟩

variable (p : MAC.Params) (f : PRF.Params) (h : ℕ) (eps : ℚ) (H : Impl UHF.sig) (F : Impl PRF.sig)

def cap := 8*((NonceMAC.paramsWord (params p f)).length+(pwH p f h eps).length+(pwF f).length+
    p.keyLen+(encFinset p.msgLens).length+f.inLen+h+1)

noncomputable def signer : Machine :=
  (boundedM (prepare (pwH p f h eps) (pwF f) h (cap p f h eps)) (cap p f h eps)).andThenLin
    (tailM p f h eps H F false)

theorem det : (signer p f h eps H F).Deterministic := by
  apply Carry.deterministic_andThenLin
  · exact deterministic_boundedM _ (NonceTagJobs.flags ..).2 _
  · exact Carry.deterministic_andThenLin _ _ (Carry.deterministic_onFirst _ (H.deterministic _ rfl) _)
      (Carry.deterministic_andThenLin _ _ (deterministic_machB (shapeKC ..) _)
        (Carry.deterministic_andThenLin _ _ (Carry.deterministic_onFirst _ (F.deterministic _ rfl) _)
          (deterministic_machB (shapeZ ..) _)))

noncomputable def system := NonceTagVerifier.impl (params p f) (signer p f h eps H F) (det p f h eps H F)

theorem sign_law (k m v : Word) (hk : k.length=p.keyLen) (hm : MAC.IsMsg p m) (hv : v.length=f.inLen) :
    NonceMAC.sign (params p f) (system p f h eps H F) k m v =
      (UHF.hash H (pwH p f h eps) (k.take h) m).bind fun z =>
        (PRF.eval f F (k.drop h) v).map fun y => CarterWegman.addTag f.outLen z y := by
  let a := NonceMAC.paramsWord (params p f)
  let N := cap p f h eps
  have ml : m.length ≤ (encFinset p.msgLens).length := le_length_encFinset hm
  have hn : N = 8*(a.length+(pwH p f h eps).length+(pwF f).length+p.keyLen+(encFinset p.msgLens).length+f.inLen+h+1) := rfl
  have hz : (encodeTuple [a,k,m,v]).length ≤ N := by rw [len_tuple4];omega
  have za : (encodeTuple [pwH p f h eps,k.take h,m]).length ≤ Nb p f h eps H F := by
    rw [len_tuple3,CWM.Nb,List.length_take];omega
  have zb : (encodeTuple [pwF f,k.drop h,v]).length ≤ Nb p f h eps H F := by
    rw [len_tuple3,CWM.Nb,List.length_drop];omega
  unfold NonceMAC.sign
  rw [Glue.out1_eq_map _ _ rfl]
  change ((signer p f h eps H F).run (encodeTuple [a,k,m,v])).map _ = _
  rw [signer,Machine.run_andThenLin,run_boundedM _ (NonceTagJobs.flags ..).1 (NonceTagJobs.flags ..).2,
    List.take_of_length_le (by omega : (encodeTuple [a,k,m,v]).length ≤ N+1),
    NonceTagJobs.output _ _ _ _ _ _ _ _ (by omega) (by omega) hz,PMF.pure_bind,
    run_tail p f h eps H F false _ _ [] za zb (by simp)]
  unfold UHF.hash PRF.eval PRF.evalWith
  rw [Glue.out1_eq_map _ _ rfl,Glue.out1_eq_map _ _ rfl,PMF.map_bind,PMF.bind_map]
  refine congrArg _ (funext fun wh => ?_)
  simp only [Function.comp_apply,PMF.map_comp]
  congr 1
  funext wf
  simp [zOut,PRFMAC.dec1_encodeTuple_single,pwH,pwF]

theorem verify_law (k m t v : Word) (hk : k.length=p.keyLen) (hm : MAC.IsMsg p m) (hv : v.length=f.inLen) :
    NonceMAC.accepts (params p f) (system p f h eps H F) k m t v =
      (NonceMAC.sign (params p f) (system p f h eps H F) k m v).map (fun z => decide (z=t)) :=
  NonceTagVerifier.comparison _ _ _ k m t v hk hm hv

end Foundations.NonceTagMachine
