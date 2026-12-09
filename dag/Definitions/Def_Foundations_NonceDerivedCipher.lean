import Definitions.Def_Foundations_NonceDerivedTape
import Definitions.Def_Foundations_NonceCounterGame

namespace Foundations.NonceDerivedCipher
open Cslib SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog RevocationTree Turing GlueP GGMHM

def params (s : ℕ) (F : PRF.Params) (E : Cipher.Params) : NonceCipher.Params :=
  ⟨s,F.keyLen,E.msgLens,F.inLen⟩

def width (E : Cipher.Params) (J : Impl Cipher.sig) := E.msgLens.sup id + (J.machine Cipher.Alg.enc).time

def N (s : ℕ) (F : PRF.Params) (E : Cipher.Params) (J : Impl Cipher.sig) :=
  16*((NonceCipher.paramsWord (params s F E)).length+(PRF.paramsWord F).length+F.keyLen+
    F.inLen+F.outLen+width E J+1)

noncomputable def key (F : PRF.Params) (I : Impl PRF.sig) (k v : List Bool) :=
  CTRI.outF (I.machine PRF.Alg.eval) (encodeTuple [PRF.paramsWord F,k,v])

noncomputable def impl (s : ℕ) (F : PRF.Params) (E : Cipher.Params) (I : Impl PRF.sig)
    (J : Impl Cipher.sig) (det : (J.machine Cipher.Alg.enc).Deterministic) : Impl NonceCipher.sig where
  machine a := NonceDerivedTape.machine (PRF.paramsWord F) (Cipher.paramsWord E) (N s F E J) (I.machine PRF.Alg.eval) (J.machine a)
  deterministic := by
    intro a _
    apply NonceDerivedTape.deterministic _ _ _ _ _ (I.deterministic PRF.Alg.eval rfl)
    by_cases h : a = Cipher.Alg.enc
    · subst a;exact det
    · exact J.deterministic a (by simp [Cipher.sig,h])

theorem key_len (F : PRF.Params) (I : Impl PRF.sig) (hf : PRF.WellFormed F I)
    (k v : List Bool) (hk : k.length = F.keyLen) (hv : v.length = F.inLen) :
    (key F I k v).length = F.outLen :=
  hf k v hk hv _ (by rw [CTRI.eval_eq_outF];simp [key])

theorem machine_run (s : ℕ) (F : PRF.Params) (E : Cipher.Params) (I : Impl PRF.sig)
    (J : Impl Cipher.sig) (det : (J.machine Cipher.Alg.enc).Deterministic) (hf : PRF.WellFormed F I)
    (a : NonceCipher.Alg) (k x v : List Bool) (hk : k.length = F.keyLen)
    (hx : x.length ≤ width E J) (hv : v.length = F.inLen) :
    ((impl s F E I J det).machine a).run (encodeTuple [NonceCipher.paramsWord (params s F E),k,x,v]) =
      (J.machine a).run (encodeTuple [Cipher.paramsWord E,key F I k v,x]) := by
  have hy := key_len F I hf k v hk hv
  apply NonceDerivedTape.run
  all_goals first
    | exact (PRFOutputBlocks.Generator.evaluator_run F I k v).trans (CTRI.eval_eq_outF ..)
    | simp only [N,encodeTuple_cons,encodeTuple_nil,List.length_append,length_frame,List.length_nil,hk,hv,hy]; omega

theorem enc (s : ℕ) (F : PRF.Params) (E : Cipher.Params) (I : Impl PRF.sig)
    (J : Impl Cipher.sig) (det : (J.machine Cipher.Alg.enc).Deterministic) (hf : PRF.WellFormed F I)
    (k x v : List Bool) (hk : k.length = F.keyLen) (hx : Cipher.IsMsg E x) (hv : v.length = F.inLen) :
    NonceCipher.enc (params s F E) (impl s F E I J det) k x v = Cipher.enc E J (key F I k v) x := by
  have hl : x.length ≤ E.msgLens.sup id := Finset.le_sup (f := id) hx
  rw [NonceCipher.enc,Cipher.enc,Glue.out1_eq_map _ _ rfl,Glue.out1_eq_map _ _ rfl,
    machine_run _ _ _ _ _ _ hf _ _ _ _ hk (hl.trans (Nat.le_add_right ..)) hv]
  rfl

theorem dec (s : ℕ) (F : PRF.Params) (E : Cipher.Params) (I : Impl PRF.sig)
    (J : Impl Cipher.sig) (det : (J.machine Cipher.Alg.enc).Deterministic) (hf : PRF.WellFormed F I)
    (k c v : List Bool) (hk : k.length = F.keyLen) (hc : c.length ≤ width E J) (hv : v.length = F.inLen) :
    NonceCipher.dec (params s F E) (impl s F E I J det) k c v = Cipher.dec E J (key F I k v) c := by
  rw [NonceCipher.dec,Cipher.dec,Glue.out1_eq_map _ _ rfl,Glue.out1_eq_map _ _ rfl,
    machine_run _ _ _ _ _ _ hf _ _ _ _ hk hc hv]
  rfl

theorem correct (s : ℕ) (F : PRF.Params) (E : Cipher.Params) (I : Impl PRF.sig)
    (J : Impl Cipher.sig) (det : (J.machine Cipher.Alg.enc).Deterministic) (hf : PRF.WellFormed F I)
    (hlen : F.outLen = E.keyLen) (hc : Cipher.Correct E J) :
    NonceCipher.Correct (params s F E) (impl s F E I J det) := by
  intro k x v hk hx hv
  rw [NonceCipher.decryptLaw,enc _ _ _ _ _ _ hf _ _ _ hk hx hv]
  have hh := hc _ x ((key_len F I hf k v hk hv).trans hlen) hx
  convert hh using 1
  unfold Cipher.decryptLaw
  congr 1
  apply Probability.PMF.bind_congr_on_support
  intro c h
  exact dec _ _ _ _ _ _ hf _ _ _ hk ((ElGamalR.length_out1_le J _ _ _ c h).trans (Nat.le_add_left ..)) hv

def unitCost (s : ℕ) (F : PRF.Params) (E : Cipher.Params) (I : Impl PRF.sig) (J : Impl Cipher.sig)
    (a : Cipher.Alg) := NonceDerivedTape.budget (PRF.paramsWord F) (Cipher.paramsWord E) (N s F E J)
      (I.machine PRF.Alg.eval).cost (J.machine a).cost

theorem cost (s : ℕ) (F : PRF.Params) (E : Cipher.Params) (I : Impl PRF.sig)
    (J : Impl Cipher.sig) (det : (J.machine Cipher.Alg.enc).Deterministic) :
    NonceCipher.cost (impl s F E I J det) ≤ unitCost s F E I J Cipher.Alg.enc + unitCost s F E I J Cipher.Alg.dec := by
  have h (a : Cipher.Alg) : ((impl s F E I J det).machine a).cost ≤ unitCost s F E I J a := NonceDerivedTape.cost ..
  have he := h 0
  have hd := h 1
  simp only [NonceCipher.cost,NonceCipher.Alg.enc,NonceCipher.Alg.dec,Cipher.Alg.enc,Cipher.Alg.dec,Machine.cost] at *
  omega

end Foundations.NonceDerivedCipher
