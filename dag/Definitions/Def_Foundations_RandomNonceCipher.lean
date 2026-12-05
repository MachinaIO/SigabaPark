import Definitions.Def_Foundations_RandomNonceWire

namespace Foundations.RandomNonceCipher
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib Turing RevocationTree
open NonceDerivedCipher (key key_len)
open RandomNonceWire (packet)

def params (s : ℕ) (F : PRF.Params) (E : Cipher.Params) : Cipher.Params := ⟨s,F.keyLen,E.msgLens⟩

def limit (s : ℕ) (F : PRF.Params) (E : Cipher.Params) (J : Impl Cipher.sig) :=
  64*((Cipher.paramsWord (params s F E)).length+(PRF.paramsWord F).length+
    (Cipher.paramsWord E).length+F.keyLen+F.inLen+F.outLen+E.msgLens.sup id+(J.machine Cipher.Alg.enc).time+10)

noncomputable def raw (s : ℕ) (F : PRF.Params) (E : Cipher.Params) (I : Impl PRF.sig) (J : Impl Cipher.sig)
    (a : Cipher.Alg) := NonceDerivedTape.machine (PRF.paramsWord F) (Cipher.paramsWord E) (limit s F E J)
      (I.machine PRF.Alg.eval) (J.machine a)

noncomputable def encM (s : ℕ) (F : PRF.Params) (E : Cipher.Params) (I : Impl PRF.sig) (J : Impl Cipher.sig) :=
  let N := limit s F E J
  Carry.carry (RandomNonceWire.draw N F.inLen) (Call.single (raw s F E I J Cipher.Alg.enc)) (RandomNonceWire.sealM N) N

noncomputable def decM (s : ℕ) (F : PRF.Params) (E : Cipher.Params) (I : Impl PRF.sig) (J : Impl Cipher.sig) :=
  (RandomNonceWire.openM (limit s F E J)).andThenLin (raw s F E I J Cipher.Alg.dec)

noncomputable def impl (s : ℕ) (F : PRF.Params) (E : Cipher.Params) (I : Impl PRF.sig) (J : Impl Cipher.sig) : Impl Cipher.sig where
  machine a := if a=Cipher.Alg.enc then encM s F E I J else decM s F E I J
  deterministic := by
    intro a h
    by_cases he : a=Cipher.Alg.enc
    · simp [Cipher.sig,he] at h
    · simp only [if_neg he]
      exact Carry.deterministic_andThenLin _ _ (RandomNonceWire.det_open _) (NonceDerivedTape.deterministic _ _ _ _ _
        (I.deterministic _ rfl) (J.deterministic Cipher.Alg.dec rfl))

theorem raw_run (s : ℕ) (F : PRF.Params) (E : Cipher.Params) (I : Impl PRF.sig) (J : Impl Cipher.sig)
    (a : Cipher.Alg) (hf : PRF.WellFormed F I) (k m z : List Bool) (hk : k.length=F.keyLen)
    (hm : m.length≤E.msgLens.sup id+(J.machine Cipher.Alg.enc).time) (hz : z.length=F.inLen) :
    (raw s F E I J a).run (encodeTuple [Cipher.paramsWord (params s F E),k,m,z]) =
    (J.machine a).run (encodeTuple [Cipher.paramsWord E,key F I k z,m]) := by
  have hy := key_len F I hf k z hk hz
  apply NonceDerivedTape.run
  all_goals first
    | exact (PRFOutputBlocks.Generator.evaluator_run F I k z).trans (CTRI.eval_eq_outF ..)
    | simp only [limit,encodeTuple_cons,encodeTuple_nil,List.length_append,length_frame,List.length_nil,hk,hz,hy];omega

theorem enc (s : ℕ) (F : PRF.Params) (E : Cipher.Params) (I : Impl PRF.sig) (J : Impl Cipher.sig)
    (hf : PRF.WellFormed F I) (k m : List Bool) (hk : k.length=F.keyLen) (hm : Cipher.IsMsg E m) :
    Cipher.enc (params s F E) (impl s F E I J) k m = (uniformWord F.inLen).bind fun z =>
      (Cipher.enc E J (key F I k z) m).map fun c => encodeTuple [z,c] := by
  have ml : m.length ≤ E.msgLens.sup id := Finset.le_sup (f := id) hm
  let pp := Cipher.paramsWord (params s F E)
  let N := limit s F E J
  rw [Cipher.enc,Glue.out1_eq_map _ _ rfl]
  change ((encM s F E I J).run (encodeTuple [pp,k,m])).map StreamCipher.dec1 = _
  rw [encM,Carry.run_carry,RandomNonceWire.draw_law _ _ _ _ _ (by unfold pp limit;omega),PMF.bind_map,PMF.map_bind]
  apply Probability.PMF.bind_congr_on_support
  intro z hz
  have zh : z.length=F.inLen := BitString.length_of_mem_support_uniformList hz
  have cap : (packet pp k m z).length ≤ N := by simp [packet,N,pp,limit,GGM.length_encodeTuple'];omega
  let inner := Call.single (raw s F E I J Cipher.Alg.enc)
  dsimp only [Function.comp_apply]
  rw [Carry.run_onFirst_of (x := packet pp k m z) inner N (encodeTuple [pp,k,m,z]) (encodeTuple [z]) rfl cap,PMF.bind_map,PMF.map_bind]
  have ie : inner.run (encodeTuple [pp,k,m,z]) = Cipher.enc E J (key F I k z) m := by
    dsimp only [inner,pp]
    rw [Call.single_run,raw_run _ _ _ _ _ _ hf _ _ _ hk (by omega) zh,Cipher.enc,Glue.out1_eq_map _ _ rfl]
  rw [ie,←PMF.bind_pure_comp]
  apply Probability.PMF.bind_congr_on_support
  intro c hc
  have ch := ElGamalR.length_out1_le J _ _ _ c hc
  dsimp only [Function.comp_apply]
  have join : Turing.MultiTapeTM.frame c ++ encodeTuple [z] = encodeTuple [c,z] := rfl
  rw [join]
  rw [RandomNonceWire.seal_law _ _ _ (by unfold limit;omega),PMF.pure_map,PRFMAC.dec1_encodeTuple_single]

theorem dec (s : ℕ) (F : PRF.Params) (E : Cipher.Params) (I : Impl PRF.sig) (J : Impl Cipher.sig)
    (hf : PRF.WellFormed F I) (k c z : List Bool) (hk : k.length=F.keyLen) (hc : c.length≤(J.machine Cipher.Alg.enc).time)
    (hz : z.length=F.inLen) :
    Cipher.dec (params s F E) (impl s F E I J) k (encodeTuple [z,c]) = Cipher.dec E J (key F I k z) c := by
  rw [Cipher.dec,Cipher.dec,Glue.out1_eq_map _ _ rfl,Glue.out1_eq_map _ _ rfl]
  change PMF.map _ ((decM s F E I J).run _) = _
  rw [decM,Machine.run_andThenLin,RandomNonceWire.open_law _ _ _ _ _ (by unfold limit;omega),PMF.pure_bind,
    raw_run _ _ _ _ _ _ hf _ _ _ hk (by omega) hz]

theorem correct (s : ℕ) (F : PRF.Params) (E : Cipher.Params) (I : Impl PRF.sig) (J : Impl Cipher.sig)
    (hf : PRF.WellFormed F I) (hlen : F.outLen=E.keyLen) (hc : Cipher.Correct E J) :
    Cipher.Correct (params s F E) (impl s F E I J) := by
  intro k m hk hm
  change k.length=F.keyLen at hk
  change Cipher.IsMsg E m at hm
  rw [Cipher.decryptLaw,enc _ _ _ _ _ hf _ _ hk hm,PMF.bind_bind]
  have good (z) (hz : z ∈ (uniformWord F.inLen).support) :
      ((Cipher.enc E J (key F I k z) m).map fun c => encodeTuple [z,c]).bind
        (Cipher.dec (params s F E) (impl s F E I J) k) = PMF.pure m := by
    have zh := BitString.length_of_mem_support_uniformList hz
    rw [PMF.bind_map]
    have h : Cipher.decryptLaw E J (key F I k z) m m = 1 :=
      hc _ _ ((key_len F I hf _ _ hk zh).trans hlen) hm
    apply Eq.trans (b := Cipher.decryptLaw E J (key F I k z) m) _ (ElGamal.eq_pure_of_apply_eq_one h)
    apply Probability.PMF.bind_congr_on_support
    intro c hh
    exact dec _ _ _ _ _ hf _ _ _ hk (ElGamalR.length_out1_le J _ _ _ c hh) zh
  rw [show ((uniformWord F.inLen).bind _) = PMF.pure m from
    (Probability.PMF.bind_congr_on_support _ _ (fun _ => PMF.pure m) good).trans (PMF.bind_const ..),PMF.pure_apply_self]

def rawBudget (s : ℕ) (F : PRF.Params) (E : Cipher.Params) (I : Impl PRF.sig) (J : Impl Cipher.sig) (a : Cipher.Alg) :=
  NonceDerivedTape.budget (PRF.paramsWord F) (Cipher.paramsWord E) (limit s F E J)
    (I.machine PRF.Alg.eval).cost (J.machine a).cost

def budget (s : ℕ) (F : PRF.Params) (E : Cipher.Params) (I : Impl PRF.sig) (J : Impl Cipher.sig) :=
  let N := limit s F E J
  let w := RandomNonceWire.budget N F.inLen
  250000000000*w*w*Carry.onFirstFactor N*Call.singleCost (rawBudget s F E I J Cipher.Alg.enc) +
    500000*w*rawBudget s F E I J Cipher.Alg.dec

theorem cost (s : ℕ) (F : PRF.Params) (E : Cipher.Params) (I : Impl PRF.sig) (J : Impl Cipher.sig) :
    Cipher.cost (impl s F E I J) ≤ budget s F E I J := by
  let N := limit s F E J
  let w := RandomNonceWire.budget N F.inLen
  obtain ⟨hd,hs,ho⟩ := RandomNonceWire.costs N F.inLen
  have hr (a : Cipher.Alg) : (raw s F E I J a).cost ≤ rawBudget s F E I J a := NonceDerivedTape.cost ..
  have hr' := hr Cipher.Alg.enc
  have he : (encM s F E I J).cost ≤ 250000000000*w*w*Carry.onFirstFactor N*Call.singleCost (rawBudget s F E I J Cipher.Alg.enc) := by
    apply (Carry.cost_carry_le ..).trans
    unfold Carry.carryFactor
    apply Nat.mul_le_mul (Nat.mul_le_mul_right _ (Nat.mul_le_mul (Nat.mul_le_mul_left _ hd) hs))
    apply (Call.single_cost ..).trans
    unfold Call.singleCost
    gcongr
  have hdec := (Machine.cost_andThenLin_le_mul (RandomNonceWire.openM N) (raw s F E I J Cipher.Alg.dec)).trans
    (Nat.mul_le_mul (Nat.mul_le_mul_left _ ho) (hr Cipher.Alg.dec))
  change (encM s F E I J).time+(decM s F E I J).time+
    ((encM s F E I J).descLen+(decM s F E I J).descLen) ≤ _
  calc
    _ = (encM s F E I J).cost+(decM s F E I J).cost := by unfold Machine.cost;omega
    _ ≤ _ := Nat.add_le_add he hdec

end Foundations.RandomNonceCipher
