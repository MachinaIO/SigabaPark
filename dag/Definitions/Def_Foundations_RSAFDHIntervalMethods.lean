import Definitions.Def_Foundations_RSAFDHIntervalSign
/-! # Generated RSA-FDH signing in the eager interval ROM
For each supported generated prime pair, the native signer's word is the
coordinate of the inverse restricted RSA image table used by adaptive replay. -/
namespace Foundations.RSAFDHIntervalMethods
open SigabaNeo SigabaNeo.Tape.Prog SigabaNeo.Lattices.Algo Cslib ROM RSATDF RSATDF.MachCommon
open FDHGeneratedKeyGame FDHSignatureExperiment FDHAdaptiveTableSplit RSAFDHAdaptiveAddresses
open RSAFDHMachineGame
theorem first (h : ROM.Params) (f : Values h) (i : ROMSignature.Implementation) (p : Signature.Params)
    (a : Signature.Alg) (args : List Word) (one : (Signature.sig a).outputs.length=1) :
    eval h f (FDHSignatureExperiment.first i a p args)=
      ((i.machine a).runWith (RSAFDHIntervalKeys.O h f) (encodeTuple (Signature.paramsWord p::args)) ()).map
        (fun r => StreamCipher.dec1 r.1) := by
  unfold FDHSignatureExperiment.first eval
  rw [OracleComp.interpret_bind]
  change (eval h f (FDHSignatureExperiment.primitive i a p args)).bind _=_
  rw [RSAFDHIntervalKeys.primitive,PMF.bind_map,←PMF.bind_pure_comp]
  apply congrArg (PMF.bind _)
  funext r
  simp only [Function.comp_apply,OracleComp.interpret_pure,one];rfl
theorem power {I : Type} [Fintype I] [DecidableEq I] {n : ℕ} [NeZero n] (w e : ℕ) (hb : 2^w<n)
    (perm : Function.Bijective (fun x : ZMod n => x^e)) (ys : I → BitString w) (j : I) :
    let xs := (RSAFDHRangeROM.table w e hb perm).symm ys
    (xs.val j)^e=((RSAFDHRangeROM.rank w hb).symm (BitString.equivFin w (ys j))).val := by
  intro xs
  have id := congrFun ((RSAFDHRangeROM.table w e hb perm).apply_symm_apply ys) j
  rw [←id,←RSAFDHWordDriver.word_law,RSAFDHWordDriver.word,dif_pos (xs.2 j),Equiv.apply_symm_apply,Equiv.symm_apply_apply]
theorem signing (c : Gen.Cfg) (rp : RSA.Params) (ha : RSA.Admissible rp) (spec : c.Spec rp.primeBits (dWidth rp))
    (P Q : ℕ) [NeZero (P*Q)] (pq : (P,Q)∈RSA.primePairs rp.primeBits rp.e)
    (tp : TDF.Params) (h : ROM.Params) (p : Signature.Params) (m : ℕ) (room : m≤h.maxInput)
    (hb : 2^h.outLen<P*Q) (perm : Function.Bijective (fun z : ZMod (P*Q) => z^rp.e))
    (i : ROMSignature.Implementation) (ins : i.machine Signature.Alg.sign=RSAFDHIntervalSign.machine tp rp p m h.outLen)
    (inside : (a : {a : Row (h:=h) // atWidth m a}) → Cell (h:=h))
    (outside : (a : {a : Row (h:=h) // ¬atWidth m a}) → Cell (h:=h)) (x : Word) (j : Msg m)
    (msg : RSAFDHMachineGame.read m x=some j) :
    let k := RSAFDHIntervalKeys.keyPair c rp (P,Q)
    let ys := fun u => inside (slice m room u)
    let roots := (RSAFDHRangeROM.table h.outLen rp.e hb perm).symm ys
    eval h (merge (atWidth m) inside outside) (FDHSignatureExperiment.first i Signature.Alg.sign p [k.2,x])=
      PMF.pure (toBits (2*rp.primeBits) (roots.val j).val) := by
  intro k ys xs
  let f := merge (atWidth m) inside outside
  let d := c.dOf (dWidth rp) rp.e (P,Q)
  have valid : x.length=m := by by_contra! hh;simp [RSAFDHMachineGame.read,hh] at msg
  have pub := publicRead (n:=P*Q) m (2*rp.primeBits) room inside outside x
  have word : FDHWholeOracle.read h f (false,x)=List.ofFn (ys j) := by
    change FDHWholeOracle.read h f (true,x)=_
    simpa [RSAFDHMachineGame.plain,msg,f,ys] using pub.symm
  have oracle : RSAFDHIntervalKeys.O h f (0,x) ()=PMF.pure (List.ofFn (ys j),()) := by
    simp [RSAFDHIntervalKeys.O,word]
  have ⟨hd,ed⟩ := c.dOf_spec rp ha spec (P,Q) pq
  have facts := MachAssembly.primePairs_facts pq
  have runtime := RSAFDHIntervalSign.signed tp rp p m h.outLen (P*Q) d ha.1 facts.2.2.2.2 hb hd x valid
    (RSAFDHIntervalKeys.O h f) () (by intro r hr;rw [oracle,PMF.mem_support_pure_iff] at hr;simp [hr])
  rw [oracle,PMF.pure_map] at runtime
  rw [first h f i p _ _ rfl,ins]
  change ((RSAFDHIntervalSign.machine tp rp p m h.outLen).runWith (RSAFDHIntervalKeys.O h f) (encodeTuple [Signature.paramsWord p,skWord rp (P*Q) d,x]) ()).map _ = _
  rw [runtime,PMF.pure_map]
  let a := (BitString.equivFin h.outLen (ys j)).val+1
  have z := power h.outLen rp.e hb perm ys j
  change (xs.val j)^rp.e=(a:ZMod (P*Q)) at z
  have inv := MachineLemmas.rsa_inv facts.1 facts.2.1 facts.2.2.1 ed (ZMod.val_lt (xs.val j))
  have aval : ((xs.val j).val^rp.e)%(P*Q)=a := by
    have hh := congrArg ZMod.val z
    have sm := (BitString.equivFin h.outLen (ys j)).isLt
    conv at hh => lhs; rw [←ZMod.natCast_zmod_val (xs.val j),←Nat.cast_pow,ZMod.val_natCast]
    simpa only [ZMod.val_natCast,Nat.mod_eq_of_lt (show a<P*Q by dsimp [a];omega)] using hh
  have root : a^d%(P*Q)=(xs.val j).val := by
    dsimp only [Prod.fst,Prod.snd] at inv
    rw [←aval]
    exact inv
  change PMF.pure (StreamCipher.dec1 (encodeTuple [RSAFDHSigningCall.root (2*rp.primeBits) (P*Q) d (List.ofFn (ys j))]))=_
  rw [StreamCipher.dec1,show decodeTuple 1 (encodeTuple [RSAFDHSigningCall.root (2*rp.primeBits) (P*Q) d (List.ofFn (ys j))])=_ from decodeTuple_encodeTuple [_]]
  simp [RSAFDHSigningCall.root,RSAFDHRootMachine.number,←root,a,List.getD]
end Foundations.RSAFDHIntervalMethods
