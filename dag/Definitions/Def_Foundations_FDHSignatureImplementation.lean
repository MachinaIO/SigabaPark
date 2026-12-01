import Definitions.Def_Foundations_FDHSingleQueryPin
import Definitions.Def_Foundations_FDHVerifyPost
import Definitions.Def_Foundations_FDHSignatureKeys
import Definitions.Def_Foundations_FDHNativeInversion

/-! # A generic native random-oracle full-domain signature implementation
Key generation invokes TDP key generation. The native signer hashes its
parsed message before inversion, and the deterministic verifier compares
the keyed forward output with the same digest, rejecting malformed widths. -/
namespace Foundations.FDHSignatureImplementation
open SigabaNeo Cslib ROM FDHReachableGame FDHNativeInversion IDHostCircuit
def cap (h : ROM.Params) (p : Signature.Params) (t : SigabaNeo.Impl TDF.sig) :=
  2*((Signature.paramsWord p).length+(t.machine TDF.Alg.keyGen).time+h.maxInput+h.outLen)+4
noncomputable def raw (h : ROM.Params) (p : Signature.Params) (tp : TDF.Params) (t : SigabaNeo.Impl TDF.sig) :=
  FDHVerificationCall.machine (cap h p t) h.outLen (FDHVerifyPost.machine tp (t.machine TDF.Alg.eval) h.outLen (cap h p t))
noncomputable def impl (h : ROM.Params) (p : Signature.Params) (tp : TDF.Params) (t : SigabaNeo.Impl TDF.sig) :
    ROMSignature.Implementation where
  machine a := if a=Signature.Alg.keyGen then FDHSignatureKeys.machine p tp t else if a=Signature.Alg.sign then
    FDHNativeSignature.signer tp t (cap h p t) h.outLen else FDHSingleQueryPin.machine (raw h p tp t)
  deterministic a hh := by
    split
    next yes => subst a;contradiction
    next no =>
      split
      next yes => subst a;contradiction
      next => exact FDHSingleQueryPin.det _

theorem generated (h : ROM.Params) (p : Signature.Params) (tp : TDF.Params) (t : SigabaNeo.Impl TDF.sig) :
    ROMSignature.keyGen h p (impl h p tp t) empty=(TDF.keyGen tp t).map (fun k => (k,empty)) :=
  FDHSignatureKeys.generated p tp t h _ rfl empty

private theorem skSize (tp : TDF.Params) (t : SigabaNeo.Impl TDF.sig) (k : Word × Word) (hk : k∈(TDF.keyGen tp t).support) :
    k.2.length≤(t.machine TDF.Alg.keyGen).time := by
  unfold TDF.keyGen out2 SigabaNeo.Impl.run at hk
  rw [PMF.map_comp,PMF.mem_support_map_iff] at hk
  obtain ⟨z,hz,rfl⟩ := hk
  exact (SchnorrID.length_getD_decodeTuple_le ..).trans (ElGamalM.length_le_time_of_mem _ _ _ hz)
private theorem output (h : ROM.Params) (p : Signature.Params) (i : ROMSignature.Implementation) (a : Signature.Alg)
    (args : List Word) (s : State) (arity : (Signature.sig a).outputs.length=1) :
    i.out1 h a (Signature.paramsWord p) args s =
    ((i.machine a).runWith (fun q => ROM.hash h false q.2) (encodeTuple (Signature.paramsWord p::args)) s).map
      (Prod.map StreamCipher.dec1 id) := by
  unfold ROM.Impl.out1 ROM.Impl.run
  change ((PMF.map _ _) : PMF (List Word × State)).bind _=_
  rw [PMF.bind_map,←PMF.bind_pure_comp,arity]
  rfl

theorem signing (h : ROM.Params) (p : Signature.Params) (tp : TDF.Params) (t : SigabaNeo.Impl TDF.sig) (k : Word × Word)
    (hk : k∈(TDF.keyGen tp t).support) (inv : Word → Word)
    (room : ∀ m,Signature.IsMsg p m → m.length≤h.maxInput)
    (inverse : ∀ y,y.length=h.outLen → TDF.invert tp t k.2 y=PMF.pure (inv y)) :
    Signs h p (impl h p tp t) k.2 inv := by
  intro m hm s hs
  have ad := room m hm
  have sk := skSize tp t k hk
  have fit : (encodeTuple [Signature.paramsWord p,k.2,m]).length≤cap h p t := by
    simp [cap,GGM.length_encodeTuple'];omega
  rw [ROMSignature.sign,output _ _ _ _ _ _ rfl]
  change ((FDHNativeSignature.signer tp t (cap h p t) h.outLen).runWith _ _ s).map _=_
  rw [FDHNativeSignature.signRun _ _ _ _ _ _ _ s ad hs fit,PMF.map_bind,←PMF.bind_pure_comp]
  apply Probability.PMF.bind_congr_on_support
  rintro ⟨y,u⟩ hy
  have len := (ROMHashImpl.reply_size h false m s ad hs _ hy).1
  have eq := inverse y len
  rw [TDF.invert,Glue.out1_eq_map _ _ (by decide)] at eq
  rw [PMF.map_comp]
  change ((t.machine TDF.Alg.invert).run _).map ((fun z => (z,u)) ∘ StreamCipher.dec1)=_
  rw [←PMF.map_comp,eq,PMF.pure_map];rfl

private theorem tag (h : ROM.Params) (p : Signature.Params) (tp : TDF.Params) (t : SigabaNeo.Impl TDF.sig)
    (x m sig pk : Word) (canon : x=encodeTuple [Signature.paramsWord p,pk,m,sig])
    (f : Word → Word) (eval : ∀ z,z.length=h.outLen → TDF.eval tp t pk z=PMF.pure (f z))
    (fits : sig.length=h.outLen → x.length≤cap h p t) (y : Word) :
    let T := cap h p t
    let v := x.take (T+1)
    let out := if sig.length=h.outLen then encBit (decide (f sig=y.take h.outLen)) else [false]
    (raw h p tp t).runWith (FDHSingleQueryPin.test y) x []=
      PMF.pure (encodeTuple [out],[(0,nth 2 v)]) := by
  intro T v out
  rw [raw,FDHVerificationCall.law]
  change (PMF.pure (y,[(0,nth 2 v)])).bind _=_
  rw [PMF.pure_bind,FDHVerifyPost.run _ _ _ _ v _ (List.length_take_le ..) (List.length_take_le ..),PMF.map_comp]
  by_cases fit : x.length≤T
  · have full : v=x := List.take_of_length_le (fit.trans (Nat.le_succ _))
    have pk' : nth 1 v=pk := by simp [full,canon,nth_tuple,List.getD]
    have sg : nth 3 v=sig := by simp [full,canon,nth_tuple,List.getD]
    rw [pk',sg]
    by_cases valid : sig.length=h.outLen
    · have ev := eval sig valid
      rw [TDF.eval,Glue.out1_eq_map _ _ (by decide)] at ev
      let answer := fun z => (FDHVerifyPost.answer T h.outLen v (y.take h.outLen) z,[((0 : Fin 1),nth 2 v)])
      change ((t.machine TDF.Alg.eval).run _).map (answer ∘ StreamCipher.dec1)=_
      rw [←PMF.map_comp,ev,PMF.pure_map]
      have lenV : v.length≤T := full ▸ fit
      simp [answer,FDHVerifyPost.answer,sg,lenV,valid,out,encBit]
    · simp only [Function.comp_apply]
      simp [FDHVerifyPost.answer,sg,valid,out,Function.comp_def,PMF.map_const] <;> exact PMF.map_const ..
  · have too : ¬v.length≤T := by simp [v,List.length_take];omega
    have invalid : ¬sig.length=h.outLen := fun valid => fit (fits valid)
    simp [FDHVerifyPost.answer,too,invalid,out,Function.comp_def,PMF.map_const] <;> exact PMF.map_const ..

theorem verifying (h : ROM.Params) (p : Signature.Params) (tp : TDF.Params) (t : SigabaNeo.Impl TDF.sig) (k : Word × Word)
    (hk : k∈(TDF.keyGen tp t).support) (f : Word → Word)
    (room : ∀ m,Signature.IsMsg p m → m.length≤h.maxInput)
    (eval : ∀ z,z.length=h.outLen → TDF.eval tp t k.1 z=PMF.pure (f z)) :
    Verifies h p (impl h p tp t) k.1 f := by
  intro m hm sg s hs
  let x := encodeTuple [Signature.paramsWord p,k.1,m,sg]
  let T := cap h p t
  let v := x.take (T+1)
  have ad := room m hm
  have pk := pkSize tp t k hk
  have fits (valid : sg.length=h.outLen) : x.length≤T := by
    simp [x,T,cap,GGM.length_encodeTuple'];omega
  let ans := fun y : Word => encodeTuple [if sg.length=h.outLen then encBit (decide (f sg=y.take h.outLen)) else [false]]
  have tests := tag h p tp t x m sg k.1 rfl f eval fits
  have rawLaw := FDHSingleQueryPin.run (raw h p tp t) x (0,nth 2 v) ans tests (fun q => ROM.hash h false q.2) s
  rw [ROMSignature.verify,output _ _ _ _ _ _ rfl,PMF.map_comp]
  change (((FDHSingleQueryPin.machine (raw h p tp t)).runWith _ x s).map _)=_
  rw [rawLaw,PMF.map_comp]
  have dec (word : Word) : StreamCipher.dec1 (encodeTuple [word])=word := by
    unfold StreamCipher.dec1
    rw [show decodeTuple 1 (encodeTuple [word])=[word] from decodeTuple_encodeTuple [word]]
    rfl
  by_cases valid : sg.length=h.outLen
  · have full : v=x := List.take_of_length_le ((fits valid).trans (Nat.le_succ _))
    have msg : nth 2 v=m := by simp [full,x,nth_tuple,List.getD]
    rw [if_pos valid,msg]
    have sameDigest : (ROM.hash h false m s).map Prod.fst=(ROM.hash h true m s).map Prod.fst := by
      cases look : s.table.lookup m with
      | none => rw [hash_fresh _ _ _ _ ad look,hash_fresh _ _ _ _ ad look,PMF.map_comp,PMF.map_comp];rfl
      | some z => rw [hash_hit _ _ _ _ _ ad look,hash_hit _ _ _ _ _ ad look,PMF.pure_map,PMF.pure_map]
    let test := fun y : Word => encBit (decide (f sg=y))
    change _=((ROM.hash h true m s).map (test ∘ Prod.fst))
    conv_rhs => rw [←PMF.map_comp,←sameDigest,PMF.map_comp]
    apply Probability.PMF.map_congr_on_support
    rintro ⟨y,u⟩ hy
    have size := (ROMHashImpl.reply_size h false m s ad hs _ hy).1
    simp [ans,valid,Function.comp_def,test,List.take_of_length_le size.le,dec]
  · simp [ans,valid,Function.comp_def,dec] <;> exact PMF.map_const ..
end Foundations.FDHSignatureImplementation
