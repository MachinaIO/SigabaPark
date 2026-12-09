import Definitions.Def_Foundations_RSAFDHIntervalPacket
import Definitions.Def_Foundations_RSAFDHIntervalMethods
import Definitions.Def_Foundations_FDHSingleQueryPin
/-! # Native RSA interval verification in the shared ROM
The deterministic verifier reads its public modulus at runtime. The field
length checks also reject malformed requests whose original packets exceed
the prefix saved across the single oracle query. -/
namespace Foundations.RSAFDHIntervalVerify
open SigabaNeo SigabaNeo.Lattices.Algo Cslib ROM IDHostCircuit RSAFDHIntervalPacket
def size (p : Signature.Params) (L w m : ℕ) : Size :=
  ⟨2*((Signature.paramsWord p).length+L+m+L)+4,L,w,m⟩
noncomputable def raw (a : Size) (e : ℕ) :=
  FDHVerificationCall.machine a.T a.w (post a e).M
noncomputable def machine (a : Size) (e : ℕ) := FDHSingleQueryPin.machine (raw a e)
def request (p : Signature.Params) (L n : ℕ) (m s : Word) :=
  encodeTuple [Signature.paramsWord p,toBits L n,m,s]
def answer (m L w n e : ℕ) (msg sg digest : Word) :=
  encodeTuple [[decide (msg.length=m ∧ sg.length=L ∧ w≤digest.length ∧ val sg<n ∧
    val sg^e%n=val (digest.take w)+1)]]
set_option maxHeartbeats 1200000 in
theorem verify {S : Type} (p : Signature.Params) (L w m n e : ℕ) (hw : n<2^L) (hb : 2^w<n)
    (msg sg : Word) (O : Fin 1 × Word → StateT S PMF Word) (s : S) :
    let a := size p L w m
    let x := request p L n msg sg
    (machine a e).runWith O x s=(O (0,nth 2 (x.take (a.T+1))) s).map
      (Prod.map (answer m L w n e msg sg) id) := by
  intro a x
  apply FDHSingleQueryPin.run
  intro r
  let v := x.take (a.T+1)
  let y := r.take w
  have hv : v.length≤a.T+1 := List.length_take_le .. 
  have hy : y.length≤w := List.length_take_le ..
  have len : x.length=2*((Signature.paramsWord p).length+L+msg.length+sg.length)+4 := by
    simp [x,request,GGM.length_encodeTuple'];omega
  have full (ok : v.length=a.T) : v=x := by
    have vl : v.length=min (a.T+1) x.length := List.length_take
    exact List.take_of_length_le (by omega)
  have fields : nth 1 x=toBits L n ∧ nth 2 x=msg ∧ nth 3 x=sg := by
    simp [x,request,nth_tuple,List.getD]
  have bound : (encodeTuple [y,v]).length≤cap a := by
    simp [cap,PRFMAC.length_two];change _≤2*(a.T+w+1);omega
  have key : valid a v y → nth 1 v=toBits L n := fun ok => (full ok.1) ▸ fields.1
  have cond : valid a v y ↔ msg.length=m ∧ sg.length=L ∧ w≤r.length := by
    constructor
    · intro h
      have hfull := full h.1
      obtain ⟨_,hm,_,hs,hy⟩ := h
      rw [hfull,fields.2.1] at hm
      rw [hfull,fields.2.2] at hs
      change (r.take w).length=w at hy
      rw [List.length_take] at hy
      exact ⟨hm,hs,by omega⟩
    · rintro ⟨hm,hs,hr⟩
      have hlen : x.length=a.T := by rw [len,hm,hs];rfl
      have ext : v=x := List.take_of_length_le (by omega)
      simp [valid,ext,hlen,fields,hm,hs,y,List.length_take,hr,a,size]
  have out : encodeTuple [[accept a e n v y]]=answer m L w n e msg sg r := by
    by_cases h : valid a v y
    · have eq := full h.1
      simp only [accept,answer]
      rw [show nth 3 v=sg by rw [eq,fields.2.2]]
      have ⟨hm,hs,hr⟩ := cond.mp h
      simp [h,hm,hs,hr,y]
    · simp only [accept,answer,h,false_and,decide_false]
      have hh := mt cond.mpr h
      have bad : ¬(msg.length=m ∧ sg.length=L ∧ w≤r.length ∧ val sg<n ∧ val sg^e%n=val (r.take w)+1) := fun v => hh ⟨v.1,v.2.1,v.2.2.1⟩
      simp [bad]
  change (FDHVerificationCall.machine a.T a.w (post a e).M).runWith _ x []=_
  rw [FDHVerificationCall.law]
  change (PMF.pure (r,[(0,nth 2 v)])).bind _=_
  rw [PMF.pure_bind]
  change ((post a e).M.run (encodeTuple [y,v])).map _=_
  rw [RSAFDHIntervalPacket.run a e n v y bound key hw hb,out,PMF.pure_map]
end Foundations.RSAFDHIntervalVerify

namespace Foundations.RSAFDHIntervalVerify
open SigabaNeo SigabaNeo.Lattices.Algo Cslib ROM IDHostCircuit RSAFDHIntervalPacket
open FDHGeneratedKeyGame FDHAdaptiveTableSplit FDHSignatureExperiment RSAFDHAdaptiveAddresses RSAFDHMachineGame
theorem eager {n : ℕ} [NeZero n] (p : Signature.Params) (h : ROM.Params) (L m e : ℕ)
    (room : m≤h.maxInput) (hw : n<2^L) (hb : 2^h.outLen<n)
    (i : ROMSignature.Implementation) (installed : i.machine Signature.Alg.verify=machine (size p L h.outLen m) e)
    (inside : (j : {j : Row (h:=h) // atWidth m j}) → Cell (h:=h))
    (outside : (j : {j : Row (h:=h) // ¬atWidth m j}) → Cell (h:=h)) (msg sg : Word) :
    let ys := fun j => inside (slice m room j)
    let test := fun j (v : ZMod n) => decide (v^e=((RSAFDHRangeROM.rank h.outLen hb).symm (BitString.equivFin h.outLen (ys j))).val)
    eval h (merge (atWidth m) inside outside) (first i Signature.Alg.verify p [toBits L n,msg,sg])=
      PMF.pure (encBit (FDHAdaptiveReplay.verify (RSAFDHMachineGame.read m) (residue L) test msg sg)) := by
  intro ys test
  let a := size p L h.outLen m
  let x := request p L n msg sg
  let q := nth 2 (x.take (a.T+1))
  let f := merge (atWidth m) inside outside
  let digest := FDHWholeOracle.read h f (false,q)
  have exec := verify p L h.outLen m n e hw hb msg sg (RSAFDHIntervalKeys.O h f) ()
  have call : RSAFDHIntervalKeys.O h f (0,q) ()=PMF.pure (digest,()) := rfl
  change (machine a e).runWith _ x ()=(RSAFDHIntervalKeys.O h f (0,q) ()).map _ at exec
  rw [call,PMF.pure_map] at exec
  rw [RSAFDHIntervalMethods.first _ _ _ _ _ _ rfl,installed]
  change ((machine a e).runWith (RSAFDHIntervalKeys.O h f) x ()).map _=_
  rw [exec,PMF.pure_map]
  have decoded (b : Bool) : StreamCipher.dec1 (encodeTuple [[b]])=[b] := by
    rw [StreamCipher.dec1,show decodeTuple 1 (encodeTuple [[b]])=[[b]] from decodeTuple_encodeTuple [[b]]];rfl
  change PMF.pure (StreamCipher.dec1 (answer m L h.outLen n e msg sg digest))=_
  rw [answer,decoded]
  by_cases hm : msg.length=m
  · by_cases hs : sg.length=L
    · have hlen : x.length=a.T := by simp [x,request,GGM.length_encodeTuple',a,size,hm,hs];omega
      have eq : q=msg := by dsimp only [q];rw [List.take_of_length_le (by omega : x.length≤a.T+1)];simp [x,request,nth_tuple,List.getD]
      let j := PRF.wordFun m msg
      have readMsg : RSAFDHMachineGame.read m msg=some j := by simp [RSAFDHMachineGame.read,hm,j]
      have oracle := publicRead (n:=n) m L room inside outside msg
      have dig : digest=List.ofFn (ys j) := by
        change FDHWholeOracle.read h f (true,q)=_
        rw [eq]
        simpa [plain,readMsg,ys,f] using oracle.symm
      rw [dig,List.take_of_length_le (by simp)]
      have y := (BitString.equivFin h.outLen (ys j)).isLt
      have z : (BitString.equivFin h.outLen (ys j)).val+1<n := by omega
      have arith : (val sg^e%n=(BitString.equivFin h.outLen (ys j)).val+1) ↔
          (val sg:ZMod n)^e=((RSAFDHRangeROM.rank h.outLen hb).symm (BitString.equivFin h.outLen (ys j))).val := by
        change _ ↔ _=(( (BitString.equivFin h.outLen (ys j)).val+1:ℕ):ZMod n)
        rw [←ZMod.val_injective n |>.eq_iff,←Nat.cast_pow,ZMod.val_natCast,ZMod.val_natCast,Nat.mod_eq_of_lt z]
      by_cases canonical : val sg<n <;>
        simp [hm,hs,canonical,FDHAdaptiveReplay.verify,readMsg,residue,encBit,RSAFDHRootMachine.number,test,arith]
    · simp [hm,hs,FDHAdaptiveReplay.verify,RSAFDHMachineGame.read,residue,encBit]
  · simp [hm,FDHAdaptiveReplay.verify,RSAFDHMachineGame.read,encBit]
end Foundations.RSAFDHIntervalVerify
