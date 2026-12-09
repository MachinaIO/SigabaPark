import Definitions.Def_Foundations_BonehFranklinRealGuess
import Definitions.Def_Foundations_BonehBoyenSelectiveKDF
import Definitions.Def_Foundations_Cascade_PacketRoute
import Definitions.Def_Foundations_Impl_GenericThresholdDec_Wires
import Definitions.Def_Foundations_GQCost

/-! # Clocked IBE challenge encryption from an element-only ticket
One variable-length tape program calls the installed KDF and cipher,
decodes each primitive's native output, and writes the complete ciphertext.
A single header is framed for Boneh–Franklin. For selective Boneh–Boyen the
public KDF argument is already the two serialized group elements.
-/
namespace Foundations.BonehBoyen.ChallengeCipher
open SigabaNeo SigabaNeo.Tape.Prog Cslib
open ShamirRoot Cascade.PacketRoute Yao.PrepWriter
abbrev W := List Bool
def headerBytes (nested : Bool) (x : W) := if nested then x else encodeTuple [x]
def packet (nested : Bool) (x ct : W) := headerBytes nested x ++ encodeTuple [ct]
def publicWriter (n : ℕ) (nested : Bool) := if nested then field n 1 else framed (field n 1)
def pre (n : ℕ) (h : W) (nested : Bool) :=
  tuple [tuple [lit h,field n 1,field n 2], field n 3,publicWriter n nested]
def mid (n : ℕ) (h : W) := tuple [tuple [lit h,field n 1,field n 2],field n 3]
def post (n : ℕ) := cat (field n 2) (framed (field n 1))

noncomputable def decoder (M : Machine) : Stage :=
  ⟨GenericThresholdDec.Wires.decoded M,_,(Machine.cost_andThenLin_le_mul ..).trans
    (Nat.mul_le_mul_left _ (GenericThresholdDec.Wires.decode_cost M.time))⟩

def size (n : ℕ) (k c : W) (K E : Machine) := n+k.length+c.length+K.cost+E.cost+1
noncomputable def stage (n : ℕ) (k c : W) (K E : Machine) (nested : Bool) :=
  let L := 30*size n k c K E
  seq (route L [1,2,3] (pre L k nested)) (seq (first L (decoder K))
    (seq (route L [1,2,3] (mid L c)) (seq (first L (decoder E)) (route L [1,2] (post L)))))

theorem run (n : ℕ) (kp : KDF.Params) (cp : Cipher.Params) (I : Impl KDF.sig) (E : Impl Cipher.sig)
    (nested : Bool) (x y m : W) (hx : x.length≤n) (hy : y.length≤n) (hm : m.length≤n) :
    (stage n (KDF.paramsWord kp) (Cipher.paramsWord cp) (I.machine .eval) (E.machine .enc) nested).M.run
      (encodeTuple [x,y,m]) =
      (KDF.eval kp I x y).bind fun k => (Cipher.enc cp E k m).map (packet nested x) := by
  let kh := KDF.paramsWord kp
  let ch := Cipher.paramsWord cp
  let K := I.machine KDF.Alg.eval
  let M := E.machine Cipher.Alg.enc
  let L := 30*size n kh ch K M
  have wK := MLoop.time_le_cost K
  have wM := MLoop.time_le_cost M
  have capX : x.length≤L := by dsimp [L,size];omega
  have capY : y.length≤L := by dsimp [L,size];omega
  have capM : m.length≤L := by dsimp [L,size];omega
  have span : (headerBytes nested x).length≤2*n+1 := by cases nested <;> simp [headerBytes,encodeTuple_cons,encodeTuple_nil] <;> omega
  have pf : (route L [1,2,3] (pre L kh nested)).M.run (encodeTuple [x,y,m]) =
      PMF.pure (encodeTuple [encodeTuple [kh,x,y],m,headerBytes nested x]) := by
    rw [route_run _ _ _ _ (by unfold GlueP.Reserved;decide) (by decide) (by decide) rfl
      (by simp [GGM.length_encodeTuple',L,size,kh,ch,K,M] at * <;> omega)]
    cases nested <;> simp (config:={decide:=true}) [pre,publicWriter,headerBytes,value_tuple,lit,field,framed,slice,env,port,
      GlueP.ld,GlueP.updApp,Function.update_apply,List.take_of_length_le capX,List.take_of_length_le capY,
      List.take_of_length_le capM,encodeTuple_cons,encodeTuple_nil]
  have kLaw : (decoder K).M.run (encodeTuple [kh,x,y])=KDF.eval kp I x y := by
    rw [decoder,GenericThresholdDec.Wires.decoded_run,KDF.eval,out1,Impl.run,PMF.map_comp];rfl
  change (ShamirRoot.seq (route L [1,2,3] (pre L kh nested)) (ShamirRoot.seq (first L (decoder K)) (ShamirRoot.seq (route L [1,2,3] (mid L ch)) (ShamirRoot.seq (first L (decoder M)) (route L [1,2] (post L)))))).M.run _ = _
  rw [followed _ _ _ _ pf,ShamirRoot.seq,Machine.run_andThenLin,first_run _ _ _ [m,headerBytes nested x]
    (by simp [GGM.length_encodeTuple',L,size,kh,ch,K,M] at * <;> omega),kLaw,PMF.bind_map]
  apply RSATDF.MachAssembly.bind_congr_support
  intro k hk
  have hk' : k.length≤K.time := ElGamalR.length_eval_le kp I x y k hk
  have capK : k.length≤L := by dsimp [L,size];omega
  have capP : (headerBytes nested x).length≤L := by dsimp [L,size];omega
  have cf : (route L [1,2,3] (mid L ch)).M.run (encodeTuple [k,m,headerBytes nested x]) =
      PMF.pure (encodeTuple [encodeTuple [ch,k,m],headerBytes nested x]) := by
    rw [route_run _ _ _ _ (by unfold GlueP.Reserved;decide) (by decide) (by decide) rfl
      (by simp [GGM.length_encodeTuple',L,size,kh,ch,K,M] at * <;> omega)]
    simp (config:={decide:=true}) [mid,value_tuple,lit,field,slice,env,port,GlueP.ld,GlueP.updApp,Function.update_apply,
      List.take_of_length_le capK,List.take_of_length_le capM,List.take_of_length_le capP]
  have mLaw : (decoder M).M.run (encodeTuple [ch,k,m])=Cipher.enc cp E k m := by
    rw [decoder,GenericThresholdDec.Wires.decoded_run,Cipher.enc,out1,Impl.run,PMF.map_comp];rfl
  dsimp only [Function.comp_apply]
  rw [followed _ _ _ _ cf,ShamirRoot.seq,Machine.run_andThenLin,first_run _ _ _ [headerBytes nested x]
    (by simp [GGM.length_encodeTuple',L,size,kh,ch,K,M] at * <;> omega),mLaw,PMF.bind_map,PMF.map]
  apply RSATDF.MachAssembly.bind_congr_support
  intro ct hc
  have lc : ct.length≤M.time := ElGamalR.length_enc_le cp E k m ct hc
  have capC : ct.length≤L := by dsimp [L,size];omega
  rw [Function.comp_apply,route_run _ _ _ _ (by unfold GlueP.Reserved;decide) (by decide) (by decide) rfl
    (by simp [GGM.length_encodeTuple',L,size,kh,ch,K,M] at * <;> omega)]
  simp (config:={decide:=true}) [post,cat,framed,packet,encodeTuple_cons,encodeTuple_nil,field,slice,env,port,
    GlueP.ld,GlueP.updApp,Function.update_apply,List.take_of_length_le capC,List.take_of_length_le capP]

theorem bf (n : ℕ) (C : BonehFranklin.Components) (d : BonehFranklin.IndexedSimulator.Ticket)
    (m : W) (hx : d.header.length≤n) (hy : d.target.length≤n) (hm : m.length≤n) :
    (stage n (KDF.paramsWord C.kdfParams) (Cipher.paramsWord C.cipherParams) (C.kdf.machine .eval)
      (C.cipher.machine .enc) false).M.run (encodeTuple [d.header,d.target,m]) =
      BonehFranklin.IndexedSimulator.body d C m := by
  rw [run n _ _ _ _ false _ _ _ hx hy hm]
  unfold BonehFranklin.IndexedSimulator.body
  congr 1; funext k; congr 1; funext ct
  simp [BonehFranklin.IndexedSimulator.body,packet,headerBytes,encodeTuple_cons,encodeTuple_nil]

theorem bb (n : ℕ) (g : Group) (C : Selective.Components) (x y : Pairing.TwistPoint)
    (z : Pairing.Ext) (m : W) (hx : (encodeTuple [g.encTwist x,g.encTwist y]).length≤n)
    (hy : (g.encGT z).length≤n) (hm : m.length≤n) :
    (stage n (KDF.paramsWord C.kp) (Cipher.paramsWord C.cp) (C.kdf.machine .eval)
      (C.cipher.machine .enc) true).M.run (encodeTuple [encodeTuple [g.encTwist x,g.encTwist y],g.encGT z,m]) =
      (Selective.derive g C x y z).bind fun k => (Cipher.enc C.cp C.cipher k m).map
        fun ct => encodeTuple [g.encTwist x,g.encTwist y,ct] := by
  rw [run n _ _ _ _ true _ _ _ hx hy hm]
  unfold Selective.derive
  congr 1; funext k; congr 1; funext ct
  simp [Selective.derive,packet,headerBytes,encodeTuple_cons,encodeTuple_nil,List.append_assoc]

theorem uniform : ∃ K d : ℕ, ∀ (n : ℕ) (k c : W) (I E : Machine) (nested : Bool),
    (stage n k c I E nested).M.cost≤K*(size n k c I E+1)^d := by
  let T := ℕ × W × W × Machine × Machine × Bool
  let z := fun i : T => size i.1 i.2.1 i.2.2.1 i.2.2.2.1 i.2.2.2.2.1
  have s : MerkleBounds.Poly z z := MerkleBounds.linear (by intro i;omega)
  have kh : MerkleBounds.Poly z (fun i => i.2.1.length) := MerkleBounds.linear (by intro i;dsimp [z,size];omega)
  have ch : MerkleBounds.Poly z (fun i => i.2.2.1.length) := MerkleBounds.linear (by intro i;dsimp [z,size];omega)
  have Kc : MerkleBounds.Poly z (fun i => i.2.2.2.1.cost) := MerkleBounds.linear (by intro i;dsimp [z,size];omega)
  have Ec : MerkleBounds.Poly z (fun i => i.2.2.2.2.1.cost) := MerkleBounds.linear (by intro i;dsimp [z,size];omega)
  have Kt := Kc.of_le (fun i => MLoop.time_le_cost i.2.2.2.1)
  have Et := Ec.of_le (fun i => MLoop.time_le_cost i.2.2.2.2.1)
  have hl := (MerkleBounds.const 30).mul s
  have br : MerkleBounds.Poly z (fun i => (publicWriter (30*z i) i.2.2.2.2.2).bound) := by
    apply ((MerkleBounds.const 20).mul (hl.add (MerkleBounds.const 10))).of_le
    intro i;cases i.2.2.2.2.2 <;> simp [publicWriter,field,slice,framed] <;> omega
  have all : MerkleBounds.Poly z (fun i => (stage i.1 i.2.1 i.2.2.1 i.2.2.2.1 i.2.2.2.2.1 i.2.2.2.2.2).bound) := by
    simp only [stage,ShamirRoot.seq,first,route,pre,mid,post,tuple,cat,lit,framed,field,slice,decoder,Carry.onFirstFactor,
      List.length_cons,List.length_nil]
    with_reducible repeat' first | assumption | exact MerkleBounds.const _ | apply MerkleBounds.Poly.add |
      apply MerkleBounds.Poly.mul | apply MerkleBounds.Poly.pow
  obtain ⟨K,d,h⟩ := all
  exact ⟨K,d,fun n k c I E nested => (stage n k c I E nested).cost.trans (h (n,k,c,I,E,nested))⟩

end Foundations.BonehBoyen.ChallengeCipher
