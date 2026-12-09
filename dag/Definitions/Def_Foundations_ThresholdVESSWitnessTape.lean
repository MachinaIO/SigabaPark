import Definitions.Def_Foundations_ThresholdVESSAdvanceTape
import Definitions.Def_Foundations_Cascade_PacketRoute

/-! Secret slope construction from the packed Shamir polynomial and encryption
coins. The dealer computes the shares, folds the Chaum–Pedersen witnesses,
and selects each OR response slope by its encrypted share bit. -/
namespace Foundations.ThresholdVESSWitnessTape
open SigabaNeo SigabaNeo.Lattices.Algo Cslib ThresholdVESSSimSchedule ThresholdVESSBitPlan
open ShamirRoot
open PrimeShamirTapeSchemes (pack pack_length)
open Cascade.PacketRoute Yao.PrepWriter GlueP
variable {q N k d : ℕ} [Fact q.Prime]
noncomputable def matrix (i : Fin N) : Fin (count (Bit N d)) → ZMod q := fold d (fun j => Pi.single (idx (Bit N d) (i,j)) (1 : ZMod q))
noncomputable def flat (r : Fin N → Fin d → ZMod q) := fun i : Fin (count (Bit N d)) => Function.uncurry r ((idx _).symm i)
theorem product (r : Fin N → Fin d → ZMod q) (i : Fin N) :
    (∑ j,matrix i j*flat r j)=fold d (r i) := by
  let f := ThresholdVESSNormalize.combine (q:=q) (flat r)
  change f.toAddMonoidHom (fold d _) = _
  apply (fold_linear f.toAddMonoidHom d (fun j => Pi.single (idx (Bit N d) (i,j)) (1 : ZMod q))).symm.trans
  congr 1
  funext j
  simp [f,ThresholdVESSNormalize.combine,flat,Pi.single_apply,ite_mul,ite_smul]

def concatenate : List Writer → Writer
  | [] => lit []
  | a::xs => cat a (concatenate xs)
theorem concatenate_value (e : Env) (xs : List Writer) :
    (concatenate xs).value e=(xs.map (fun i => i.value e)).flatten := by induction xs <;> simp_all [concatenate,cat,lit]

theorem testBit (d z : ℕ) (j : Fin d) : bits d z j=z.testBit j.val := by
  induction d generalizing z with
  | zero => exact j.elim0
  | succ d ih =>
    induction j using Fin.cases with
    | zero => simp [bits]
    | succ i => simpa [bits,Nat.testBit_succ] using ih (z/2) i

noncomputable def piece (b : ℕ) : Coin N d → Writer
  | .inr i => slice 1 (i.val*b) b
  | .inl ((i,j),l) =>
    let z := lit (toBits b 0)
    let u := slice 4 ((idx (Bit N d) (i,j)).val*b) b
    let no := (![lit (toBits b 1),u,z] l)
    if j.val<b then test 2 (i.val*b+j.val) (![z,z,u] l) no else no
noncomputable def select (N d b D : ℕ) := route D [1,2,3,4]
  (concatenate (List.ofFn fun j : Fin (count (Coin N d)) => piece b ((idx _).symm j)))

theorem select_run (b D : ℕ) (hb : q≤2^b) (x : Fin N → ZMod q) (a : Fin k → ZMod q) (r : Fin N → Fin d → ZMod q)
    (hi : (encodeTuple [pack b (fun i => fold d (r i)),pack b (fun i => ThresholdFeldmanSharing.share a (x i)),pack b a,pack b (flat r)]).length≤D) :
    (select N d b D).M.run (encodeTuple [pack b (fun i => fold d (r i)),pack b (fun i => ThresholdFeldmanSharing.share a (x i)),pack b a,pack b (flat r)])=
      PMF.pure (ThresholdVESSAdvanceTape.slopes x a r b) := by
  let share := fun i => ThresholdFeldmanSharing.share a (x i)
  let ws := [pack b (fun i => fold d (r i)),pack b share,pack b a,pack b (flat r)]
  let e := env (ld [1,2,3,4] ws)
  have p1 : e 1=pack b (fun i => fold d (r i)) := by simp (config:={decide:=true}) [e,ws,env,port,ld,updApp,Function.update_apply]
  have p2 : e 2=pack b share := by simp (config:={decide:=true}) [e,ws,env,port,ld,updApp,Function.update_apply]
  have p4 : e 4=pack b (flat r) := by simp (config:={decide:=true}) [e,ws,env,port,ld,updApp,Function.update_apply]
  have bit (i : Fin N) (j : Fin b) : SigabaNeo.Tape.hd ((e 2).drop (i.val*b+j.val))=bits b (share i).val j := by
    have key := ThresholdVESSBoardTape.onebit b (share i).val j
    rw [←ThresholdGSFlatVector.slice b share i] at key
    rw [List.drop_take,List.take_take,min_eq_left (by omega : 1≤b-j.val),List.drop_drop] at key
    rw [p2]
    cases h : (pack b share).drop (i.val*b+j.val) <;> simp_all [SigabaNeo.Tape.hd]
  have one (j : Coin N d) : (piece b j).value e=toBits b (ThresholdVESSHonestAffine.slope x a r j).val := by
    rcases j with ⟨⟨i,j⟩,l⟩|i
    · by_cases low : j.val<b
      · let jb : Fin b := ⟨j.val,low⟩
        have eq : bits d (share i).val j=bits b (share i).val jb := by simp [testBit,jb]
        have read := bit i jb
        change SigabaNeo.Tape.hd ((e 2).drop (i.val*b+j.val))=bits b (share i).val jb at read
        cases v : bits b (share i).val jb <;> fin_cases l <;>
        simp [piece,low,test,read,v,eq,slice,p4,ThresholdGSFlatVector.slice,flat,lit,ThresholdVESSHonestAffine.slope,←show share i=ThresholdFeldmanSharing.share a (x i) from rfl,ZMod.val_one]
      · have high : bits d (share i).val j=false := by
          rw [testBit]
          exact Nat.testBit_lt_two_pow ((share i).val_lt.trans_le (hb.trans (Nat.pow_le_pow_right (by decide) (by omega))))
        fin_cases l <;> simp [piece,low,high,slice,p4,ThresholdGSFlatVector.slice,flat,lit,ThresholdVESSHonestAffine.slope,←show share i=ThresholdFeldmanSharing.share a (x i) from rfl,ZMod.val_one]
    · simp [piece,slice,p1,ThresholdGSFlatVector.slice,ThresholdVESSHonestAffine.slope]
  rw [select,route_run _ _ _ _ (by unfold Reserved;decide) (by decide) (by decide) rfl hi]
  change PMF.pure ((concatenate _).value e)=_
  simp only [concatenate_value,List.map_ofFn,Function.comp_def,one,ThresholdVESSAdvanceTape.slopes,pack]

noncomputable def machine (d b k : ℕ) (x : Fin N → ZMod q) :=
  let ks := [b*k,b*count (Bit N d)]
  let shares := ThresholdGSFlatVector.dots b (fun i (j : Fin k) => x i^j.val)
  let folds := ThresholdGSFlatVector.dots b (matrix (q:=q) (N:=N) (d:=d))
  seq (RSAHashStages.save ks (.reg 0) shares) (seq (RSAHashStages.save (b*N::ks) (.reg 2) folds)
    (select N d b (RSAHashStages.bytes (b*N::b*N::ks))))
theorem run (b : ℕ) (hb : 2*q≤2^b) (x : Fin N → ZMod q) (a : Fin k → ZMod q) (r : Fin N → Fin d → ZMod q) :
    (machine d b k x).M.run (encodeTuple [pack b a,pack b (flat r)])=PMF.pure (ThresholdVESSAdvanceTape.slopes x a r b) := by
  let ws := [pack b a,pack b (flat r)]
  let ks := [b*k,b*count (Bit N d)]
  let sh := pack b (fun i => ThresholdFeldmanSharing.share a (x i))
  let fo := pack b (fun i => fold d (r i))
  have lens : ws.map List.length=ks := by simp only [ws,ks,List.map_cons,List.map_nil,pack_length,flat]
  have shareCalc := ThresholdGSFlatVector.dot_run b hb (fun i (j : Fin k) => x i^j.val) a
  have sa := RSAHashStages.save_run ks (.reg 0) _ ws sh lens (by simpa [sh,ws,RSAHashWires.eval,ThresholdFeldmanSharing.share,mul_comm] using shareCalc)
  have lens' : (sh::ws).map List.length=b*N::ks := by simp [sh,lens]
  have fd := ThresholdGSFlatVector.dot_run b hb (matrix (q:=q) (N:=N) (d:=d)) (flat r)
  simp_rw [product] at fd
  have sf := RSAHashStages.save_run (b*N::ks) (.reg 2) _ (sh::ws) fo lens' fd
  rw [machine,followed _ _ _ _ sa,followed _ _ _ _ sf]
  apply select_run _ _ (by omega)
  change (encodeTuple (fo::sh::ws)).length≤_
  rw [RSAHashStages.enc_len,List.map_cons,lens']
  simp [fo,ks]
end Foundations.ThresholdVESSWitnessTape
