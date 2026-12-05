import Definitions.Def_Foundations_ECBCCallerStages
import Definitions.Def_Foundations_CMACCallerCorrect

/-! # Padded and truncated two-key ECBC with a serialized key argument -/
namespace Foundations.ECBCCallerMachine
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib Turing GlueP ElGamalM GGMHM
open ECBCCallerStages (W splitP inner outer)
def cap (p : Cipher.Params) (c : BlockCipher.Params) (L : ℕ) :=
  (Cipher.paramsWord p).length+(CBCI.pwB c).length+2*c.keyLen+c.blockLen*(L+1)+1
noncomputable def stage (fields : List (Fin 42)) (P : Prog 42) (B : ℕ) := parseM fields P (B+1) (32*B+32)
noncomputable def prepare (p : Cipher.Params) (c : BlockCipher.Params) (L : ℕ) :=
  let B := cap p c L
  Carry.carry (stage [1,2,3] (splitP c.keyLen B) B) (EncodedPRFPadTape.machine c.blockLen L)
    (stage [1,2,3] (inner (Cipher.paramsWord p) B) B) (32*B+32)
noncomputable def chained (p : Cipher.Params) (c : BlockCipher.Params) (L : ℕ) (G : Machine) :=
  let B := cap p c L
  Carry.carry (prepare p c L) (HashAuthMachine.decoded (CBCTagMachine.machine p c (L+1) G))
    (stage [1,2] (outer (CBCI.pwB c) B) B) (32*B+32)
noncomputable def machine (p : Cipher.Params) (c : BlockCipher.Params) (L w : ℕ) (G E : Machine) :=
  (chained p c L G).andThenLin (E.andThenLin (BlockTagStages.cut c.blockLen w))

theorem prepare_law (p : Cipher.Params) (c : BlockCipher.Params) (L : ℕ) (k q : W)
    (hk : k.length=2*c.keyLen) (hn : 0<c.blockLen) (hq : q.length ≤ c.blockLen*L) :
    (prepare p c L).run (encodeTuple [Cipher.paramsWord p,k,q])=PMF.pure
      (encodeTuple [encodeTuple [Cipher.paramsWord p,k.take c.keyLen,EncodedPRF.pad c.blockLen q],k.drop c.keyLen]) := by
  let B := cap p c L
  have hb : B=(Cipher.paramsWord p).length+(CBCI.pwB c).length+2*c.keyLen+c.blockLen*(L+1)+1 := rfl
  have big : c.blockLen*(L+1)=c.blockLen*L+c.blockLen := Nat.mul_succ ..
  have hpad : (EncodedPRF.pad c.blockLen q).length ≤ c.blockLen*(L+1) := by
    rw [EncodedPRF.pad_len hn];gcongr
    exact (Nat.div_le_div_right hq).trans_eq (Nat.mul_div_cancel_left _ hn)
  have h0 : (stage [1,2,3] (splitP c.keyLen B) B).run (encodeTuple [Cipher.paramsWord p,k,q]) =
      PMF.pure (encodeTuple [q,k.take c.keyLen,k.drop c.keyLen]) := by
    rw [stage,run_parseM _ (by unfold Reserved;decide) _ (ECBCCallerStages.flags_split ..).1
      (ECBCCallerStages.flags_split ..).2 _ _ _ rfl (by intro z h;simp at h;rcases h with rfl|rfl|rfl <;> omega)
      (by simp [GGM.length_encodeTuple'];omega)]
    exact congrArg PMF.pure (ECBCCallerStages.split_run _ _ _ _ _ (by omega) (by omega))
  have h1 : (encodeTuple [q,k.take c.keyLen,k.drop c.keyLen]).length≤32*B+32 := by
    simp [GGM.length_encodeTuple'];omega
  rw [prepare,Carry.run_carry_tuple _ _ _ _ _ _ _ h0 h1,EncodedPRFPadTape.padding_law _ _ hn q hq,PMF.pure_bind]
  rw [stage,run_parseM _ (by unfold Reserved;decide) _ (ECBCCallerStages.flags_inner ..).1
    (ECBCCallerStages.flags_inner ..).2 _ _ _ rfl (by intro z h;simp at h;rcases h with rfl|rfl|rfl <;> simp [cap] <;> omega)
    (by simp [GGM.length_encodeTuple',cap];omega)]
  exact congrArg PMF.pure (ECBCCallerStages.inner_run _ _ _ _ _ (by unfold cap;omega) (by unfold cap;omega)
    (by simp [cap];omega) (by simp [cap];omega))

def tag (n : ℕ) (hn : 0<n) (w : ℕ) (f g : W → W) (q : W) :=
  (g (CBCTagTape.digest f (List.replicate n false) (ANSIRawMachine.chunk n hn (EncodedPRF.pad n q)))).take w

theorem law (p : Cipher.Params) (c : BlockCipher.Params) (L w : ℕ) (k q : W) (G E : Machine)
    (hk : k.length=2*c.keyLen) (hn : 0<c.blockLen) (hq : q.length ≤ c.blockLen*L) (f g : W → W)
    (hf : ∀ x : W,x.length=c.blockLen → G.run (encodeTuple [CBCI.pwB c,k.take c.keyLen,x])=
      PMF.pure (MultiTapeTM.frame (f x)) ∧ (f x).length=c.blockLen)
    (hg : ∀ x : W,x.length=c.blockLen → E.run (encodeTuple [CBCI.pwB c,k.drop c.keyLen,x])=
      PMF.pure (MultiTapeTM.frame (g x)) ∧ (g x).length=c.blockLen) :
    (machine p c L w G E).run (encodeTuple [Cipher.paramsWord p,k,q])=PMF.pure (encodeTuple [tag c.blockLen hn w f g q]) := by
  let n := c.blockLen
  let m := EncodedPRF.pad n q
  let xs := ANSIRawMachine.chunk n hn m
  have hl : m.length=n*(q.length/n+1) := EncodedPRF.pad_len hn q
  obtain ⟨flat,width,count⟩ := ANSIRawMachine.chunks n hn m ⟨_,hl⟩
  have bnd : q.length/n ≤ L := (Nat.div_le_div_right hq).trans_eq (Nat.mul_div_cancel_left _ hn)
  have size : m.length ≤ n*(L+1) := hl.le.trans (Nat.mul_le_mul_left _ (by omega))
  have cnt : xs.length ≤ L+1 := by change (ANSIRawMachine.chunk n hn m).length ≤ L+1;rw [count,hl,Nat.mul_div_cancel_left _ hn];omega
  let v := CBCTagTape.digest f (List.replicate n false) xs
  have lv : v.length=n := BlockTagStages.digest_width n f (fun x h => (hf x h).2) _ (by simp) xs width
  have key : (k.take c.keyLen).length=c.keyLen := by simp;omega
  have cbc := CBCTagMachine.law p c (L+1) G _ key hn f hf xs width cnt
  change (CBCTagMachine.machine p c (L+1) G).run (encodeTuple [Cipher.paramsWord p,k.take c.keyLen,(ANSIRawMachine.chunk n hn m).flatten])=PMF.pure (encodeTuple [v]) at cbc
  rw [flat] at cbc
  have h1 : (encodeTuple [encodeTuple [Cipher.paramsWord p,k.take c.keyLen,m],k.drop c.keyLen]).length≤32*cap p c L+32 := by
    simp [GGM.length_encodeTuple',cap,n] at *;omega
  have fin : (stage [1,2] (outer (CBCI.pwB c) (cap p c L)) (cap p c L)).run (encodeTuple [v,k.drop c.keyLen]) =
      PMF.pure (encodeTuple [CBCI.pwB c,k.drop c.keyLen,v]) := by
    rw [stage,run_parseM _ (by unfold Reserved;decide) _ (ECBCCallerStages.flags_outer ..).1
      (ECBCCallerStages.flags_outer ..).2 _ _ _ rfl (by intro z h;simp at h;rcases h with rfl|rfl <;> simp [cap,Nat.mul_succ,n] at * <;> omega)
      (by simp [GGM.length_encodeTuple',cap,Nat.mul_succ,n] at *;omega)]
    exact congrArg PMF.pure (ECBCCallerStages.outer_run _ _ _ _ (by unfold cap;omega)
      (by simp [cap,Nat.mul_succ,n] at *;omega) (by simp [cap];omega))
  rw [machine,Machine.run_andThenLin,chained,Carry.run_carry_tuple _ _ _ _ _ _ _
    (prepare_law p c L k q hk hn hq) h1,HashAuthMachine.run_decoded,cbc,PMF.pure_map,PRFMAC.dec1_encodeTuple_single,
    PMF.pure_bind,fin,PMF.pure_bind,Machine.run_andThenLin,(hg v lv).1,PMF.pure_bind,
    ←encodeTuple_single,BlockTagStages.cut_law _ _ _ (hg v lv).2.le]

  rfl

end Foundations.ECBCCallerMachine
