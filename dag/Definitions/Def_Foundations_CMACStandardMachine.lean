import Definitions.Def_Foundations_BlockTagStages

/-! # CMAC at a fixed key, including the standard subkey schedule
The machine computes its own zero-block encryption, derives both masks, classifies
and pads the raw input, chains the blocks, and returns the framed truncated tag.
The branch at the zero-length input uses the second mask. -/
namespace Foundations.CMACStandardMachine
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib Turing
open GlueP ElGamalM GGMHM BlockTagStages CMACDoubling PrefixCBCExpansion

def zero (n : ℕ) := List.replicate n false
def job (p : BlockCipher.Params) (k : W) := encodeTuple [CBCI.pwB p,k,zero p.blockLen]
def cap (p : Cipher.Params) (c : BlockCipher.Params) (k : W) (T : ℕ) :=
  (Cipher.paramsWord p).length+k.length+T+c.blockLen+1

noncomputable def pre (p : Cipher.Params) (c : BlockCipher.Params) (r k : W) (G : Machine) (T : ℕ) : Machine :=
  let B := cap p c k T
  let post := CMACKeyedInput.post r (Cipher.paramsWord p) k c.blockLen T B
  Carry.carry (boundedM (carryP (job c k) T) T) (HashAuthMachine.decoded G)
    (parseM [7,4] post (B+1) (4*B+4)) (2*((job c k).length+T)+2)

theorem pre_law (p : Cipher.Params) (c : BlockCipher.Params) (r k : W) (G : Machine) (T : ℕ)
    (q seed : W) (hn : 0<c.blockLen) (hq : q.length ≤ T) (hs : seed.length=c.blockLen)
    (call : G.run (job c k)=PMF.pure (encodeTuple [seed])) :
    (pre p c r k G T).run q = PMF.pure (encodeTuple [Cipher.paramsWord p,k,
      CMACRawTape.code c.blockLen (keys r seed) q]) := by
  let B := cap p c k T
  have hb : B=(Cipher.paramsWord p).length+k.length+T+c.blockLen+1 := rfl
  rw [pre,Carry.run_carry_tuple _ _ _ _ q (job c k) [q] (carry_law _ _ _ hq)
    (by simp [GGM.length_encodeTuple'];omega),HashAuthMachine.run_decoded,call,PMF.pure_map,
    PRFMAC.dec1_encodeTuple_single,PMF.pure_bind]
  rw [run_parseM _ (by unfold Reserved;decide) _ (CMACKeyedInput.flags ..).1 (CMACKeyedInput.flags ..).2 _ _ _
    rfl (by intro z hz;simp at hz;rcases hz with rfl|rfl <;> unfold cap <;> omega)
    (by simp [GGM.length_encodeTuple',cap];omega),
    CMACKeyedInput.output _ _ _ _ _ _ _ _ hn hs hq (by unfold cap;omega) (by unfold cap;omega) (by unfold cap;omega)]

noncomputable def machine (p : Cipher.Params) (c : BlockCipher.Params) (r k : W) (G : Machine) (T w : ℕ) : Machine :=
  (pre p c r k G T).andThenLin ((CBCTagMachine.machine p c (T+c.blockLen) G).andThenLin (cut c.blockLen w))

def blocks (n : ℕ) (hn : 0<n) (r seed q : W) :=
  let k := fun b => PRF.wordFun n (keys r seed b)
  (DualFinalMask.enc k (StandardMACPadding.classes hn (CMACRawParts.readParts n hn q))).map PRF.funWord

theorem law (p : Cipher.Params) (c : BlockCipher.Params) (r k : W) (G : Machine) (T w : ℕ)
    (hk : k.length=c.keyLen) (hn : 0<c.blockLen) (f : W → W)
    (hf : ∀ x : W,x.length=c.blockLen → G.run (encodeTuple [CBCI.pwB c,k,x]) =
      PMF.pure (MultiTapeTM.frame (f x)) ∧ (f x).length=c.blockLen) (q : W) (hq : q.length ≤ T) :
    let s := f (zero c.blockLen)
    (machine p c r k G T w).run q = PMF.pure (encodeTuple [
      (CBCTagTape.digest f (zero c.blockLen) (blocks c.blockLen hn r s q)).take w]) := by
  let n := c.blockLen
  let s := f (zero n)
  have h0 : (zero n).length=n := by simp [zero]
  have hs : s.length=n := (hf _ h0).2
  have nz : s≠[] := by intro he;rw [he] at hs;simp at hs;omega
  have l1 := (width r s nz).trans hs
  have nz' : double r s≠[] := by intro he;rw [he] at l1;simp at l1;omega
  have l2 := (width r _ nz').trans l1
  let xs := blocks n hn r s q
  have lens (x : W) (hx : x ∈ xs) : x.length=n := by
    obtain ⟨b,_,rfl⟩ := List.mem_map.mp hx;exact PRF.funWord_length b
  have eqk (b : Bool) : PRF.funWord (PRF.wordFun n (keys r s b))=keys r s b := by
    have h : (keys r s b).length=n := by cases b <;> simp [keys,l1,l2]
    rw [←h,PRF.funWord_wordFun]
  have eq : CMACRawTape.code n (keys r s) q=xs.flatten := by
    simpa only [eqk,xs,blocks,List.flatMap_def] using CMACRawBridge.agreement n hn (fun b => PRF.wordFun n (keys r s b)) q
  have size : xs.length ≤ T+n := by
    have z := CMACKeyedInput.size_code n T hn (keys r s) q hq
    rw [eq,CBC.length_flatten_of _ _ lens] at z
    exact le_trans (by simpa using Nat.mul_le_mul_left xs.length hn) z
  have call : G.run (job c k)=PMF.pure (encodeTuple [s]) := by simpa [job,encodeTuple_single,s,n] using (hf _ h0).1
  rw [machine,Machine.run_andThenLin,pre_law p c r k G T q s hn hq hs call,PMF.pure_bind,eq,
    Machine.run_andThenLin,CBCTagMachine.law p c (T+n) G k hk hn f hf xs lens size,PMF.pure_bind]
  exact cut_law n w _ (le_of_eq (digest_width n f (fun x h => (hf x h).2) _ h0 xs lens))

end Foundations.CMACStandardMachine
