import Definitions.Def_Foundations_BlockTagStages
import Definitions.Def_Foundations_EncodedPRFPadTape

/-! # Padded and truncated ECBC on raw words, Boneh–Shoup §6.9
Both keyed block evaluators are supplied at the native block interface. The
10-star encoding always appends its marker, including on aligned inputs. -/
namespace Foundations.ANSIRawMachine
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib Turing
open GlueP ElGamalM GGMHM BlockTagStages CMACDoubling

def inputP (a k : W) (B : ℕ) : Prog 42 :=
  putW 41 (encodeTuple [a,k]) ⨾ frmL 41 B [0]

noncomputable def inputM (a k : W) (B : ℕ) := boundedM (inputP a k B) B

theorem flags (a k : W) (B : ℕ) : (inputP a k B).LoopFree ∧ (inputP a k B).CoinFree :=
  ⟨⟨loopFree_putW ..,lf_frmL ..⟩,SchnorrM.SchnorrImpl.cf_seq (coinFree_putW ..) (cf_frmL ..)⟩

theorem input_law (a k x : W) (B : ℕ) (h : x.length ≤ B) :
    (inputM a k B).run x=PMF.pure (encodeTuple [a,k,x]) := by
  rw [inputM,run_boundedM _ (flags ..).1 (flags ..).2,List.take_of_length_le (by omega),inputP,
    run_seq,run_putW,run_frmL _ _ _ _ (by decide) (by decide) (by intro i hi;simp at hi;subst i;simpa [inputStore] using h)]
  simp [inputStore,encodeTuple_cons,encodeTuple_nil]

def chunk (n : ℕ) (hn : 0<n) (x : W) : List W :=
  if h : x=[] then [] else x.take n :: chunk n hn (x.drop n)
termination_by x.length
decreasing_by have := List.length_pos_iff.mpr h;simp;omega

theorem chunks (n : ℕ) (hn : 0<n) (x : W) (aligned : n ∣ x.length) :
    (chunk n hn x).flatten=x ∧ (∀ b ∈ chunk n hn x,b.length=n) ∧ (chunk n hn x).length=x.length/n := by
  rw [chunk];split
  · next e => subst x;simp
  · next ne =>
      obtain ⟨j,hj⟩ := aligned
      have pos := List.length_pos_iff.mpr ne
      cases j with
      | zero => simp only [Nat.mul_zero] at hj;omega
      | succ j =>
        rw [Nat.mul_succ] at hj
        have ge : n ≤ x.length := by omega
        have len : (x.drop n).length=n*j := by simp;omega
        obtain ⟨flat,hw,sz⟩ := chunks n hn (x.drop n) ⟨j,len⟩
        refine ⟨by simp [flat],?_,?_⟩
        · intro b hb;rcases List.mem_cons.mp hb with rfl|h
          · simp [Nat.min_eq_left ge]
          · exact hw _ h
        · simp only [List.length_cons,sz,len,hj]
          rw [Nat.mul_div_cancel_left _ hn,←Nat.mul_succ,Nat.mul_div_cancel_left _ hn]
termination_by x.length
decreasing_by simp;omega

noncomputable def machine (p : Cipher.Params) (c : BlockCipher.Params) (k j : W) (G E : Machine) (L w : ℕ) : Machine :=
  let n := c.blockLen
  let C := CBCTagMachine.machine p c (L+1) G
  (EncodedPRFPadTape.machine n L).andThenLin ((inputM (Cipher.paramsWord p) k (n*(L+1))).andThenLin
    ((HashAuthMachine.decoded C).andThenLin ((inputM (CBCI.pwB c) j n).andThenLin (E.andThenLin (cut n w)))))

theorem law (p : Cipher.Params) (c : BlockCipher.Params) (k j : W) (G E : Machine) (L w : ℕ)
    (hk : k.length=c.keyLen) (hn : 0<c.blockLen) (f g : W → W)
    (hf : ∀ x : W,x.length=c.blockLen → G.run (encodeTuple [CBCI.pwB c,k,x])=
      PMF.pure (MultiTapeTM.frame (f x)) ∧ (f x).length=c.blockLen)
    (hg : ∀ x : W,x.length=c.blockLen → E.run (encodeTuple [CBCI.pwB c,j,x])=
      PMF.pure (MultiTapeTM.frame (g x)) ∧ (g x).length=c.blockLen)
    (q : W) (hq : q.length ≤ c.blockLen*L) :
    let b := chunk c.blockLen hn (EncodedPRF.pad c.blockLen q)
    (machine p c k j G E L w).run q = PMF.pure (encodeTuple [
      (g (CBCTagTape.digest f (List.replicate c.blockLen false) b)).take w]) := by
  let n := c.blockLen
  let x := EncodedPRF.pad n q
  let xs := chunk n hn x
  have hl : x.length=n*(q.length/n+1) := EncodedPRF.pad_len hn q
  obtain ⟨flat,width,count⟩ := chunks n hn x ⟨_,hl⟩
  have bnd : q.length/n ≤ L := (Nat.div_le_div_right hq).trans_eq (Nat.mul_div_cancel_left _ hn)
  have size : x.length ≤ n*(L+1) := hl.le.trans (Nat.mul_le_mul_left _ (by omega))
  have cnt : xs.length ≤ L+1 := by change (chunk n hn x).length ≤ _;rw [count,hl,Nat.mul_div_cancel_left _ hn];omega
  let tag := CBCTagTape.digest f (List.replicate n false) xs
  have taglen : tag.length=n := digest_width n f (fun x h => (hf x h).2) _ (by simp) xs width
  have cbc := CBCTagMachine.law p c (L+1) G k hk hn f hf xs width cnt
  change (CBCTagMachine.machine p c (L+1) G).run (encodeTuple [Cipher.paramsWord p,k,(chunk n hn x).flatten])=PMF.pure (encodeTuple [tag]) at cbc
  rw [flat] at cbc
  rw [machine,Machine.run_andThenLin,EncodedPRFPadTape.padding_law _ _ hn q hq,PMF.pure_bind,
    Machine.run_andThenLin,input_law _ _ x _ size,PMF.pure_bind,Machine.run_andThenLin,
    HashAuthMachine.run_decoded,cbc,PMF.pure_map,PRFMAC.dec1_encodeTuple_single,PMF.pure_bind,
    Machine.run_andThenLin,input_law _ _ tag _ taglen.le,PMF.pure_bind,Machine.run_andThenLin,
    (hg tag taglen).1,PMF.pure_bind,←encodeTuple_single,cut_law _ _ _ (hg tag taglen).2.le]

end Foundations.ANSIRawMachine
