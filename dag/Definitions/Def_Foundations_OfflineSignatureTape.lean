import Definitions.Def_Foundations_OnlineSignatureTape
import Definitions.Def_Foundations_Impl_GenericThresholdSig_KeyGen
import Definitions.Def_Foundations_Impl_GenericThresholdSig_NormalizeKey

/-! # Costed offline generation of a certified one-time key

Boneh–Shoup §14.5.1, p. 595. The machine invokes the one-time generator,
normalizes its two decoded outputs and signs the public key with the long-term
signer. Its input contains the long-term secret key. Its output contains the
ephemeral public key, ephemeral secret key and certificate. -/
namespace Foundations.OfflineSignatureTape
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog GGMHM GlueP Cslib Turing ElGamalM
open CertifiedStream (W)
open GenericThresholdDec.KeyLoop (readKey)

def rearrange (B : ℕ) : Prog 42 :=
  rdN 3 1 39 B ⨾ rdN 4 1 39 B ⨾ .prim (.copy 5 3) ⨾ frmL 41 B [2,3,5,4]

theorem shape (B : ℕ) : (rearrange B).LoopFree ∧ (rearrange B).CoinFree := by
  refine ⟨⟨lf_rdN ..,lf_rdN ..,trivial,lf_frmL ..⟩,?_⟩
  have a := cf_rdN (3 : Fin 42) 1 39 B
  have b := cf_rdN (4 : Fin 42) 1 39 B
  have c := cf_frmL 41 B [2,3,5,4]
  simp only [Prog.CoinFree] at *
  simp [rearrange,Prog.coinFreeB,a,b,c]

noncomputable def arrange (B : ℕ) := parseM [1,2] (rearrange B) (8*(B+1)) (24*(B+1))

theorem arranged (pk sk master : W) (B : ℕ) (hp : pk.length<B) (hs : sk.length<B)
    (hm : master.length<B) :
    (arrange B).run (encodeTuple [GenericThresholdSig.NormalizeKey.wire (pk,sk),master]) =
      PMF.pure (encodeTuple [master,pk,pk,sk]) := by
  rw [arrange,run_parseM _ (by unfold Reserved;decide) _ (shape ..).1 (shape ..).2 _ _ _ rfl
    (by simp [GenericThresholdSig.NormalizeKey.wire,GGM.length_encodeTuple'];omega) (by simp [GenericThresholdSig.NormalizeKey.wire,GGM.length_encodeTuple'];omega)]
  simp only [rearrange,run_seq]
  rw [run_rdN (o:=3) (x:=1) (d:=39) (by decide) (by decide) (by decide) pk (encodeTuple [sk]) B _
    (by simp [ld,updApp,GenericThresholdSig.NormalizeKey.wire,encodeTuple_cons]) (by simp [ld,updApp]) hp]
  rw [run_rdN (o:=4) (x:=1) (d:=39) (by decide) (by decide) (by decide) sk [] B _
    (by simp [encodeTuple_single]) (by simp [ld,updApp]) hs]
  simp only [run_prim,Prim.apply]
  rw [run_frmL_full _ _ _ _ (by decide) (by decide) (by
    intro i hi; simp at hi; rcases hi with rfl|rfl|rfl|rfl <;> simp [ld,updApp] <;> omega)]
  simp [ld,updApp,clrL]

def prefixWord (p : Signature.Params) := MultiTapeTM.frame (encodeTuple [Signature.paramsWord p])

noncomputable def machine (p p₁ : Signature.Params) (long one : Impl Signature.sig) (B : ℕ) :=
  let n := 24*(B+1)
  let gen := (one.machine Signature.Alg.keyGen).andThenLin (GenericThresholdSig.NormalizeKey.machine B)
  (RevocationTree.Call.addM (prefixWord p₁) n).andThenLin
    ((Carry.onFirst gen n).andThenLin ((arrange B).andThenLin (OnlineSignatureTape.machine p long B)))

theorem law (p p₁ : Signature.Params) (long one : Impl Signature.sig) (B : ℕ) (master : W)
    (hp : (Signature.paramsWord p).length<B) (hq : (Signature.paramsWord p₁).length<B)
    (hm : master.length<B) (hg : (one.machine Signature.Alg.keyGen).time<B)
    (hs : (long.machine Signature.Alg.sign).time<B) :
    (machine p p₁ long one B).run (encodeTuple [master]) =
      (CertifiedStream.offline p p₁ long one master).map (fun z => encodeTuple [z.1.1,z.1.2,z.2]) := by
  let G := one.machine Signature.Alg.keyGen
  let x := encodeTuple [Signature.paramsWord p₁]
  let n := 24*(B+1)
  have hlen : (MultiTapeTM.frame x ++ encodeTuple [master]).length ≤ n := by
    simp [x,n,GGM.length_encodeTuple',length_frame];omega
  rw [machine,Machine.run_andThenLin,RevocationTree.Call.add_run _ _ _ (by simp [GGM.length_encodeTuple'];omega),
    PMF.pure_bind,Machine.run_andThenLin,prefixWord,Carry.run_onFirst _ (24*(B+1)) (encodeTuple [Signature.paramsWord p₁]) (encodeTuple [master]) hlen,
    Machine.run_andThenLin,PMF.bind_map,PMF.bind_bind]
  simp only [CertifiedStream.offline,Signature.keyGen,out2,Impl.run,PMF.map_comp,PMF.map_bind,PMF.bind_map]
  apply Probability.PMF.bind_congr_on_support
  intro raw hr
  have hl := MLoop.length_le_time_of_mem_run G x raw hr
  have hraw : raw.length<B := hl.trans_lt hg
  rw [GenericThresholdSig.NormalizeKey.run_machine _ _ hraw.le,PMF.pure_bind]
  let keys := readKey raw
  have hb := GenericThresholdSig.KeyGenTape.length_read raw
  have hk : keys.1.length<B := hb.1.trans_lt hraw
  have hd : keys.2.length<B := hb.2.trans_lt hraw
  change ((arrange B).andThenLin _).run (encodeTuple [GenericThresholdSig.NormalizeKey.wire keys,master]) = _
  rw [Machine.run_andThenLin,arranged _ _ _ _ hk hd hm,PMF.pure_bind,
    OnlineSignatureTape.law _ _ _ _ _ _ _ hp hm hk hk hd hs]
  simp [CertifiedStream.online,keys,readKey,Signature.sig,Signature.Alg.keyGen,PMF.map_comp,Function.comp_def]

def onlineBound (B signer : ℕ) :=
  let parse := KM*(500*(B+1))^2
  500000*parse*(500000*(Carry.onFirstFactor (24*(B+1))*RevocationTree.Call.singleCost signer)*parse)

def bound (B parameter generator signer : ℕ) :=
  let n := 24*(B+1)
  let normalize := (KM+6*3^42*65*241)*(100*(B+1))^2
  let gen := 500000*generator*normalize
  let attach := RevocationTree.Call.addCost (2*(2*parameter+1)+1) n
  500000*attach*(500000*(Carry.onFirstFactor n*gen)*
    (500000*(KM*(600*(B+1))^2)*onlineBound B signer))

theorem cost (p p₁ : Signature.Params) (long one : Impl Signature.sig) (B : ℕ)
    (hp : (Signature.paramsWord p).length ≤ B) :
    (machine p p₁ long one B).cost ≤ bound B (Signature.paramsWord p₁).length
      (one.machine Signature.Alg.keyGen).cost (long.machine Signature.Alg.sign).cost := by
  let n := 24*(B+1)
  have ha := cost_parseM_le [1,2] (shape B).1 (8*(B+1)) n
  have ha' := ha.trans (Nat.mul_le_mul_left KM (Nat.pow_le_pow_left (m := 600*(B+1)) (by
    simp [n,rearrange,pcount,pcount_rdN,pcount_frmL];omega) 2))
  have hg := (Machine.cost_andThenLin_le_mul (one.machine Signature.Alg.keyGen)
    (GenericThresholdSig.NormalizeKey.machine B)).trans (Nat.mul_le_mul_left _
      (GenericThresholdSig.NormalizeKey.cost_machine B))
  unfold machine bound
  apply (Machine.cost_andThenLin_le_mul ..).trans
  apply Nat.mul_le_mul
  · apply Nat.mul_le_mul_left
    simpa [prefixWord,length_frame,GGM.length_encodeTuple'] using RevocationTree.Call.add_cost (prefixWord p₁) n
  · apply (Machine.cost_andThenLin_le_mul ..).trans
    apply Nat.mul_le_mul
    · apply Nat.mul_le_mul_left
      exact (Carry.cost_onFirst_le ..).trans (Nat.mul_le_mul_left _ hg)
    · apply (Machine.cost_andThenLin_le_mul ..).trans
      exact Nat.mul_le_mul (Nat.mul_le_mul_left _ ha') (OnlineSignatureTape.cost p long B hp)

end Foundations.OfflineSignatureTape
