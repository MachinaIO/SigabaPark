import Definitions.Def_Foundations_GaloisSerializedDigest

/-! Four-input tape machine computing the transmitted GCM tag from the
reserved-block answer, the nonce-mask answer, the AD, and the ciphertext. -/
set_option maxRecDepth 16384
namespace Foundations.GaloisAuthTape
open Cslib SigabaNeo Tape Tape.Prog GlueP GGMHM ElGamalM
open GaloisConcreteEncoding GaloisConcreteField GaloisSerializedDigest GaloisPolynomial GaloisLengths
open GaloisByteTape (total raw chunks)
abbrev W := List Bool

def program (a c : ℕ) := GaloisByteTape.program 128 a c ⨾ (.prim (.carry OTP.xorOp 41 11) : Prog 42)
def cap (a c : ℕ) := GaloisHornerTape.wireBound (total a c)+260
noncomputable def machine (a c : ℕ) := parseM [8,9,10,11] (program a c) (cap a c) (cap a c)
theorem shape (a c : ℕ) : (program a c).LoopFree ∧ (program a c).CoinFree :=
  ⟨⟨(GaloisByteTape.shape ..).1,trivial⟩,by simp only [program,CoinFree,coinFreeB,Bool.and_eq_true_iff];exact ⟨(GaloisByteTape.shape ..).2,trivial⟩⟩

theorem rep_keep (P : Prog 42) (h : ∀ s, P.run s 11=s 11) (n : ℕ) (s : Store 42) :
    (rep 41 P n).run s 11=s 11 := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih => rw [rep,run_seq,ih,h]

theorem keep (a c : ℕ) (s : Store 42) : (GaloisByteTape.program 128 a c).run s 11=s 11 := by
  have step (x : Store 42) : GaloisMultiplyTape.step.run x 11=x 11 := by
    simp only [GaloisMultiplyTape.step,GaloisMultiplyTape.advance,run_seq,run_prim,run_ifBit,run_putW]
    rw [run_mvL (by decide)]
    split <;> split <;> simp [Prim.apply,Prog.nop]
  have round (x : Store 42) : (GaloisHornerTape.round 128).run x 11=x 11 := by
    simp only [GaloisHornerTape.round,GaloisMultiplyTape.program,run_seq,run_putW,run_prim,rep_keep _ step]
    rw [run_mvL (by decide)];simp [Prim.apply]
  simp only [GaloisByteTape.program,GaloisByteTape.load,GaloisHornerTape.program,run_seq,run_putW,
    rep_keep _ round,NumberKit.run_emitW]
  rw [run_mvL (by decide)];simp

noncomputable def digestWord (key : GaloisBlockQueries.Bits) (x : Input) :=
  GaloisHornerTape.fold (PRF.funWord key) (List.replicate 128 false) (allWords x)

theorem digest_len (key : GaloisBlockQueries.Bits) (x : Input) : (digestWord key x).length=128 := by
  have aux (ws : List W) (acc : W) (h : acc.length=128) :
      (GaloisHornerTape.fold (PRF.funWord key) acc ws).length=128 := by
    induction ws generalizing acc with
    | nil => exact h
    | cons w ws ih => apply ih; simp [GaloisHornerTape.update,GaloisBinary.product,GaloisBinary.multiply_length]
  exact aux _ _ (List.length_replicate ..)

theorem digest_val (key : GaloisBlockQueries.Bits) (x : Input) : decode (digestWord key x) =
    digest block.toEmbedding lengthBlock.toEmbedding (bits.symm key) x := by
  have h := machine_digest key x
  have e := GaloisByteTape.law _ _ _ _ _ (PRF.funWord_length key) (bytes_len x.ad) (bytes_len x.ct)
  rw [PRF.funWord_length key] at e
  rw [e,PMF.pure_map,← flat,← all_len,unchunk _ (widths x)] at h
  have eq := congrArg (fun μ : PMF R => μ.support) h
  simpa [digestWord] using eq

theorem run (key mask : GaloisBlockQueries.Bits) (x : Input) :
    (machine x.ad.length x.ct.length).run (encodeTuple [PRF.funWord key,bytes x.ad,bytes x.ct,PRF.funWord mask]) =
      PMF.pure (OTP.xorWord (digestWord key x) (PRF.funWord mask)) := by
  let s := ld ([8,9,10,11] : List (Fin 42)) [PRF.funWord key,bytes x.ad,bytes x.ct,PRF.funWord mask]
  have hbound : (encodeTuple [PRF.funWord key,bytes x.ad,bytes x.ct,PRF.funWord mask]).length ≤ cap x.ad.length x.ct.length := by
    simp [GGM.length_encodeTuple',PRF.funWord_length,bytes_len,cap,GaloisHornerTape.wireBound,total,GaloisByteTape.count];omega
  rw [machine,run_parseM _ (by unfold Reserved;decide) _ (shape ..).1 (shape ..).2 _ _ _ rfl (by
    intro z hz; simp at hz;rcases hz with rfl|rfl|rfl|rfl <;>
      simp [PRF.funWord_length,bytes_len,cap,GaloisHornerTape.wireBound,total,GaloisByteTape.count] <;> omega) hbound]
  apply congrArg PMF.pure
  change OTP.xorWord ((GaloisByteTape.program 128 _ _).run s 41) ((GaloisByteTape.program 128 _ _).run s 11)=_
  rw [keep]
  have hs : s 11=PRF.funWord mask := by simp [s,ld,updApp]
  rw [hs]
  apply congrArg (fun w => OTP.xorWord w (PRF.funWord mask))
  have e := GaloisByteTape.load_run x.ad.length x.ct.length s (by simpa [s,ld,updApp] using bytes_len x.ct)
  have h₁ : (GaloisByteTape.load x.ad.length x.ct.length).run s 8 = PRF.funWord key := e.1.trans (by simp [s,ld,updApp])
  have h₂ : (GaloisByteTape.load x.ad.length x.ct.length).run s 9 = (allWords x).flatten := by
    rw [flat,e.2];simp [s,ld,updApp]
  simp only [GaloisByteTape.program,GaloisHornerTape.program,run_seq,run_putW]
  rw [← all_len x]
  change (rep 41 (GaloisHornerTape.round 128) _).run _ 41=digestWord key x
  have hk := GaloisHornerTape.fold_run (key:=PRF.funWord key) (xs:=allWords x)
    (s:=Function.update ((GaloisByteTape.load x.ad.length x.ct.length).run s) 41 (List.replicate 128 false))
    (acc:=List.replicate 128 false) (by simpa using h₁) (by simpa using h₂) (by simp) (widths x)
  simpa only [PRF.funWord_length,digestWord] using hk

theorem correct (key mask : GaloisBlockQueries.Bits) (x : Input) :
    let tag := digest block.toEmbedding lengthBlock.toEmbedding (bits.symm key) x + bits.symm mask
    (machine x.ad.length x.ct.length).run (encodeTuple [PRF.funWord key,bytes x.ad,bytes x.ct,PRF.funWord mask]) =
      PMF.pure (PRF.funWord (bits tag)) := by
  rw [run]
  let w := OTP.xorWord (digestWord key x) (PRF.funWord mask)
  have hl : w.length=128 := by simp [w,digest_len]
  have hv := GaloisBinary.eval_xor two theta (digestWord key x) (PRF.funWord mask) (by simp [PRF.funWord_length,digest_len])
  change decode w = decode (digestWord key x) + decode (List.ofFn mask) at hv
  rw [digest_val,decode_word] at hv
  have repr := PRF.funWord_wordFun w
  rw [hl] at repr
  have e := decode_word (PRF.wordFun 128 w)
  change decode (PRF.funWord _) = _ at e
  rw [repr,hv] at e
  have eb := congrArg (fun z => bits z) e
  simp only [AddEquiv.apply_symm_apply] at eb
  change PMF.pure w = _
  rw [eb,repr]

theorem cost (a c : ℕ) : (machine a c).cost ≤ KM*(50000*(total a c+1))^2 := by
  apply (cost_parseM_le [8,9,10,11] (shape ..).1 _ _).trans
  apply Nat.mul_le_mul_left;apply Nat.pow_le_pow_left
  simp [program,GaloisByteTape.program,GaloisByteTape.load,GaloisHornerTape.program,GaloisHornerTape.round,
    GaloisMultiplyTape.program,GaloisMultiplyTape.step,GaloisMultiplyTape.advance,pcount,pcount_putW,pcount_rep,
    pcount_mvL,GaloisBinary.mask,Prog.nop,cap,GaloisHornerTape.wireBound,DHM.pcount_emitW,GaloisByteTape.padding,
    GaloisByteTape.suffix,GaloisByteTape.len64,total,GaloisByteTape.count];omega

end Foundations.GaloisAuthTape
