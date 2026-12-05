import Definitions.Def_Foundations_GaloisBlockEvaluation

/-! The chapter's byte-length convention. Group an MSB-first input bit string
into 128-coefficient words. Append the two 64-bit big-endian byte counts. -/
namespace Foundations.GaloisByteTape
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog GlueP GGMHM ElGamalM GaloisBinary
open GaloisHornerTape (fold wireBound)
def count (a : ℕ) := (a+15)/16
def padding (a : ℕ) := List.replicate (128*count a-8*a) false
def len64 (a : ℕ) := List.ofFn (fun i : Fin 64 => a.testBit (63-i.val))
def suffix (a c : ℕ) := len64 a ++ len64 c
def total (a c : ℕ) := count a + count c + 1
def raw (a c : ℕ) (d w : W) := d ++ padding a ++ w ++ padding c ++ suffix a c
theorem raw_length (a c : ℕ) (d w : W) (hd : d.length=8*a) (hw : w.length=8*c) :
    (raw a c d w).length = 128*total a c := by
  simp [raw,padding,suffix,len64,hd,hw,total,count]; omega

def chunks : ℕ → W → List W
  | 0,_ => []
  | n+1,w => w.take 128 :: chunks n (w.drop 128)
theorem chunked (n : ℕ) (w : W) (h : w.length=128*n) :
    (chunks n w).length=n ∧ (chunks n w).flatten=w ∧ ∀ u ∈ chunks n w, u.length=128 := by
  induction n generalizing w with
  | zero => simp_all [chunks]
  | succ n ih =>
    obtain ⟨hl,hf,hb⟩ := ih (w.drop 128) (by simp [h]; omega)
    simp [chunks,hl,hf,hb,h]; omega

def load (a c : ℕ) : Prog 42 :=
  NumberKit.emitW 9 (padding a) ⨾ mvL 9 10 (8*c) ⨾ NumberKit.emitW 9 (padding c ++ suffix a c)
def program (n a c : ℕ) := load a c ⨾ GaloisHornerTape.program n (total a c)
noncomputable def machine (n a c : ℕ) := parseM [8,9,10] (program n a c) (wireBound (total a c)) (wireBound (total a c))

theorem shape (n a c : ℕ) : (program n a c).LoopFree ∧ (program n a c).CoinFree := by
  refine ⟨⟨⟨DHM.lf_emitW ..,lf_mvL ..,DHM.lf_emitW ..⟩,(GaloisHornerTape.shape ..).1⟩,?_⟩
  simp only [program,load,Prog.CoinFree,Prog.coinFreeB,Bool.and_eq_true_iff]
  exact ⟨⟨NumberKit.coinFree_emitW ..,cf_mvL ..,NumberKit.coinFree_emitW ..⟩,(GaloisHornerTape.shape ..).2⟩

theorem load_run (a c : ℕ) (s : Store 42) (hw : (s 10).length=8*c) :
    (load a c).run s 8 = s 8 ∧ (load a c).run s 9 = raw a c (s 9) (s 10) := by
  simp only [load,run_seq,NumberKit.run_emitW]
  rw [run_mvL (by decide)]
  simp [raw,List.append_assoc,List.take_of_length_le hw.le]

theorem law (a c : ℕ) (key d w : W) (hk : key.length=128) (hd : d.length=8*a) (hw : w.length=8*c) :
    let xs := chunks (total a c) (raw a c d w)
    (machine key.length a c).run (encodeTuple [key,d,w]) = PMF.pure (fold key (List.replicate 128 false) xs) := by
  dsimp only
  let xs := chunks (total a c) (raw a c d w)
  obtain ⟨hl,hf,hb⟩ := chunked _ _ (raw_length a c d w hd hw)
  have outer : (encodeTuple [key,d,w]).length ≤ wireBound (total a c) := by
    simp [GGM.length_encodeTuple',wireBound,total,count,hk,hd,hw]; omega
  rw [machine,run_parseM _ (by unfold Reserved; decide) _ (shape ..).1 (shape ..).2 _ _ _ rfl
    (by intro z hz; simp at hz; rcases hz with rfl|rfl|rfl <;> unfold wireBound total count <;> omega) outer]
  apply congrArg PMF.pure
  let st := ld ([8,9,10] : List (Fin 42)) [key,d,w]
  have he : st 10 = w := by simp [st,ld,updApp]
  obtain ⟨hk',hs⟩ := load_run a c st ((congrArg List.length he).trans hw)
  change (load a c).run st 8 = key at hk'
  change (load a c).run st 9 = raw a c d w at hs
  simp only [program,run_seq,GaloisHornerTape.program,run_putW]
  conv_lhs => rw [← hl]
  apply GaloisHornerTape.fold_run
  · simpa only [Function.update_of_ne (by decide : (8 : Fin 42) ≠ 41)] using hk'
  · simp only [Function.update_of_ne (by decide : (9 : Fin 42) ≠ 41)]
    exact hs.trans hf.symm
  · simp
  · exact hb

theorem cost (a c : ℕ) : (machine 128 a c).cost ≤ GGMHM.KM*(48000*(total a c+1))^2 := by
  apply (cost_parseM_le [8,9,10] (shape ..).1 _ _).trans
  apply Nat.mul_le_mul_left; apply Nat.pow_le_pow_left
  simp [program,load,GaloisHornerTape.program,GaloisHornerTape.round,GaloisMultiplyTape.program,
    GaloisMultiplyTape.step,GaloisMultiplyTape.advance,pcount,pcount_putW,pcount_rep,
    pcount_mvL,mask,Prog.nop,wireBound,DHM.pcount_emitW,padding,suffix,len64,total,count]; omega

end Foundations.GaloisByteTape
