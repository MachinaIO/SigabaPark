import Definitions.Def_Foundations_Impl_GenericThresholdDec_KeyLoop
import Definitions.Def_Foundations_HashSign_SProgs

/-! # Canonical output of an arbitrary two-output key generator

The primitive decoder maps every malformed output to the empty key pair.
After reading two candidate frames, this program checks their entire re-encoding
against the original tape, including any trailing input.
-/
namespace Foundations.GenericThresholdSig.NormalizeKey
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Turing ElGamalM GGMHM GlueP HashSignS
open GenericThresholdDec.KeyLoop (readKey)

def wire (k : Key) := encodeTuple [k.1,k.2]

theorem read_wire (k : Key) : readKey (wire k) = k := by
  have h := decodeTuple_encodeTuple [k.1,k.2]
  change decodeTuple 2 (wire k) = [k.1,k.2] at h
  simp [readKey,h]

def readP (B : ℕ) : Prog 42 :=
  .prim (.copy 1 0) ⨾ rdN 4 1 39 B ⨾ rdN 5 1 39 B

def finishP (B : ℕ) : Prog 42 := frmL 11 B [4,5] ⨾ .prim (.eq 0 11 12) ⨾
  .ifBit 12 (.prim (.copy 41 0)) (putW 41 (wire ([],[])))

def prog (B : ℕ) := readP B ⨾ finishP B

theorem lf (B : ℕ) : (prog B).LoopFree :=
  ⟨⟨trivial,lf_rdN ..,lf_rdN ..⟩,lf_frmL ..,trivial,trivial,loopFree_putW ..⟩

theorem cf (B : ℕ) : (prog B).CoinFree := by
  have a := cf_rdN (4 : Fin 42) 1 39 B
  have b := cf_rdN (5 : Fin 42) 1 39 B
  have c := cf_frmL 11 B [4,5]
  have d := coinFree_putW (41 : Fin 42) (wire ([],[]))
  simp only [Prog.CoinFree] at *
  simp [prog,readP,finishP,Prog.coinFreeB, *]

theorem finish (B : ℕ) (s : Store 42) (ha : (s 4).length ≤ B) (hb : (s 5).length ≤ B)
    (he : s 11 = []) : run (finishP B) s 41 =
      if s 0 = wire (s 4,s 5) then s 0 else wire ([],[]) := by
  rw [finishP,run_seq,run_frmL_full 11 B [4,5] s (by decide) (by decide) (by
    intro i hi; simp at hi; rcases hi with rfl | rfl <;> assumption)]
  by_cases h : s 0 = encodeTuple [s 4,s 5] <;> simp [h,run_seq,run_prim,Prim.apply,run_ifBit,hd,Function.update_apply,clrL,he,wire,run_putW]
  all_goals simp [Function.update_apply, h]

theorem run_prog (B : ℕ) (x : Word) (hx : x.length < B) :
    run (prog B) (inputStore 0 x) 41 = wire (readKey x) := by
  let s := inputStore (0 : Fin 42) x
  let a := Function.update s (1 : Fin 42) x
  let b := run (rdN 4 1 39 B) a
  let c := run (rdN 5 1 39 B) b
  have h (i : Fin 42) (h1 : i ≠ 1) (h4 : i ≠ 4) (h5 : i ≠ 5) (h39 : i ≠ 39) :
      c i = s i := by
    rw [show c i = b i from run_rdN_other h5 h1 h39 _ _]
    dsimp only [b]
    rw [
      run_rdN_other h4 h1 h39]; simp [a,h1]
  have h4 : c 4 = b 4 := run_rdN_other (by decide) (by decide) (by decide) _ _
  have h5 : b 5 = [] := by dsimp only [b]; rw [run_rdN_other (by decide) (by decide) (by decide)]; simp [a,s,inputStore]
  have h0 : c 0 = x := by rw [h _ (by decide) (by decide) (by decide) (by decide)]; simp [s,inputStore]
  have h11 : c 11 = [] := by rw [h _ (by decide) (by decide) (by decide) (by decide)]; simp [s,inputStore]
  have lb : (c 4).length ≤ B := by
    rw [h4]; simpa [b,a,s,inputStore] using len_rdN_o (o:=4) (x:=1) (d:=39) (by decide) (by decide) (by decide) B a
  have lc : (c 5).length ≤ B := by
    simpa [h5] using len_rdN_o (o:=5) (x:=1) (d:=39) (by decide) (by decide) (by decide) B b
  have hc : run (readP B) s = c := by simp [readP,run_seq,run_prim,Prim.apply,c,b,a,s,inputStore]
  change run (prog B) s 41 = _
  rw [prog,run_seq,hc,finish B c lb lc h11,h0]
  by_cases hv : ∃ k : Key, x = wire k
  · obtain ⟨⟨pk,sk⟩,hk⟩ := hv
    have he : x = encodeTuple [pk,sk] := hk
    have hl : pk.length < B ∧ sk.length < B := by rw [he] at hx; simp [GGM.length_encodeTuple'] at hx; omega
    have hb : b = Function.update (Function.update a 4 pk) 1 (encodeTuple [sk]) := by
      dsimp only [b]
      rw [run_rdN (by decide) (by decide) (by decide) pk (encodeTuple [sk]) B a
        (by simp [a,he,encodeTuple_cons]) (by simp [a,s,inputStore]) hl.1]
      simp [a,s,inputStore]
    have hc' : c = Function.update (Function.update b 5 sk) 1 [] := by
      dsimp only [c]
      rw [run_rdN (by decide) (by decide) (by decide) sk [] B b
        (by simp [hb,encodeTuple_single]) (by simp [hb,a,s,inputStore]) hl.2]
      simp [h5]
    simp [hc',hb,hk,read_wire]
  · have hn : x ≠ wire (c 4,c 5) := fun e => hv ⟨_,e⟩
    rw [if_neg hn]
    have hraw : ¬∃ ws : List Word, ws.length = 2 ∧ encodeTuple ws = x := by
      rintro ⟨ws,hl,he⟩
      obtain ⟨a,b,rfl⟩ := List.length_eq_two.mp hl
      exact hv ⟨(a,b),he.symm⟩
    simp [readKey,decodeTuple,hraw]

noncomputable def machine (B : ℕ) := boundedM (prog (B+1)) B

theorem run_machine (B : ℕ) (x : Word) (hx : x.length ≤ B) :
    (machine B).run x = PMF.pure (wire (readKey x)) := by
  rw [machine,run_boundedM _ (lf _) (cf _),List.take_of_length_le (by omega),run_prog _ _ (by omega)]

theorem cost_machine (B : ℕ) : (machine B).cost ≤
    (KM + 6*3^42*65*241) * (100*(B+1))^2 := by
  apply (cost_boundedM_le _ (lf _) B).trans
  apply Nat.mul_le_mul_left
  apply Nat.pow_le_pow_left
  simp [prog,readP,finishP,pcount,pcount_rdN,pcount_frmL,pcount_putW,wire,GGM.length_encodeTuple']
  omega

end Foundations.GenericThresholdSig.NormalizeKey
