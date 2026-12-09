import Definitions.Def_Foundations_FSTripleNormalize
import Definitions.Def_Foundations_FSFinalPort

/-! # Total native candidate parser for the ROM guest and online verifier
The guest emits a message or statement paired with a two-field proof. The tape
checks the complete byte string after nested decoding. It returns three framed
fields on success and an empty word on every malformed input, including suffixes.
The same parser serves fixed-coin signature replay and online soundness. -/
namespace Foundations.FSGuestCandidate
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib Turing MultiTapeTM GlueP ElGamalM GGMHM ROM
def emit : Option (Word × Word × Word) → Word
  | none => []
  | some (y,t,z) => encodeTuple [y,t,z]
def input (y t z : Word) := encodeTuple [y,encodeTuple [t,z]]
theorem canonical (w : Word) :
    let y := unframe w
    let pf := unframe (dropFrame w)
    let t := unframe pf
    let z := unframe (dropFrame pf)
    FiatShamirROMSound.candidate w=if input y t z=w then some (y,t,z) else none := by
  intro y pf t z
  by_cases ok : input y t z=w
  · rw [if_pos ok,←ok]
    simp [input,FiatShamirROMSound.candidate,EtM.decodeArgs_pair]
  · rw [if_neg ok]
    cases a : FiatShamirROMSound.candidate w with
    | none => rfl
    | some xyz =>
      obtain ⟨yy,tt,zz⟩ := xyz
      unfold FiatShamirROMSound.candidate at a
      cases h : decodeArgs 2 w with
      | none => simp [h] at a
      | some ys =>
        obtain ⟨len,out⟩ := EtM.decodeArgs_some h
        obtain ⟨y',π,rfl⟩ := List.length_eq_two.mp len
        cases g : decodeArgs 2 π with
        | none => simp [h,g] at a
        | some ts =>
          obtain ⟨len',inner⟩ := EtM.decodeArgs_some g
          obtain ⟨t',z',rfl⟩ := List.length_eq_two.mp len'
          exact False.elim (ok (by simp [y,pf,t,z,←out,←inner,input,encodeTuple_cons,encodeTuple_nil]))
def room (n : ℕ) := 8*(n+1)
def code (n : ℕ) : Prog 42 :=
  .prim (.copy 1 0) ⨾ rdN 2 0 39 (n+1) ⨾ rdN 3 0 39 (n+1) ⨾
    rdN 4 3 39 (n+1) ⨾ rdN 5 3 39 (n+1) ⨾
    .prim (.copy 9 2) ⨾ .prim (.copy 10 4) ⨾ .prim (.copy 11 5) ⨾
    frmL 6 n [4,5] ⨾ frmL 7 (room n) [2,6] ⨾ .prim (.eq 7 1 8) ⨾
    .ifBit 8 (frmL 41 n [9,10,11]) (Prog.nop 41)
theorem flags (n : ℕ) : (code n).LoopFree ∧ (code n).CoinFree := by
  have rd (i j : Fin 42) := cf_rdN i j 39 (n+1)
  have fr (i : Fin 42) k (xs : List (Fin 42)) := cf_frmL i k xs
  simp only [CoinFree] at *
  simp [code,LoopFree,coinFreeB,lf_rdN,lf_frmL,rd,fr,Prog.nop]
noncomputable def machine (n : ℕ) := boundedM (code n) n
theorem law (n : ℕ) (w : Word) (fit : w.length≤n) :
    (machine n).run w=PMF.pure (emit (FiatShamirROMSound.candidate w)) := by
  rw [machine,run_boundedM _ (flags n).1 (flags n).2,List.take_of_length_le (by omega : w.length≤n+1),canonical]
  have h0 := HashSignS.length_dropFrame_le w
  have h1 := FSTripleNormalize.head_le w
  have h2 := FSTripleNormalize.head_le (dropFrame w)
  have h3 := HashSignS.length_dropFrame_le (unframe (dropFrame w))
  have h4 := FSTripleNormalize.head_le (unframe (dropFrame w))
  have h5 := FSTripleNormalize.head_le (dropFrame (unframe (dropFrame w)))
  simp only [code,run_seq,run_prim]
  rw [HashSignS.run_rdN_gen (o:=2) (x:=0) (d:=39) (by decide) (by decide) (by decide) _ _ rfl (by change w.length<n+1;omega)]
  rw [HashSignS.run_rdN_gen (o:=3) (x:=0) (d:=39) (by decide) (by decide) (by decide) _ _ rfl (by change (dropFrame w).length<n+1;omega)]
  rw [HashSignS.run_rdN_gen (o:=4) (x:=3) (d:=39) (by decide) (by decide) (by decide) _ _ rfl (by change (unframe (dropFrame w)).length<n+1;omega)]
  rw [HashSignS.run_rdN_gen (o:=5) (x:=3) (d:=39) (by decide) (by decide) (by decide) _ _ rfl (by change (dropFrame (unframe (dropFrame w))).length<n+1;omega)]
  rw [run_frmL_full 6 n [4,5] _ (by decide) (by decide) (by intro i hi;simp at hi;rcases hi with rfl|rfl <;> simp [inputStore,Prim.apply,Function.update_apply] <;> omega)]
  rw [run_frmL_full 7 (room n) [2,6] _ (by decide) (by decide) (by intro i hi;simp at hi;rcases hi with rfl|rfl <;> simp [room,clrL,inputStore,Prim.apply,Function.update_apply,encodeTuple_cons,encodeTuple_nil] <;> omega)]
  simp only [run_ifBit,Prim.apply,Function.update_self]
  simp (config:={decide:=true}) only [clrL,Function.update_apply,inputStore,Prim.apply,↓reduceIte,List.nil_append,List.map_cons,List.map_nil]
  split
  · rw [run_frmL_full 41 n [9,10,11] _ (by decide) (by decide) (by intro i hi;simp at hi;rcases hi with rfl|rfl|rfl <;> simp [clrL,inputStore,Function.update_apply,Prim.apply] <;> omega)]
    rename_i e
    simp_all [input,emit,clrL,hd]
  · rename_i e
    simp_all [input,emit,clrL,hd,run_nop]
theorem cost (n : ℕ) : (machine n).cost≤(KM+6*3^42*65*241)*(200*(n+1))^2 := by
  apply (cost_boundedM_le _ (flags n).1 _).trans
  apply Nat.mul_le_mul_left;apply Nat.pow_le_pow_left
  simp [code,room,pcount,pcount_rdN,pcount_frmL,Prog.nop];omega
end Foundations.FSGuestCandidate
