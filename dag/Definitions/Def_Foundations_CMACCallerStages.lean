import Definitions.Def_Foundations_CMACStandardMachine

/-! # Route the caller's CMAC key through zero-block encryption and final-block encoding -/
namespace Foundations.CMACCallerStages
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib Turing
open GlueP ElGamalM GGMHM CMACDoubling CMACDynamicMask
open CMACKeyedInput (size_code)

def entry (b : W) (n B : ℕ) : Prog 42 :=
  putW 4 b ⨾ putW 5 (List.replicate n false) ⨾ .prim (.copy 6 2) ⨾
    frmL 7 B [4,6,5] ⨾ frmL 41 (8*B+8) [7,3,2]

theorem entry_flags (b : W) (n B : ℕ) : (entry b n B).LoopFree ∧ (entry b n B).CoinFree :=
  ⟨⟨loopFree_putW ..,loopFree_putW ..,trivial,lf_frmL ..,lf_frmL ..⟩,
    SchnorrM.SchnorrImpl.cf_seq (coinFree_putW ..) (SchnorrM.SchnorrImpl.cf_seq (coinFree_putW ..)
      (SchnorrM.SchnorrImpl.cf_seq rfl (SchnorrM.SchnorrImpl.cf_seq (cf_frmL ..) (cf_frmL ..))))⟩

theorem entry_run (a b k q : W) (n B : ℕ) (hb : b.length ≤ B) (hk : k.length ≤ B) (hq : q.length ≤ B) (hn : n ≤ B) :
    (entry b n B).run (ld [1,2,3] [a,k,q]) 41 =
      encodeTuple [encodeTuple [b,k,List.replicate n false],q,k] := by
  simp only [entry,run_seq,run_putW,run_prim,Prim.apply]
  rw [run_frmL_full 7 B [4,6,5] _ (by decide) (by decide) (by
    intro i hi;simp at hi;rcases hi with rfl|rfl|rfl <;> simp [ld,updApp] <;> omega)]
  rw [run_frmL 41 (8*B+8) [7,3,2] _ (by decide) (by decide) (by
    intro i hi;simp at hi;rcases hi with rfl|rfl|rfl <;> simp [ld,updApp,clrL,GGM.length_encodeTuple'] <;> omega)]
  simp [ld,updApp,clrL]

def pack (pw : W) (B : ℕ) : Prog 42 := putW 8 pw ⨾ frmL 41 B [8,9,6]

theorem pack_flags (pw : W) (B : ℕ) : (pack pw B).LoopFree ∧ (pack pw B).CoinFree :=
  ⟨⟨loopFree_putW ..,lf_frmL ..⟩,SchnorrM.SchnorrImpl.cf_seq (coinFree_putW ..)
    (cf_frmL ..)⟩

theorem pack_law (pw : W) (B : ℕ) (s : Store 42) (a : pw.length ≤ B) (b : (s 9).length ≤ B)
    (c : (s 6).length ≤ B) (z : s 41=[]) : (pack pw B).run s 41=encodeTuple [pw,s 9,s 6] := by
  simp only [pack,run_seq,run_putW]
  rw [run_frmL 41 B [8,9,6] _ (by decide) (by decide) (by
    intro i hi;simp at hi;rcases hi with rfl|rfl|rfl <;> simp [*])]
  simp [z]

def post (r pw : W) (n T B : ℕ) : Prog 42 :=
  step r 7 1 ⨾ step r 1 2 ⨾ .prim (.copy 3 4) ⨾ scan n 0 T ⨾ pack pw B

theorem flags (r pw : W) (n T B : ℕ) : (post r pw n T B).LoopFree ∧ (post r pw n T B).CoinFree :=
  ⟨⟨(CMACDoubling.flags ..).1,(CMACDoubling.flags ..).1,trivial,(scan_flags ..).1,(pack_flags ..).1⟩,
    SchnorrM.SchnorrImpl.cf_seq (CMACDoubling.flags ..).2 (SchnorrM.SchnorrImpl.cf_seq (CMACDoubling.flags ..).2
      (SchnorrM.SchnorrImpl.cf_seq rfl (SchnorrM.SchnorrImpl.cf_seq (scan_flags ..).2 (pack_flags ..).2)))⟩

theorem output (r pw k x q : W) (n T B : ℕ) (hn : 0<n) (hx : x.length=n) (hq : q.length ≤ T)
    (ha : pw.length ≤ B) (hk : k.length ≤ B) (big : T+n ≤ B) :
    (post r pw n T B).run (ld [7,4,9] [x,q,k]) 41 =
      encodeTuple [pw,k,CMACRawTape.code n (keys r x) q] := by
  let s : Store 42 := ld [7,4,9] [x,q,k]
  let u := (step r 7 1).run s
  let v := (step r 1 2).run u
  obtain ⟨e1,g1⟩ := step_law r 7 1 (by decide) (by decide) (by decide) s
  obtain ⟨e2,g2⟩ := step_law r 1 2 (by decide) (by decide) (by decide) u
  have u1 : u 1=double r x := by simpa [u,s,ld,updApp] using e1
  have v1 : v 1=double r x := (g2 1 (by decide) (by decide)).trans u1
  have v2 : v 2=double r (double r x) := e2.trans (congrArg _ u1)
  have keep (j : Fin 42) (h1 : j≠1) (h2 : j≠2) (h0 : j≠40) : v j=s j :=
    (g2 j h2 h0).trans (g1 j h1 h0)
  have v4 : v 4=q := (keep 4 (by decide) (by decide) (by decide)).trans (by simp [s,ld,updApp])
  have v6 : v 6=[] := (keep 6 (by decide) (by decide) (by decide)).trans (by simp [s,ld,updApp])
  have vz : v 41=[] := (keep 41 (by decide) (by decide) (by decide)).trans (by simp [s,ld,updApp])
  let t := Function.update v 3 []
  let o := (final n q.length).run t
  have non : x≠[] := by intro he;subst x;simp at hx;omega
  have l1 := (width r x non).trans hx
  have non' : double r x ≠ [] := by intro he;rw [he] at l1;simp at l1;omega
  have l2 := (width r (double r x) non').trans l1
  have word : o 6=CMACRawTape.code n (keys r x) q := by
    have keyEq : (fun b => if b=true then t 1 else t 2) = keys r x := by
      funext b;cases b <;> simp [t,v1,v2,keys]
    rw [←keyEq];apply final_law _ hn t q <;> simp [t,v4,v6,v1,v2,l1,l2]
  have vk : v 9=k := (keep 9 (by decide) (by decide) (by decide)).trans (by simp [s,ld,updApp])
  have ok : o 9=k := by
    unfold o final
    split <;> simp [run_seq,run_prim,run_mvL (by decide : (6:Fin 42)≠4),Prim.apply,run_zerosL,t,vk]
  have oz : o 41=[] := by
    unfold o final
    split <;> simp [run_seq,run_prim,run_mvL (by decide : (6:Fin 42)≠4),Prim.apply,run_zerosL,t,vz]
  change (pack pw B).run ((scan n 0 T).run (Function.update v 3 (v 4))) 41=_
  rw [v4,scan_law _ _ _ _ _ hq,Nat.zero_add]
  change (pack pw B).run o 41=_
  rw [pack_law _ _ _ ha (ok ▸ hk) (word ▸ (size_code _ _ hn _ q hq).trans big) oz,word,ok]

end Foundations.CMACCallerStages
