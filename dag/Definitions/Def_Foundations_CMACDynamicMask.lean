import Definitions.Def_Foundations_CMACDoubling

/-! # Data-dependent CMAC query translation with derived subkeys
Inputs are the two mask words and the raw message. The length scan selects
the final block and the mask without putting either secret in program code. -/
namespace Foundations.CMACDynamicMask
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib Turing
open GlueP ElGamalM GGMHM
open CMACDoubling (W)
open CMACRawTape (full)

def prefixLen (n i : ℕ) := if full n i then i-n else i-i%n

def final (n i : ℕ) : Prog 42 :=
  mvL 6 4 (prefixLen n i) ⨾
    (if full n i then .prim (.carry OTP.xorOp 4 1)
     else .prim (.snoc 4 true) ⨾ zerosL 4 (EncodedPRFPadTape.zeros n i) ⨾ .prim (.carry OTP.xorOp 4 2)) ⨾
    mvL 6 4 n

theorem final_flags (n i : ℕ) : (final n i).LoopFree ∧ (final n i).CoinFree := by
  have hb : (if full n i then (Prog.prim (.carry OTP.xorOp 4 1) : Prog 42)
     else .prim (.snoc 4 true) ⨾ zerosL 4 (EncodedPRFPadTape.zeros n i) ⨾ .prim (.carry OTP.xorOp 4 2)).LoopFree ∧
    (if full n i then (Prog.prim (.carry OTP.xorOp 4 1) : Prog 42)
     else .prim (.snoc 4 true) ⨾ zerosL 4 (EncodedPRFPadTape.zeros n i) ⨾ .prim (.carry OTP.xorOp 4 2)).CoinFree := by
    split
    · exact ⟨trivial,rfl⟩
    · exact ⟨⟨trivial,lf_zerosL ..,trivial⟩,SchnorrM.SchnorrImpl.cf_seq rfl (SchnorrM.SchnorrImpl.cf_seq (cf_zerosL ..) rfl)⟩
  exact ⟨⟨lf_mvL ..,hb.1,lf_mvL ..⟩,SchnorrM.SchnorrImpl.cf_seq (cf_mvL ..) (SchnorrM.SchnorrImpl.cf_seq hb.2 (cf_mvL ..))⟩

theorem final_law (n : ℕ) (hn : 0<n) (s : Store 42) (q : W) (hq : s 4=q) (hz : s 6=[])
    (h1 : (s 1).length=n) (h2 : (s 2).length=n) :
    (final n q.length).run s 6=CMACRawTape.code n (fun b => if b then s 1 else s 2) q := by
  let d := prefixLen n q.length
  let u := q.take d
  let v := q.drop d
  have eq : u++v=q := List.take_append_drop ..
  have fold (a b : W) : (carryOp OTP.xorOp a b).2=OTP.xorWord a b := rfl
  have hmod := Nat.mod_lt q.length hn
  by_cases hf : full n q.length=true
  · have cond : q.length≠0 ∧ q.length%n=0 := by simpa [full] using hf
    have ge : n≤q.length := by by_contra! lt; rw [Nat.mod_eq_of_lt lt] at cond;omega
    have vl : v.length=n := by simp [v,d,prefixLen,hf];omega
    have last := FinalBlockMaskTape.mask_last (s 1) u v (vl.trans h1.symm)
    rw [eq] at last
    rw [CMACRawTape.code,if_pos hf]
    change _ = FinalBlockMaskTape.code (s 1) q
    rw [last]
    simp [final,hf,run_prim,run_mvL (by decide : (6:Fin 42) ≠ 4),Prim.apply,hq,hz,fold,u,v,d,
      List.take_of_length_le (show (OTP.xorWord v (s 1)).length ≤ n by simpa [vl])]
  · have hf' : full n q.length=false := Bool.eq_false_iff.mpr hf
    have vl : v.length=q.length%n := by
      simp [v,d,prefixLen,hf];have := Nat.mod_le q.length n;omega
    let tail := v ++ true :: List.replicate (EncodedPRFPadTape.zeros n q.length) false
    have tl : tail.length=n := by simp [tail,vl,EncodedPRFPadTape.zeros];omega
    have padded : u++tail=EncodedPRF.pad n q := by
      rw [CMACRawBridge.pad_eq n hn];simp [tail,←List.append_assoc,eq]
    have last := FinalBlockMaskTape.mask_last (s 2) u tail (tl.trans h2.symm)
    rw [padded] at last
    rw [CMACRawTape.code,if_neg hf]
    change _ = FinalBlockMaskTape.code (s 2) (EncodedPRF.pad n q)
    rw [last]
    simp only [final,if_neg hf,run_seq,run_mvL (by decide : (6:Fin 42) ≠ 4),run_prim,Prim.apply,run_zerosL]
    simp [hq,hz,fold,u,v,d,tail,List.append_assoc] at *
    simp_all [OTP.xorWord]

def scan (n : ℕ) : ℕ → ℕ → Prog 42
  | i,0 => final n i
  | i,f+1 => .ifBlank 3 (final n i) (.prim (.tail 3) ⨾ scan n (i+1) f)

theorem scan_flags (n i f : ℕ) : (scan n i f).LoopFree ∧ (scan n i f).CoinFree := by
  induction f generalizing i with
  | zero => exact final_flags ..
  | succ f ih =>
    refine ⟨⟨(final_flags ..).1,trivial,(ih (i+1)).1⟩,?_⟩
    simpa only [scan,Prog.CoinFree,Prog.coinFreeB,Bool.true_and,Bool.and_eq_true] using
      And.intro (final_flags n i).2 (ih (i+1)).2

theorem scan_law (n i f : ℕ) (s : Store 42) (x : W) (hx : x.length ≤ f) :
    (scan n i f).run (Function.update s 3 x) = (final n (i+x.length)).run (Function.update s 3 []) := by
  induction f generalizing i x with
  | zero => obtain rfl : x=[] := List.length_eq_zero_iff.mp (by omega);simp [scan]
  | succ f ih =>
    rw [scan,run_ifBlank]
    cases x with
    | nil => simp
    | cons a x =>
      simp only [Function.update_self,List.cons_ne_nil,↓reduceIte,run_seq,run_prim,Prim.apply,
        List.tail_cons,Function.update_idem]
      rw [ih _ _ (by simpa using hx)]
      simp [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]

end Foundations.CMACDynamicMask
