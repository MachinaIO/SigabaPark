import Definitions.Def_Foundations_FeistelFixedHybrid
import Definitions.Def_Foundations_ROMKDFHashHandler

namespace Foundations.FeistelCacheWire
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib Turing ElGamalM GGMHM GlueP NonceSealTape

def tag (j : Fin 3) : W := [decide (j=0),decide (j=1)]
def code (n : ℕ) : (Fin 3 × BitString n) ↪ W where
  toFun z := tag z.1++PRF.funWord z.2
  inj' := by
    rintro ⟨i,x⟩ ⟨j,y⟩ h
    have e : i=j := by fin_cases i <;> fin_cases j <;> simp_all [tag]
    subst j
    have hw : PRF.funWord x=PRF.funWord y := List.append_cancel_left h
    exact Prod.ext rfl (by simpa only [PRF.wordFun_funWord] using congrArg (PRF.wordFun n) hw)

private theorem xor_nil (q : W) : OTP.xorWord q []=q := by induction q <;> simp_all

theorem normalize (n : ℕ) (q : W) : OTP.xorWord (List.replicate n false) q=PRF.funWord (PRF.wordFun n q) := by
  induction n generalizing q with
  | zero => simp [PRF.funWord]
  | succ n ih =>
    cases q with
    | nil => simp [xor_nil,PRF.funWord,PRF.wordFun,List.replicate_succ]
    | cons a q => simp [List.replicate_succ,PRF.funWord,List.ofFn_succ,PRF.wordFun]
                  rw [ih]; congr 1

def wire (j : Fin 3) (n B : ℕ) : Prog 42 :=
  putW 3 (List.replicate n false) ⨾ .prim (.carry OTP.xorOp 3 2) ⨾
  putW 4 (tag j) ⨾ mvL 4 3 n ⨾ frmL 41 B [4,1]

def save (B : ℕ) : Prog 42 := frmL 3 B [1] ⨾ frmL 41 B [2,3]

theorem wire_flags (j : Fin 3) (n B : ℕ) : (wire j n B).LoopFree ∧ (wire j n B).CoinFree := by
  refine ⟨⟨loopFree_putW ..,trivial,loopFree_putW ..,lf_mvL ..,lf_frmL ..⟩,?_⟩
  have a := coinFree_putW (3 : Fin 42) (List.replicate n false)
  have b := coinFree_putW (4 : Fin 42) (tag j)
  have c := cf_mvL (4 : Fin 42) 3 n
  have d := cf_frmL (41 : Fin 42) B [4,1]
  simp only [CoinFree] at *;simp [wire,coinFreeB, a,b,c,d]

noncomputable def prep (j : Fin 3) (n N : ℕ) := parseM [1,2] (wire j n (width N)) (width N) (width N)
noncomputable def pass (N : ℕ) := parseM [1,2] (save (width N)) (width N) (width N)

theorem prepare (j : Fin 3) (n N : ℕ) (q st : W) (hn : n≤N) (hq : q.length≤N) (hs : st.length≤N) :
    (prep j n N).run (encodeTuple [st,q])=PMF.pure (encodeTuple [code n (j,PRF.wordFun n q),st]) := by
  rw [prep,run_parseM _ (by unfold Reserved;decide) _ (wire_flags ..).1 (wire_flags ..).2 _ _ _ rfl
    (by intro z hz; simp at hz; rcases hz with rfl|rfl <;> simp [width] <;> omega)
    (by simp [GGM.length_encodeTuple',width];omega)]
  congr 1
  change run (wire j n (width N)) _ 41=_
  simp only [wire,run_seq,run_putW,run_prim,Prim.apply,run_mvL (by decide : (4:Fin 42)≠3)]
  rw [run_frmL_full 41 (width N) [4,1] _ (by decide) (by decide) (by
    intro i hi;simp at hi;rcases hi with rfl|rfl <;> simp [ld,updApp,Prim.apply,Function.update_apply,tag,width,length_carryOp] <;> omega)]
  simp [clrL,ld,updApp,Prim.apply,Function.update_apply,OTP.xorWord]
  apply congrArg (fun w => encodeTuple [tag j++w,st])
  change (OTP.xorWord (List.replicate n false) q).take n=_
  rw [normalize,List.take_of_length_le (PRF.funWord_length _).le]

theorem preserve (N : ℕ) (q st : W) (hq : q.length≤N) (hs : st.length≤N) :
    (pass N).run (encodeTuple [st,q])=PMF.pure (encodeTuple [q,encodeTuple [st]]) := by
  have cf : (save (width N)).CoinFree := EtMR.cf_seq2 (cf_frmL ..) (cf_frmL ..)
  rw [pass,run_parseM _ (by unfold Reserved;decide) _ (show (save (width N)).LoopFree from ⟨lf_frmL ..,lf_frmL ..⟩) cf _ _ _ rfl
    (by intro z hz; simp at hz; rcases hz with rfl|rfl <;> simp [width] <;> omega)
    (by simp [GGM.length_encodeTuple',width];omega)]
  congr 1
  simp only [save,run_seq]
  rw [run_frmL_full 3 (width N) [1] _ (by decide) (by decide) (by intro i hi;simp at hi;subst i;simp [ld,updApp,Function.update_apply,width];omega)]
  rw [run_frmL_full 41 (width N) [2,3] _ (by decide) (by decide) (by
    intro i hi;simp at hi;rcases hi with rfl|rfl <;> simp [clrL,ld,updApp,Function.update_apply,GGM.length_encodeTuple',width] <;> omega)]
  simp [ld,updApp,clrL,Function.update_apply]
end Foundations.FeistelCacheWire
