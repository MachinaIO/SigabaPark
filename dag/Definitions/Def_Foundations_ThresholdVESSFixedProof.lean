import Definitions.Def_Foundations_ThresholdVESSHashVerifier
import Definitions.Def_Foundations_ThresholdVESSNormalizeTranscript
import Definitions.Def_Foundations_ThresholdVESSNormalizeEnvelope

/-! The shape test reconstructs the unique fixed-width candidate from the
decoded fields and compares its serialization with the entire input word. -/
namespace Foundations.ThresholdVESSFixedProof
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib Turing GlueP Yao.PrepWriter
open ThresholdVESSProgrammedProof (reply)
def fill (xs : Word) (n : ℕ) := List.ofFn fun j : Fin n => xs[j.val]?.getD false
def fixed (r : Fin 40) : ℕ → Writer
  | 0 => lit []
  | n+1 => cat (fixed r n) (test r n (lit [true]) (lit [false]))
theorem fixed_value (r : Fin 40) (n : ℕ) (e : Env) : (fixed r n).value e=fill (e r) n := by
  induction n with
  | zero => simp [fixed,lit,fill]
  | succ n ih =>
    simp only [fixed,cat,ih,fill,List.ofFn_succ',Fin.val_castSucc,Fin.val_last,test,lit]
    simp [SigabaNeo.Tape.hd]
    split <;> simp_all
@[simp] theorem fill_len (xs : Word) (k : ℕ) : (fill xs k).length=k := by simp [fill]
theorem fill_self (xs : Word) : fill xs xs.length=xs := by simp [fill,List.ofFn_getElem]
noncomputable def salt (proof : Word) := (decodeTuple 2 proof).getD 0 []
noncomputable def raw (proof : Word) := (decodeTuple 2 proof).getD 1 []
noncomputable def field (proof : Word) (i : ℕ) := (decodeTuple 4 (raw proof)).getD i []
def pack (n A S U V : ℕ) (x a s u v : Word) :=
  reply (fill x n) (encodeTuple [fill a A,fill s S,fill u U,fill v V])
noncomputable def canonical (n A S U V : ℕ) (proof : Word) :=
  pack n A S U V (salt proof) (field proof 0) (field proof 1) (field proof 2) (field proof 3)

theorem shape (n A S U V : ℕ) (proof : Word) : proof=canonical n A S U V proof ↔
    ∃ x a s u v : Word, x.length=n ∧ [a,s,u,v].map List.length=[A,S,U,V] ∧ proof=reply x (encodeTuple [a,s,u,v]) := by
  constructor
  · intro eq
    exact ⟨_,_,_,_,_,fill_len _ _,by simp only [List.map_cons,List.map_nil,fill_len],eq⟩
  · rintro ⟨x,a,s,u,v,hx,hs,rfl⟩
    obtain ⟨rfl,rfl,rfl,rfl⟩ : a.length=A ∧ s.length=S ∧ u.length=U ∧ v.length=V := by simpa using hs
    subst n
    have de : decodeTuple 2 (reply x (encodeTuple [a,s,u,v]))=[x,encodeTuple [a,s,u,v]] := decodeTuple_encodeTuple [x,_]
    have dr : decodeTuple 4 (encodeTuple [a,s,u,v])=[a,s,u,v] := decodeTuple_encodeTuple [a,s,u,v]
    simp [canonical,pack,salt,raw,field,de,dr,fill_self]

theorem compare (L : ℕ) (a b : Word) (ha : a.length≤L) (hb : b.length≤L) :
    (CurveAnswer.eqStage L).M.run (encodeTuple [a,b])=PMF.pure [decide (a=b)] := by
  rw [CurveAnswer.eqStage,run_parseM [1,2] (by unfold Reserved;decide) (.prim (.eq 1 2 41)) trivial (by rfl) _ _ [a,b] rfl
    (by simp_all;omega) (by simp [encodeTuple_cons,encodeTuple_nil];omega)]
  simp [run_prim,Prim.apply,ld,updApp]
end Foundations.ThresholdVESSFixedProof
