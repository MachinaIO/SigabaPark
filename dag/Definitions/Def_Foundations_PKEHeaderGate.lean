import Definitions.Def_Foundations_PKEHeaderRoom

/-! Decode the persistent public key and replay indices, then determine whether
the current query is eligible for forwarding. Encryption honors both the
clock cap and the single-challenge restriction. -/
namespace Foundations.PKE.HeaderGate
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Turing ElGamalM EtMR
open HeaderDriver HeaderReplay
open AuthenticatedHeader (Log)

def readP (N : ℕ) : Prog 42 :=
  .prim (.copy 14 2) ⨾ rdN 6 14 16 (N+1) ⨾ rdN 7 14 16 (N+1) ⨾ rdN 8 14 16 (N+1) ⨾ .prim (.tail 6)

def loaded (s : Store 42) (pk : Word) (L : Log) :=
  Function.update (Function.update (Function.update (Function.update s 6 (pairLog L)) 7 (cipherLog L)) 8 pk) 14 []

theorem read_law (N : ℕ) (pk : Word) (L : Log) (s : Store 42)
    (h2 : s 2=stateWord (pk,L)) (h6 : s 6=[]) (h7 : s 7=[]) (h8 : s 8=[]) (h16 : s 16=[])
    (hN : (stateWord (pk,L)).length≤N) : (readP N).run s=loaded s pk L := by
  let a := false::pairLog L
  let b := cipherLog L
  have he : stateWord (pk,L)=MultiTapeTM.frame a ++ (MultiTapeTM.frame b ++ (MultiTapeTM.frame pk ++ [])) := rfl
  rw [he] at hN
  simp only [List.length_append,length_frame,List.length_nil] at hN
  simp only [readP,run_seq,run_prim,Prim.apply]
  rw [run_rdN (o:=6) (x:=14) (d:=16) (by decide) (by decide) (by decide) a
    (MultiTapeTM.frame b++(MultiTapeTM.frame pk++[])) _ _ (by simp [h2,he]) (by simpa using h16) (by omega),
    run_rdN (o:=7) (x:=14) (d:=16) (by decide) (by decide) (by decide) b (MultiTapeTM.frame pk++[]) _ _
      (by simp) (by simpa using h16) (by omega),
    run_rdN (o:=8) (x:=14) (d:=16) (by decide) (by decide) (by decide) pk [] _ _
      (by simp) (by simpa using h16) (by omega)]
  funext i
  by_cases h : i=6 <;> by_cases j : i=7 <;> by_cases g : i=8 <;> by_cases l : i=14 <;>
    simp_all [loaded,a,b]

def admitP (p : Params) (D Q : ℕ) (enc : Bool) :=
  HeaderAdmission.scan (if enc then HeaderAdmission.boundedEnc p Q D else HeaderAdmission.decPatterns Q D)

noncomputable def queryOK (p : Params) (D : ℕ) (enc : Bool) (w : Word) :=
  if enc then (HeaderRelay.admit p D w).isSome else (HeaderRelay.decFields D w).isSome

theorem admit_law (p : Params) (D Q : ℕ) (enc : Bool) (s : Store 42)
    (hQ : (s 0).length≤Q) (h21 : s 21=[]) (h22 : s 22=[]) :
    (admitP p D Q enc).run s = Function.update s 22 (if queryOK p D enc (s 0) then [true] else []) := by
  rw [admitP,HeaderAdmission.scan_law _ s h21 h22]
  cases enc <;> simp [queryOK,HeaderAdmission.bounded_law p Q D _ hQ,HeaderAdmission.dec_law Q D _ hQ]

def limit (enc single : Bool) (T : ℕ) := if enc && single then min 1 T else T

theorem limit_law (enc single : Bool) (T : ℕ) (L : Log) :
    L.length < limit enc single T ↔ L.length<T ∧ ¬(enc ∧ single ∧ L≠[]) := by
  cases enc <;> cases single <;> cases L <;> simp [limit] <;> omega

theorem read_flags (N : ℕ) : (readP N).LoopFree ∧ (readP N).CoinFree :=
  ⟨⟨trivial,lf_rdN ..,lf_rdN ..,lf_rdN ..,trivial⟩,cf_seq2 rfl
    (cf_seq2 (cf_rdN ..) (cf_seq2 (cf_rdN ..) (cf_seq2 (cf_rdN ..) rfl)))⟩

end Foundations.PKE.HeaderGate
