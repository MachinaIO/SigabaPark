import Definitions.Def_Foundations_ROMKDFCacheWrite
import Definitions.Def_Foundations_NMAC_FreshMachine

/-! # Branching on validity and an actual KDF cache hit
The first program scans the tagged table, preserving the original input and budget.
The reply program uses a fresh sample only on a valid miss. Every active submission
prepends its raw word to the public log, independently of which reply branch was taken. -/
namespace Foundations.ROMKDF.CacheReply
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib Turing GlueP ElGamalM GGMHM GGM ROM
open CacheEncoding CacheWrite
namespace Front
abbrev dataS := NMAC.FreshTable.dataS
abbrev front := NMAC.FreshTable.front
end Front

def emit (B : ℕ) (f : Bool) (r : Fin 42) : Prog 42 :=
  .prim (.copy 26 r) ⨾ setCache B f ⨾ finish B

def choose (B : ℕ) : Prog 42 := .ifBlank 3
  (.ifBlank 18 (emit B true 38) (emit B false 20)) (emit B false 30)

def after (B : ℕ) := Prog.ifBlank 25 (frmL (41 : Fin 42) B [30,40]) (choose B)

def body (h : ROM.Params) (N L : ℕ) : Prog 42 :=
  let B := room h N L
  Front.front B ⨾ .prim (.copy 3 10) ⨾ dropL 3 h.maxInput ⨾
    scanL (entryCap h) N ⨾ after B

def result (h : ROM.Params) (N : ℕ) (q v : Word) (s : State) :=
  if s.publicLog.length<N then
    if q.length≤h.maxInput then
      match s.table.lookup q with
      | some y => encodeTuple [y,enc N (record true s q)]
      | none => encodeTuple [v,enc N (program (record true s q) q v)]
    else encodeTuple [[],enc N (record true s q)]
  else encodeTuple [[],enc N s]

theorem law_result (h : ROM.Params) (N : ℕ) (q : Word) (s : State) :
    (uniformWord h.outLen).map (fun v => result h N q v s) =
      (BoundedHost.hash h N q s).map (fun z => encodeTuple [z.1,enc N z.2]) := by
  unfold result BoundedHost.hash
  by_cases active : s.publicLog.length < N
  · simp only [active,if_true]
    by_cases valid : q.length ≤ h.maxInput
    · cases hit : s.table.lookup q with
      | none => rw [hash_fresh _ _ _ _ valid hit,PMF.map_comp]; simp [valid,Function.comp_def]
      | some y => rw [hash_hit _ _ _ _ _ valid hit,PMF.pure_map]; simp [valid]; exact PMF.map_const _ _
    · simp [ROM.hash,valid,PMF.pure_map]; exact PMF.map_const _ _
  · simp [active,PMF.pure_map]; exact PMF.map_const _ _

/-- Registers used by the emitter are independent of the lookup scan's scratch registers. -/
def Ready (s : Store 42) (q c l rem : Word) :=
  s 10=q ∧ s 11=c ∧ s 24=l ∧ s 25=rem ∧
  s 5=[] ∧ s 7=[] ∧ s 31=[] ∧ s 32=[] ∧ s 33=[] ∧ s 41=[]

theorem run_emit (h : ROM.Params) (N L : ℕ) (f : Bool) (r : Fin 42) (s : Store 42)
    (q c l rem y : Word) (ready : Ready s q c l rem) (out : s r=y)
    (hq : q.length≤L+1) (hy : y.length≤h.outLen)
    (holds : (encodeTuple [c,l,rem]).length≤storeCap h N L) :
    run (emit (room h N L) f r) s 41 =
      encodeTuple [y,nextWord (cacheWord f q y c) q l rem] := by
  let B := room h N L
  obtain ⟨h10,h11,h24,h25,h5,h7,h31,h32,h33,h41⟩ := ready
  rw [PRFMAC.length_three] at holds
  have hE : (encE (q,false,y)).length ≤ B := by simp [encE,PRFMAC.length_three,B,room]; omega
  have hC : (cacheWord f q y c).length ≤ B := by
    cases f <;> simp [cacheWord,encE,PRFMAC.length_three,B,room] <;> omega
  have hN : (nextWord (cacheWord f q y c) q l rem).length≤B := by
    cases f <;> simp [nextWord,cacheWord,encE,PRFMAC.length_three,B,room] <;> omega
  let t := Prim.apply (.copy (26 : Fin 42) r) s
  have reg (i : Fin 42) (hn : i ≠ 26) : t i=s i := by simp [t,Prim.apply,hn]
  have t26 : t 26=y := by simp [t,Prim.apply,out]
  have wr := run_set B f t ((reg 5 (by decide)).trans h5) ((reg 7 (by decide)).trans h7)
    ((reg 31 (by decide)).trans h31) (by rw [reg 10 (by decide),h10]; dsimp [B,room];omega)
    (by rw [t26]; dsimp [B,room];omega) (by dsimp [B,room];omega)
    (by rw [reg 11 (by decide),h11];dsimp [B,room];omega)
    (by rwa [reg 10 (by decide),h10,t26])
  let u := run (setCache B f) t
  have u31 : u 31=cacheWord f q y c := by simpa [u,reg 10 (by decide),reg 11 (by decide),t26,h10,h11] using wr.1
  have u10 : u 10=q := (wr.2 10 (by decide)).trans ((reg 10 (by decide)).trans h10)
  have u24 : u 24=l := (wr.2 24 (by decide)).trans ((reg 24 (by decide)).trans h24)
  have u25 : u 25=rem := (wr.2 25 (by decide)).trans ((reg 25 (by decide)).trans h25)
  have u26 : u 26=y := (wr.2 26 (by decide)).trans t26
  change run (finish B) u 41 = _
  rw [run_finish B u ((wr.2 32 (by decide)).trans ((reg 32 (by decide)).trans h32))
    ((wr.2 33 (by decide)).trans ((reg 33 (by decide)).trans h33))
    ((wr.2 41 (by decide)).trans ((reg 41 (by decide)).trans h41))]
  all_goals simp only [u10,u24,u25,u26,u31]
  all_goals first | rfl | exact hC | exact hN | (simp [B,room]; omega)

end Foundations.ROMKDF.CacheReply
