import Definitions.Def_Foundations_SigChallengeIDExtraction
import Definitions.Def_Foundations_Cascade_RedLookup

/-! # Native extraction of the response attached to a verifier session

The native program receives a session index, the serialized verifier table
and the submitted response. Its output on enabled attempt rows is the exact
two-field primitive forgery encoding. Closed rows, probe rows and invalid
indices produce the empty word. Every row counts toward the input size.
-/
namespace Foundations.SigChallengeIDCaptureTape
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib Turing
open GGM GGMHM GlueP Cascade.RedLookup
abbrev W := List Bool
abbrev Row := Option (W × Bool)

def rows : ℕ → List Row → VTable
  | _, [] => []
  | k, none :: xs => rows (k+1) xs
  | k, some (c,b) :: xs => (unary k,b,c) :: rows (k+1) xs

theorem rows_len (k : ℕ) (xs : List Row) : (rows k xs).length≤xs.length := by
  induction xs generalizing k with
  | nil => rfl
  | cons e xs ih => cases e with
    | none => exact (ih _).trans (Nat.le_succ _)
    | some z => exact Nat.succ_le_succ (ih _)

private theorem lower (k : ℕ) (xs : List Row) (e : W × Bool × W) (he : e ∈ rows k xs) : k≤e.1.length := by
  induction xs generalizing k with
  | nil => cases he
  | cons a xs ih =>
    cases a with
    | none => exact (Nat.le_succ _).trans (ih _ he)
    | some z =>
      rcases List.mem_cons.mp he with rfl|h
      · simp [unary]
      · exact (Nat.le_succ _).trans (ih _ h)

private theorem before (xs : List Row) (k : ℕ) : lookV (rows (k+1) xs) (unary k)=none := by
  unfold lookV
  have he : (rows (k+1) xs).find? (fun e => decide (e.1=unary k))=none := by
    apply List.find?_eq_none.mpr
    intro e he
    have h := lower _ _ _ he
    simp only [decide_eq_true_eq]
    intro eq
    rw [eq] at h; simp [unary] at h
  rw [he];rfl

theorem indexed (xs : List Row) (k i : ℕ) : lookV (rows k xs) (unary (k+i)) =
    (xs.getD i none).map (fun r => (r.2,r.1)) := by
  induction xs generalizing i k with
  | nil => simp [rows,lookV,List.getD_eq_getElem?_getD]
  | cons e xs ih =>
    cases i with
    | zero =>
      cases e with
      | none => simpa [rows] using before xs k
      | some z => simp [rows,lookV,List.getD_eq_getElem?_getD]
    | succ i =>
      have ne : unary k ≠ unary (k+(i+1)) := by
        intro h; have := congrArg List.length h; simp [unary] at this
      have add : k+(i+1)=(k+1)+i := by omega
      cases e with
      | none => simpa [rows,add,List.getD_eq_getElem?_getD] using ih (k+1) i
      | some z =>
        simp only [rows,lookV,List.find?_cons,beq_iff_eq,ne,ite_false]
        simpa [lookV,add,List.getD_eq_getElem?_getD] using ih (k+1) i

def emit (B : ℕ) : Prog 42 := .ifBit 19 (frmL 41 B [20,24]) (.prim (.clear 41))
def program (B t : ℕ) := scanL B t ⨾ emit B
noncomputable def machine (B t N : ℕ) := parseM [10,12,24] (program B t) (N+1) N
theorem flags (B t : ℕ) : (program B t).LoopFree ∧ (program B t).CoinFree :=
  ⟨⟨lf_scanL ..,lf_frmL ..,trivial⟩,EtMR.cf_seq2 (cf_scanL ..) (Bool.and_eq_true_iff.mpr ⟨cf_frmL ..,rfl⟩)⟩

def answer (r : Row) (z : W) : W := match r with
  | some (c,true) => encodeTuple [c,z]
  | _ => []

theorem run (B t N : ℕ) (s : ID.GameState) (i : ℕ) (z : W) (ht : s.verifiers.length≤t)
    (he : ∀ e ∈ rows 0 s.verifiers, EntOK B e) (hz : z.length≤B)
    (hN : (encodeTuple [unary i,tableWord (rows 0 s.verifiers),z]).length≤N) :
    (machine B t N).run (encodeTuple [unary i,tableWord (rows 0 s.verifiers),z]) =
      PMF.pure (answer (s.verifiers.getD i none) z) := by
  let tab := rows 0 s.verifiers
  let S := ld ([10,12,24] : List (Fin 42)) [unary i,tableWord tab,z]
  have hw := hN
  simp [encodeTuple_cons,encodeTuple_nil] at hw
  rw [machine,run_parseM _ (by unfold Reserved;decide) _ (flags ..).1 (flags ..).2 _ _ _ rfl
    (by intro x hx; simp at hx; rcases hx with rfl|rfl|rfl <;> omega) hN]
  change PMF.pure ((program B t).run S 41) = _
  rw [program,run_seq,run_scanL B t tab S ((rows_len ..).trans ht) rfl rfl rfl rfl rfl rfl rfl he]
  have lookup := scanEff_lookup tab S (by rfl)
  have ix : lookV tab (S 10)=(s.verifiers.getD i none).map (fun r => (r.2,r.1)) := by
    rw [show S 10=unary i from rfl]
    simpa only [Nat.zero_add] using indexed s.verifiers 0 i
  have len := lookV_len B tab (S 10) he
  rw [ix] at lookup len
  have keep (j : Fin 42) (a : j=24 ∨ j=41) : scanEff S tab j=S j := by
    rcases a with rfl|rfl <;> apply scanEff_other <;> decide
  have z24 : scanEff S tab 24=z := keep 24 (Or.inl rfl)
  have z41 : scanEff S tab 41=[] := keep 41 (Or.inr rfl)
  rw [emit,run_ifBit]
  cases h : s.verifiers.getD i none with
  | none =>
    rw [h] at lookup
    simp only [Option.map_none,Prod.mk.injEq] at lookup
    simp [lookup.2.1,show S 19=[] from rfl,hd,answer,run_prim,Prim.apply]
  | some p =>
    rcases p with ⟨c,b⟩
    rw [h] at lookup len
    simp only [Option.map_some,Prod.mk.injEq] at lookup
    cases b
    · simp [lookup.2.1,hd,answer,run_prim,Prim.apply]
    · simp only [lookup.2.1,hd,List.headD_cons,ite_true,answer]
      rw [run_frmL _ _ _ _ (by decide) (by decide) (by
        intro a ha; simp at ha; rcases ha with rfl|rfl
        · change c.length<B+1 at len;rw [lookup.2.2];omega
        · simpa [z24] using hz)]
      simp [lookup.2.2,z24,z41,clrL]

theorem cost (B t N : ℕ) : (machine B t N).cost ≤ KM *
    (N+3*(8*(N+1)+2)+(t*(32*B+25)+1+(2*(5*B+2)+3))+2)^2 := by
  apply (cost_parseM_le _ (flags B t).1 _ _).trans
  simp [program,emit,pcount,pcount_scanL,pcount_frmL]

def rowBound (T n : ℕ) := 2*(T+n)+6
def packetBound (T n : ℕ) := 2*(T+T*(2*rowBound T n+1)+T)+3

theorem rows_fit (n k T : ℕ) (xs : List Row) (ht : k+xs.length≤T)
    (width : ∀ c b, some (c,b) ∈ xs → c.length≤n) :
    ∀ e ∈ rows k xs, EntOK (rowBound T n) e := by
  induction xs generalizing k with
  | nil => simp [rows]
  | cons a xs ih =>
    have tail := ih (k+1) (by simp at ht; omega) (fun c b h => width c b (List.mem_cons_of_mem _ h))
    cases a with
    | none => exact tail
    | some r =>
      rcases r with ⟨c,b⟩
      intro e he
      rcases List.mem_cons.mp he with rfl|h
      · have hc := width c b (by simp)
        simp [EntOK,encE,encodeTuple_cons,encodeTuple_nil,unary,rowBound]
        omega
      · exact tail e h

theorem run_pending (T n : ℕ) (s : ID.GameState) (i : ℕ) (z : W) (hi : i≤T)
    (ht : s.verifiers.length≤T) (hz : z.length≤T)
    (width : ∀ c b, some (c,b) ∈ s.verifiers → c.length≤n) :
    let B := rowBound T n
    let N := packetBound T n
    let req := encodeTuple [unary i,z]
    (machine B T N).run (encodeTuple [unary i,tableWord (rows 0 s.verifiers),z]) =
      PMF.pure ((SigChallengeIDExtraction.pending req s).elim [] (fun p => encodeTuple [p.1,p.2])) := by
  intro B N req
  have fit := rows_fit n 0 T s.verifiers (by simpa using ht) width
  have bound := length_tableWord B (rows 0 s.verifiers) fit
  have size := (rows_len 0 s.verifiers).trans ht
  have tab := bound.trans (Nat.mul_le_mul_right _ size)
  rw [run B T N s i z ht fit (by dsimp [B,rowBound];omega) (by
    simp [encodeTuple_cons,encodeTuple_nil,unary]
    dsimp [N,packetBound]; dsimp [B] at tab; omega)]
  have ix : ID.decodeIndex (unary i)=some i := by simp [ID.decodeIndex,unary]
  have parse : decodeArgs 2 req=some [unary i,z] := CPACipher.decodeArgs_encodeTuple [unary i,z]
  simp only [SigChallengeIDExtraction.pending,parse,bind,Option.bind_some,ix]
  cases h : s.verifiers.getD i none with
  | none => rfl
  | some v => rcases v with ⟨c,b⟩; cases b <;> rfl

end Foundations.SigChallengeIDCaptureTape
