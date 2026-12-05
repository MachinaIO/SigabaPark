import Definitions.Def_Foundations_LamportGuard
import Definitions.Def_Foundations_Lamport_Reduction
import SigabaNeoStd.Machines.Inline.ProgRoutine

/-!
# Lamport's signing oracle as an inline tape routine

The scanner consumes a copy of the query to test its length. For a first
well-formed query it parses the simulation state, saves the state with the used
flag set, computes the guarded signature, and returns both values. A malformed
query or a state with the used flag already set returns the unchanged state.
-/

namespace Foundations.LamportTapeHandler

open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib
open Foundations.Lamport Foundations.LamportR Foundations.GlueP Foundations.GGMHM
open Foundations.LamportGuard

/-- Execute the body exactly when tape 9 initially contains a word of length v. -/
def exactLen (P : Prog 42) : ℕ → Prog 42
  | 0 => .ifBlank 9 P (Prog.nop 9)
  | v+1 => .ifBlank 9 (Prog.nop 9) (.prim (.tail 9) ⨾ exactLen P v)

theorem run_exactLen (P : Prog 42) (v : ℕ) (s : Store 42) :
    run (exactLen P v) s =
      if (s 9).length = v then run P (Function.update s 9 [])
      else Function.update s 9 ((s 9).drop v) := by
  induction v generalizing s with
  | zero =>
    by_cases h : s 9 = []
    · simp only [exactLen, run_ifBlank, h, ite_true, List.length_nil]
      rw [← h, Function.update_eq_self]
    · simp [exactLen, run_ifBlank, h, Function.update_eq_self]
  | succ v ih =>
    cases h : s 9 with
    | nil =>
      simp [exactLen, run_ifBlank, h]
    | cons b bs =>
      simp [exactLen, run_ifBlank, h, run_prim, Prim.apply, ih, Function.update_idem]

def wipe : List (Fin 42) → Prog 42
  | [] => Prog.nop 0
  | a :: as => .prim (.clear a) ⨾ wipe as

theorem run_wipe (is : List (Fin 42)) (s : Store 42) (j : Fin 42) :
    run (wipe is) s j = if j ∈ is then [] else s j := by
  induction is generalizing s with
  | nil => simp [wipe]
  | cons a as ih =>
    simp only [wipe, run_seq, ih, run_prim, Prim.apply]
    by_cases h : j = a <;> by_cases h' : j ∈ as <;> simp [h,h']

def scratch : List (Fin 42) := (List.finRange 42).filter (fun i => 2 < i.val)

theorem clean (s : Store 42) :
    run (wipe scratch) s = Inline.layout (m := 39) (s 0) (s 1) (s 2) := by
  funext j
  rw [run_wipe]
  simp only [scratch,List.mem_filter,List.mem_finRange,true_and,decide_eq_true_eq,Inline.layout]
  split_ifs <;> first | rfl | congr 1; apply Fin.ext; omega | omega

abbrev fields : List (Fin 42) := [21,23,22,14]

def mark (B : ℕ) : Prog 42 :=
  .prim (.copy 11 23) ⨾ .prim (.copy 1 22) ⨾ putW 14 [true] ⨾ frmL 25 B fields

def serve (p : Params) (B : ℕ) : Prog 42 :=
  mark B ⨾ .prim (.copy 2 0) ⨾ simP p.len p.msgLen ⨾ .prim (.copy 1 8) ⨾ .prim (.copy 2 25)

def readState (B : ℕ) : Prog 42 := .prim (.copy 3 2) ⨾ rdL 3 39 B fields

def respond (p : Params) (B : ℕ) : Prog 42 :=
  readState B ⨾ .ifBit 14 (Prog.nop 8) (serve p B)

def signing (p : Params) : Prog 42 :=
  .prim (.copy 9 0) ⨾ exactLen (respond p (stLen p + 1)) p.msgLen ⨾ wipe scratch

def words (s : St) : List (List Bool) :=
  [s.1, unary s.2.1, encodeTuple s.2.2.1, [s.2.2.2]]

theorem component_le (ws : List (List Bool)) (x : List Bool) (hx : x ∈ ws) :
    x.length ≤ (encodeTuple ws).length := by
  induction ws with
  | nil => simp at hx
  | cons y ys ih =>
    rw [encodeTuple_cons, List.length_append, length_frame]
    rcases List.mem_cons.mp hx with rfl | hx
    · omega
    · have := ih hx; omega

def parsed (s : St) (b : List Bool) : Store 42 :=
  updApp (Inline.layout (m := 39) b [] (encSt s)) fields (words s)

theorem parsed_run (p : Params) (s : St) (hs : InvSt p s) (b : List Bool) :
    run (readState (stLen p+1)) (Inline.layout (m := 39) b [] (encSt s)) = parsed s b := by
  let u := Inline.layout (m := 39) b [] (encSt s)
  have hu : (encodeTuple (words s)).length ≤ stLen p := length_encSt_le p s hs
  simp only [readState, run_seq, run_prim, Prim.apply]
  rw [run_rdL (by decide : (3 : Fin 42) ≠ 39) _ fields (words s) [] _ rfl (by decide) (by decide)
    (fun x hx => Nat.lt_succ_of_le ((component_le _ x hx).trans hu))
    (by simp [words,encSt,unary]) (by simp [Inline.layout])]
  rw [updApp_update _ fields _ _ (by decide), Function.update_idem]
  change Function.update (parsed s b) 3 [] = _
  have h : parsed s b 3 = [] := by simp [parsed,fields,words,updApp,Inline.layout]
  rw [← h, Function.update_eq_self]

def marked (s : St) (b : List Bool) : Store 42 :=
  let u := parsed s b
  let v := Function.update (Function.update (Function.update u 11 (unary s.2.1)) 1
    (encodeTuple s.2.2.1)) 14 [true]
  Function.update (clrL v fields) 25 (encSt (s.1,s.2.1,s.2.2.1,true))

theorem mark_run (p : Params) (s : St) (hs : InvSt p s) (b : List Bool) :
    run (mark (stLen p+1)) (parsed s b) = marked s b := by
  let t := (s.1,s.2.1,s.2.2.1,true)
  have ht : InvSt p t := ⟨hs.adv,hs.pos,hs.keys,hs.words⟩
  have hw : ∀ x ∈ words t, x.length ≤ stLen p + 1 := fun x hx =>
    ((component_le _ x hx).trans (length_encSt_le p t ht)).trans (Nat.le_succ _)
  simp only [mark, run_seq, run_prim, Prim.apply, run_putW]
  rw [run_frmL_full _ _ _ _ (by decide) (by decide)]
  · simp [marked,parsed,words,fields,updApp,clrL,encSt,Inline.layout,unary]
  · intro a ha
    simp only [fields,List.mem_cons,List.not_mem_nil,or_false] at ha
    rcases ha with rfl | rfl | rfl | rfl
    all_goals simp [parsed,fields,words,updApp,Inline.layout]
    all_goals exact hw _ (by simp [words,t])

theorem serve_fields (p : Params) (s : St) (hs : InvSt p s) (b : List Bool)
    (hb : b.length = p.msgLen) :
    let u := run (serve p (stLen p+1)) (parsed s b)
    u 0 = b ∧ u 1 = simAns s.2.1 s.2.2.1 b ∧ u 2 = encSt (s.1,s.2.1,s.2.2.1,true) := by
  let w := Function.update (marked s b) (2 : Fin 42) b
  have h0 : marked s b 0 = b := by simp [marked,parsed,fields,words,updApp,clrL,Inline.layout]
  have h1 : w 1 = encodeTuple s.2.2.1 := by simp [w,marked,clrL]
  have h2 : w 2 = b := by simp [w]
  have h11 : w 11 = unary s.2.1 := by simp [w,marked,clrL]
  have h8 : w 8 = [] := by simp [w,marked,parsed,fields,words,updApp,clrL,Inline.layout]
  have hlen : s.2.2.1.length = 2*b.length := hb ▸ hs.keys
  have h := sim_run p.len s.2.1 s.2.2.1 b w hlen hs.words h1 h2 h11 h8
  have eq0 := sim_other p.len s.2.2.1 b w hlen hs.words h1 h2 0 (by decide)
  have eq25 := sim_other p.len s.2.2.1 b w hlen hs.words h1 h2 25 (by decide)
  rw [hb] at h eq0 eq25
  dsimp only
  simp only [serve,run_seq,mark_run p s hs b,run_prim,Prim.apply,h0]
  change Function.update (Function.update (run _ w) 1 _) 2 _ 0 = _ ∧ _
  simp only [Function.update_self, Function.update_of_ne (by decide : (0 : Fin 42) ≠ 2),
    Function.update_of_ne (by decide : (0 : Fin 42) ≠ 1),
    Function.update_of_ne (by decide : (1 : Fin 42) ≠ 2),
    Function.update_of_ne (by decide : (25 : Fin 42) ≠ 1)]
  change run _ w 0 = _ ∧ run _ w 8 = _ ∧ run _ w 25 = _
  rw [h,eq0,eq25]
  simp [w,h0,marked,parsed,clrL,updApp,fields,words,Inline.layout]

theorem sign_law (p : Params) (s : St) (hs : InvSt p s) (b : List Bool) :
    let ok := decide (b.length = p.msgLen ∧ s.2.2.2 = false)
    run (signing p) (Inline.layout (m := 39) b [] (encSt s)) =
      Inline.layout b (if ok then simAns s.2.1 s.2.2.1 b else [])
        (if ok then encSt (s.1,s.2.1,s.2.2.1,true) else encSt s) := by
  let u := Inline.layout (m := 39) b [] (encSt s)
  have hu0 : u 0 = b := rfl
  have hu9 : u 9 = [] := rfl
  dsimp only
  change run (signing p) u = _
  simp only [signing,run_seq,run_prim,Prim.apply,hu0,run_exactLen,Function.update_self,clean]
  by_cases hl : b.length = p.msgLen
  · simp only [hl,ite_true,Function.update_idem]
    rw [← hu9, Function.update_eq_self]
    rw [respond, run_seq, parsed_run p s hs b,run_ifBit]
    have h14 : parsed s b 14 = [s.2.2.2] := by simp [parsed,fields,words,updApp,Inline.layout]
    cases hflag : s.2.2.2 with
    | false =>
      have h := serve_fields p s hs b hl
      simp [h14,hflag,hd,h.1,h.2.1,h.2.2]
    | true =>
      simp [hflag,hd,parsed,fields,words,updApp,Inline.layout,hu9]
  · simp [hl,u,Inline.layout]

def fetch (B : ℕ) : Prog 42 :=
  .ifBlank 0 (readState B ⨾ .prim (.copy 1 21) ⨾ wipe scratch) (Prog.nop 0)

def channel (p : Params) (o : Fin 2) : Prog 42 :=
  if o = 1 then fetch (stLen p+1) else signing p

theorem fetch_law (p : Params) (s : St) (hs : InvSt p s) (b : List Bool) :
    run (fetch (stLen p+1)) (Inline.layout (m := 39) b [] (encSt s)) =
      Inline.layout b (if b = [] then s.1 else []) (encSt s) := by
  by_cases hb : b = []
  · simp only [fetch,run_ifBlank,show Inline.layout (m := 39) b [] (encSt s) 0 = b from rfl,
      hb,ite_true,run_seq,parsed_run p s hs [],run_prim,Prim.apply,clean]
    simp [parsed,fields,words,updApp,Inline.layout]
  · simp [fetch,run_ifBlank,hb,Inline.layout]

theorem lf_exact {P : Prog 42} (h : P.LoopFree) : ∀ v, (exactLen P v).LoopFree
  | 0 => ⟨h,trivial⟩
  | v+1 => ⟨trivial,trivial,lf_exact h v⟩

theorem cf_exact {P : Prog 42} (h : P.CoinFree) : ∀ v, (exactLen P v).CoinFree
  | 0 => by simpa [exactLen,Prog.CoinFree,Prog.coinFreeB,Prog.nop] using h
  | v+1 => by simpa [exactLen,Prog.CoinFree,Prog.coinFreeB,Prog.nop] using cf_exact h v

theorem count_exact (P : Prog 42) : ∀ v, pcount (exactLen P v) = pcount P + 2 + 3*v
  | 0 => by simp [exactLen,pcount,Prog.nop]
  | v+1 => by simp only [exactLen,pcount,Prog.nop,count_exact P v]; omega

theorem lf_wipe : ∀ as, (wipe as).LoopFree
  | [] => trivial
  | _::as => ⟨trivial,lf_wipe as⟩

theorem cf_wipe : ∀ as, (wipe as).CoinFree
  | [] => rfl
  | _::as => by simpa [wipe,Prog.CoinFree,Prog.coinFreeB] using cf_wipe as

theorem count_wipe : ∀ as, pcount (wipe as) = as.length + 1
  | [] => rfl
  | a::as => by simp [wipe,pcount,count_wipe as]; omega

theorem lf_channel (p : Params) (o : Fin 2) : (channel p o).LoopFree := by
  have hr : (readState (stLen p+1)).LoopFree := ⟨trivial,lf_rdL ..⟩
  have hm : (mark (stLen p+1)).LoopFree := ⟨trivial,trivial,loopFree_putW ..,lf_frmL ..⟩
  have hs : (serve p (stLen p+1)).LoopFree := ⟨hm,trivial,sim_lf ..,trivial,trivial⟩
  unfold channel
  split
  · exact ⟨⟨hr,trivial,lf_wipe _⟩,trivial⟩
  · exact ⟨trivial,lf_exact (P := respond p _) ⟨hr,trivial,hs⟩ _,lf_wipe _⟩

theorem cf_channel (p : Params) (o : Fin 2) : (channel p o).CoinFree := by
  let B := stLen p+1
  have hr := cf_rdL (3 : Fin 42) 39 B fields
  have hm := cf_frmL (25 : Fin 42) B fields
  have ht := coinFree_putW (14 : Fin 42) [true]
  have hs := sim_cf p.len p.msgLen
  have hw := cf_wipe scratch
  have he : (respond p B).CoinFree := by
    simp only [Prog.CoinFree] at *
    simp [respond,serve,mark,readState,Prog.coinFreeB,Prog.nop,hr,hm,ht,hs]
  have hl := cf_exact he p.msgLen
  simp only [Prog.CoinFree] at *
  change (if o = 1 then fetch B else signing p).coinFreeB = true
  split <;> simp [fetch,signing,readState,Prog.nop,Prog.coinFreeB,hr,hw,hl,B] at *

/-- Uniform instruction budget. The last two summands pay for scanning and guarding the keys. -/
def budget (p : Params) : ℕ :=
  100*(stLen p+1+p.msgLen+1) + p.msgLen*(6*(2*p.len+1)+6) + p.msgLen*(4*p.msgLen+10) + 100

theorem count_channel (p : Params) (o : Fin 2) : pcount (channel p o) ≤ budget p := by
  have hs := sim_count p.len p.msgLen
  have hc : scratch.length = 39 := by decide
  unfold channel
  split <;> simp only [fetch,signing,readState,respond,serve,mark,pcount,Prog.nop,count_exact,
    pcount_rdL,pcount_frmL,pcount_putW,count_wipe,hc,fields,List.length_cons,List.length_nil,budget] <;> omega

/-- Both channels use forty-two tapes, independent of the signature parameters. -/
noncomputable def kit (p : Params) : HandlerKit p where
  m := 39
  H o := Routine.ofProg (channel p o) 0
  q₀ := budget p * (2*(stLen p+budget p)+5)
  q₁ := 2*budget p
  runs o b s hs := by
    let u := Inline.layout (m := 39) b [] (encSt s)
    let L := stLen p + b.length
    have hlen := length_encSt_le p s hs
    have hmax : maxLen u ≤ L := by
      apply Finset.sup_le
      intro i _
      simp only [u,Inline.layout]
      split_ifs <;> simp [L] <;> omega
    have hr := Routine.runs_ofProg (channel p o) (ElGamalM.wf_of_lf _ (lf_channel p o)) L u hmax
    rw [law_eq_run_of_coinFree _ (cf_channel p o)] at hr
    have law : PMF.pure (run (channel p o) u) =
        (jointO p (o,b) s).map (fun r => Inline.layout b r.1 (encSt r.2)) := by
      by_cases ho : o = 1
      · simp only [channel,ho,ite_true]
        rw [show run (fetch _) u = _ from fetch_law p s hs b]
        by_cases hb : b = [] <;> simp [jointO,ho,hb]
      · simp only [channel,ho,ite_false,jointO,show (o,b).1 = o from rfl,
          show (o,b).2 = b from rfl,isMsg_sigParams]
        rw [show run (signing p) u = _ from sign_law p s hs b]
        by_cases hb : b.length = p.msgLen ∧ s.2.2.2 = false <;> simp [hb,ho]
    rw [law] at hr
    have hcost := timeBound_le_pcount _ (lf_channel p o) L
    have hc := count_channel p o
    apply Routine.RunsIn.mono (show (Routine.ofProg (channel p o) 0).RunsIn
      ((channel p o).timeBound L) _ _ from (Routine.runs_iff_runsIn _ _ _).1 hr)
    calc _ ≤ _ := hcost
         _ ≤ budget p * (2 * (L + budget p) + 5) := by gcongr
         _ = _ := by dsimp [L]; ring

theorem kit_states (p : Params) (o : Fin 2) : ((kit p).H o).states ≤ 60 * budget p := by
  change (Routine.ofProg (channel p o) 0).states ≤ _
  rw [Routine.states_ofProg,card_state]
  exact (DHM.size_le_of_loopFree (lf_channel p o)).trans (Nat.mul_le_mul_left _ (count_channel p o))

/-- Exact public input size, including the two levels of framing for the message-length set. -/
theorem advLen_eq (p : Params) : advLen p =
    2*(2*p.secBits + 4*p.msgLen + 4) + 2*(2*p.msgLen*(2*p.len+1)) + 2 := by
  let ys := List.replicate (2*p.msgLen) (List.replicate p.len false)
  have h := Glue.length_encodeTuple_eq ys p.len (by
    intro y hy
    rw [(List.mem_replicate.mp hy).2]
    simp)
  rw [advLen,advInput,PRFMAC.length_two]
  change 2 * (Signature.paramsWord (sigParams p)).length + 2 * (encodeTuple ys).length + 2 = _
  rw [h,Signature.paramsWord,PRFMAC.length_two]
  simp [sigParams,encFinset,unary,ys,encodeTuple_single]; ring

theorem stLen_poly (p : Params) :
    stLen p ≤ 100*(p.secBits+p.msgLen+p.len+1)^2 := by
  rw [stLen,advLen_eq]
  generalize p.secBits = x
  generalize p.msgLen = y
  generalize p.len = z
  nlinarith only [Nat.zero_le (x*y),Nat.zero_le (x*z),Nat.zero_le (y*z),Nat.zero_le (x^2),
    Nat.zero_le (y^2),Nat.zero_le (z^2)]

theorem budget_poly (p : Params) :
    budget p ≤ 11000*(p.secBits+p.msgLen+p.len+1)^2 := by
  have h := stLen_poly p
  unfold budget
  generalize p.secBits = x at *
  generalize p.msgLen = y at *
  generalize p.len = z at *
  nlinarith only [h,Nat.zero_le (x*y),Nat.zero_le (x*z),Nat.zero_le (y*z),Nat.zero_le (x^2),
    Nat.zero_le (y^2),Nat.zero_le (z^2)]

theorem uniform_bounds (p : Params) :
    let X := p.secBits+p.msgLen+p.len+1
    (kit p).q₀ ≤ 244255000*X^4 ∧ (kit p).q₁ ≤ 22000*X^2 ∧
      ∀ o, ((kit p).H o).states ≤ 660000*X^2 := by
  let X := p.secBits+p.msgLen+p.len+1
  have hb : budget p ≤ 11000*X^2 := budget_poly p
  have hs : stLen p ≤ 100*X^2 := stLen_poly p
  have hx : 1 ≤ X^2 := Nat.one_le_pow _ _ (Nat.succ_pos _)
  refine ⟨?_,?_,?_⟩
  · change budget p * (2*(stLen p+budget p)+5) ≤ 244255000*X^4
    calc _ ≤ (11000*X^2)*(2*(100*X^2+11000*X^2)+5*X^2) := by
           gcongr; omega
         _ = _ := by ring
  · change 2 * budget p ≤ 22000*X^2
    omega
  · intro o
    exact (kit_states p o).trans (by change 60*budget p ≤ 660000*X^2; omega)

end Foundations.LamportTapeHandler
