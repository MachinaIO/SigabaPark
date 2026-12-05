import Definitions.Def_Foundations_Yao_QueryGuardMachine
import Definitions.Def_Foundations_Impl_Yao_AuthHyb

/-! Validate the entire adversarial output before reading a token. A malformed
tuple makes every candidate the empty word, including for zero-bit keys. -/
namespace Foundations.Yao.AuthRedToken
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Garbling QueryGrammar QueryGuardMachine GGMHM ElGamalM Turing

abbrev W := List Bool
def reader : ℕ → Prog 42
  | 0 => bit false
  | n+1 => .ifBit 0 ((bit true ⨾ any) ⨾ reader n) (bit false)

theorem one (n : ℕ) : Good (reader n) (fun w => ∃ a : W, a.length ≤ n ∧ w = MultiTapeTM.frame a) := by
  induction n with
  | zero =>
    apply equivLang (read_bit false)
    simp [MultiTapeTM.frame]
  | succ n ih =>
    intro s r
    rw [reader,run_ifBit]
    by_cases hh : hd (s 0) = true
    · rw [if_pos hh,QueryGrammar.seq (QueryGrammar.seq (read_bit true) read_any) ih]
      constructor
      · rintro ⟨hs,_,⟨_,_,⟨_,_,rfl,⟨b,rfl⟩,rfl⟩,⟨a,ha,rfl⟩,rfl⟩,he⟩
        exact ⟨hs,_,⟨b::a,by simp [ha],rfl⟩,he⟩
      · rintro ⟨hs,_,⟨a,ha,rfl⟩,he⟩
        cases a with
        | nil => simp [he,MultiTapeTM.frame,hd] at hh
        | cons b a =>
          exact ⟨hs,_,⟨_,_,⟨_,_,rfl,⟨b,rfl⟩,rfl⟩,⟨a,by simpa using ha,rfl⟩,rfl⟩,he⟩
    · rw [if_neg hh,read_bit]
      constructor
      · rintro ⟨hs,_,rfl,he⟩
        exact ⟨hs,_,⟨[],by simp,rfl⟩,he⟩
      · rintro ⟨hs,_,⟨a,ha,rfl⟩,he⟩
        cases a with
        | nil => exact ⟨hs,_,rfl,he⟩
        | cons b a => simp [he,MultiTapeTM.frame,hd] at hh

theorem cert (n : ℕ) : Certified (reader n) (14*n+5) := by
  induction n with
  | zero => exact bit' false
  | succ n ih =>
    obtain ⟨hl,hc,hn⟩ := seq' (seq' (bit' true) any') ih
    have hb := bit' false
    refine ⟨⟨hl,hb.1⟩,Bool.and_eq_true_iff.mpr ⟨hc,hb.2.1⟩,?_⟩
    change pcount ((bit true ⨾ any) ⨾ reader n) + (bit false).pcount + 1 = _
    rw [hn,hb.2.2];ring

def check (n T : ℕ) := iter (0 : Fin 42) (reader T) n
def validate (n T : ℕ) := check n T ⨾ QueryGuardMachine.finalP

theorem frames_eq (xs : List W) : xs.flatMap MultiTapeTM.frame = encodeTuple xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => exact congrArg (_ ++ ·) ih

theorem member {xs : List W} {w : W} (h : w ∈ xs) : w.length ≤ (encodeTuple xs).length := by
  induction xs with
  | nil => simp at h
  | cons a xs ih =>
    rw [encodeTuple_cons,List.length_append,MultiTapeTM.length_frame]
    rcases List.mem_cons.mp h with rfl|hm
    · omega
    · have := ih hm;omega

theorem ok (n T : ℕ) (s : Store 42) (h1 : s 1 = []) (ht : (s 0).length ≤ T) :
    Prog.run (validate n T) s 41 = [(decodeArgs n (s 0)).isSome] := by
  let t := Prog.run (check n T) s
  have he : (t 1 = [] ∧ t 0 = []) ↔ (decodeArgs n (s 0)).isSome = true := by
    rw [show (t 1 = [] ∧ t 0 = []) ↔ _ from repeat_read (one T) n s []]
    simp only [h1,true_and,List.append_nil,frames_eq]
    constructor
    · rintro ⟨_,⟨xs,hn,_,rfl⟩,hs⟩
      simp [hs,decodeArgs_encodeTuple' xs hn]
    · intro h
      obtain ⟨xs,hx⟩ := Option.isSome_iff_exists.mp h
      obtain ⟨hn,hx'⟩ := decodeArgs_some hx
      exact ⟨_,⟨xs,hn,fun w hw => (member hw).trans (hx' ▸ ht),rfl⟩,hx'.symm⟩
  change Prog.run QueryGuardMachine.finalP t 41 = _
  cases h : (decodeArgs n (s 0)).isSome <;> by_cases h0 : t 0 = [] <;> by_cases hf : t 1 = [] <;>
    simp_all [QueryGuardMachine.finalP,run_seq,run_ifBlank,run_prim,Prim.apply]

def skip (T : ℕ) : Prog 42 := rdN 2 0 3 (T+1) ⨾ .prim (.clear 2)
def get (T i : ℕ) : Prog 42 := iter 0 (skip T) i ⨾ rdN 41 0 3 (T+1)
def program (n T i : ℕ) : Prog 42 := .prim (.copy 4 0) ⨾ validate n T ⨾
  .ifBit 41 (.prim (.copy 0 4) ⨾ .prim (.clear 41) ⨾ get T i) (.prim (.clear 41))

theorem pick (T : ℕ) (xs : List W) (s : Store 42) (i : ℕ) (hi : i < xs.length)
    (hs : s 0 = encodeTuple xs) (h2 : s 2 = []) (h3 : s 3 = []) (h41 : s 41 = [])
    (hl : ∀ w ∈ xs, w.length ≤ T) : Prog.run (get T i) s 41 = xs.getD i [] := by
  induction i generalizing xs s with
  | zero =>
    cases xs with
    | nil => simp at hi
    | cons a xs =>
      have h := run_rdN (o := (41 : Fin 42)) (x := 0) (d := 3) (by decide) (by decide) (by decide)
        a (encodeTuple xs) (T+1) s (by simpa [encodeTuple_cons] using hs) h3 (by have := hl a (by simp);omega)
      simp [get,iter,run_seq,run_nop,h,h41]
  | succ i ih =>
    cases xs with
    | nil => simp at hi
    | cons a xs =>
      have h := run_rdN (o := (2 : Fin 42)) (x := 0) (d := 3) (by decide) (by decide) (by decide)
        a (encodeTuple xs) (T+1) s (by simpa [encodeTuple_cons] using hs) h3 (by have := hl a (by simp);omega)
      change Prog.run (get T i) (Prog.run (skip T) s) 41 = _
      apply ih xs _ (by simpa using hi) <;> try simp [skip,run_seq,h,run_prim,Prim.apply,h2,h3,h41]
      exact fun w hw => hl w (by simp [hw])


theorem preserves (n T : ℕ) (i : Fin 42) (h0 : i ≠ 0) (h1 : i ≠ 1) (h41 : i ≠ 41)
    (s : Store 42) : Prog.run (validate n T) s i = s i := by
  have baseBit (v : Store 42) (b : Bool) : Prog.run (bit b) v i = v i := by
    cases b <;> by_cases h : v 0 = [] <;> by_cases g : hd (v 0) = true <;> simp [bit,run_ifBlank,run_ifBit,h,g,bad,pop,run_prim,Prim.apply,h0,h1]
  have baseAny (v : Store 42) : Prog.run any v i = v i := by
    by_cases h : v 0 = [] <;> simp [any,run_ifBlank,h,bad,pop,run_prim,Prim.apply,h0,h1]
  have step (k : ℕ) (v : Store 42) : Prog.run (reader k) v i = v i := by
    induction k generalizing v with
    | zero => exact baseBit v false
    | succ k ih => rw [reader,run_ifBit];split <;> simp [run_seq,ih,baseAny,baseBit]
  have iterates (k : ℕ) (v : Store 42) : Prog.run (check k T) v i = v i := by
    induction k generalizing v with
    | zero => simp [check,iter]
    | succ k ih => exact (ih _).trans (step T v)
  rw [validate,run_seq]
  by_cases a : Prog.run (check n T) s 1 = [] <;> by_cases b : Prog.run (check n T) s 0 = [] <;> simp [QueryGuardMachine.finalP,run_seq,run_ifBlank,run_prim,Prim.apply,a,b,h41,iterates]

theorem shape (n T i : ℕ) : Certified (program n T i)
    (1+(n*(14*T+5)+1+6)+(1+1+(i*((8*(T+1)+2)+1)+1+(8*(T+1)+2))+1+1)) := by
  have valid := seq' (iter' (cert T) n) (show Certified QueryGuardMachine.finalP 6 from ⟨by repeat constructor,rfl,rfl⟩)
  have read (o : Fin 42) : Certified (rdN o 0 3 (T+1)) (8*(T+1)+2) :=
    ⟨lf_rdN ..,cf_rdN ..,pcount_rdN ..⟩
  have sk := seq' (read 2) (show Certified (.prim (.clear 2)) 1 from ⟨trivial,rfl,rfl⟩)
  have ge := seq' (iter' sk i) (read 41)
  have branch := seq' (show Certified (.prim (.copy 0 4)) 1 from ⟨trivial,rfl,rfl⟩)
    (seq' (show Certified (.prim (.clear 41)) 1 from ⟨trivial,rfl,rfl⟩) ge)
  have out : Certified (.ifBit 41 (.prim (.copy 0 4) ⨾ .prim (.clear 41) ⨾ get T i) (.prim (.clear 41)))
      ((1+(1+(i*((8*(T+1)+2)+1)+1+(8*(T+1)+2))))+1+1) :=
    ⟨⟨branch.1,trivial⟩,Bool.and_eq_true_iff.mpr ⟨branch.2.1,rfl⟩,congrArg (·+1+1) branch.2.2⟩
  have all := seq' (show Certified (.prim (.copy 4 0)) 1 from ⟨trivial,rfl,rfl⟩)
    (seq' valid out)
  exact ⟨all.1,all.2.1,all.2.2.trans (by ring)⟩

noncomputable def machine (p : Params) (T i : ℕ) := pM (program p.outputs T i) T

theorem run_machine (p : Params) (T i : ℕ) (hi : i < p.outputs) (Y : W) (hY : Y.length ≤ T) :
    (machine p T i).run Y = PMF.pure (tokAt p Y i) := by
  let s : Store 42 := Function.update (inputStore 0 Y) 4 Y
  let t := Prog.run (validate p.outputs T) s
  have h : t 41 = [(decodeArgs p.outputs Y).isSome] :=
    ok p.outputs T s (by simp [s,inputStore]) (by simpa [s,inputStore] using hY)
  have h4 : t 4 = Y := (preserves _ _ _ (by decide) (by decide) (by decide) s).trans (by simp [s])
  have h2 : t 2 = [] := (preserves _ _ _ (by decide) (by decide) (by decide) s).trans (by simp [s,inputStore])
  have h3 : t 3 = [] := (preserves _ _ _ (by decide) (by decide) (by decide) s).trans (by simp [s,inputStore])
  rw [machine,run_pM _ (shape ..).1 (shape ..).2.1 _ _ hY,program,run_seq,run_seq]
  change PMF.pure (Prog.run (.ifBit 41 _ _) t 41) = _
  rw [run_ifBit,h]
  cases hy : decodeArgs p.outputs Y with
  | none => simp [tokAt,hy,run_prim,Prim.apply,hd]
  | some xs =>
    obtain ⟨hl,he⟩ := decodeArgs_some hy
    simp only [Option.isSome_some,hd,List.headD_cons,ite_true,↓reduceIte,run_seq,run_prim,Prim.apply,h4,
      tokAt,hy,Option.getD_some]
    rw [pick T xs (Function.update (Function.update t 0 Y) 41 []) i (hl ▸ hi) (by simp [he]) (by simp [h2]) (by simp [h3]) (by simp)
      (fun w hw => (member hw).trans (he ▸ hY))]

theorem cost (p : Params) (T i : ℕ) : (machine p T i).cost ≤
    KM*(T+(1+(p.outputs*(14*T+5)+1+6)+(1+1+(i*((8*(T+1)+2)+1)+1+(8*(T+1)+2))+1+1))+1)^2 := by
  simpa only [machine,(shape p.outputs T i).2.2] using cost_pM_le _ (shape p.outputs T i).1 T

end Foundations.Yao.AuthRedToken
