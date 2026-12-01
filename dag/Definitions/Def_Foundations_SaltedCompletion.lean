import Definitions.Def_Foundations_SaltedTraceBound
import CslibFrontier.Languages.Probabilistic.RandomOracle.Probabilistic

/-! # Completion of the salted inverter's query transcript
Each exposed assignment enters the same table, including the initial salted
challenge and the final verification query. Repeated calls retain their previous
value even though the lazy sampler allocates a tape position for every call. -/
namespace Foundations.SaltedTrace
open Cslib Cslib.Probability.PMF
variable {D S Y A : Type} [Fintype D] [Fintype S] [Fintype Y]
  [Nonempty D] [Nonempty S] [Nonempty Y] [DecidableEq D] [DecidableEq S] [DecidableEq Y]

noncomputable def table (c : Cache D S Y) :=
  RandomOracle.complete (fun _ : D × S => uniformOfFintype Y) (RandomOracle.ofList c)

theorem split_table (c : Cache D S Y) (k : D × S) (f : Y → (D × S → Y) → PMF A) :
    (table c).bind (fun H => f (H k) H) =
      (uniformOfFintype Y).bind fun y =>
        let t := (c.lookup k).getD y
        (table ((k,t)::c)).bind (f t) := by
  let U := fun _ : D × S => uniformOfFintype Y
  let C := RandomOracle.ofList c
  have h := RandomOracle.answer_bind_complete U C k (fun r H => f r.1 H) (fun _ _ _ => rfl)
  change (RandomOracle.complete U C).bind _ = _
  rw [← h]
  have look : C k=c.lookup k := rfl
  cases hit : c.lookup k with
  | some t =>
    have ok := look.trans hit
    rw [RandomOracle.answer_of_some U C k t ok,PMF.pure_bind]
    simp only [Option.getD_some,PMF.bind_const]
    have same : RandomOracle.ofList ((k,t)::c) = C := by
      rw [RandomOracle.ofList_cons]; exact Function.update_eq_self_iff.mpr ok.symm
    simp [table,same,U]
  | none =>
    rw [RandomOracle.answer_of_none U C k (look.trans hit),PMF.bind_map]
    apply congrArg (PMF.bind _)
    funext y
    simp [table,RandomOracle.ofList_cons,U,C]

noncomputable def coins (Y : Type) [Fintype Y] [Nonempty Y] : ℕ → PMF (List Y)
  | 0 => PMF.pure []
  | n+1 => (uniformOfFintype Y).bind fun x => (coins Y n).map (x::·)

theorem coins_len (n : ℕ) (bs : List Y) (hb : bs ∈ (coins Y n).support) : bs.length=n := by
  induction n generalizing bs with
  | zero => simpa [coins] using hb
  | succ n ih =>
    obtain ⟨x,_,hx⟩ := (PMF.mem_support_bind_iff ..).mp hb
    obtain ⟨l,hl,rfl⟩ := (PMF.mem_support_map_iff ..).mp hx
    simp [ih l hl]

def eager (next : Plan D S Y) (H : D × S → Y) (hist : List Y) : ℕ → Cache D S Y
  | 0 => []
  | n+1 =>
    let k := next hist
    let v := H k
    (k,v)::eager next H (v::hist) n

theorem expose (next : Plan D S Y) (c : Cache D S Y) (hist : List Y) (T : ℕ)
    (f : Cache D S Y → (D × S → Y) → PMF A) :
    (table c).bind (fun H => f (eager next H hist T) H) =
      (coins Y T).bind fun bs =>
        let tr := trace next c hist bs
        (table (tr.reverse++c)).bind (f tr) := by
  induction T generalizing c hist f with
  | zero => simp [eager,coins,trace]
  | succ t ih =>
    let k := next hist
    let rest := fun v : Y => fun H : D × S → Y => f ((k,v)::eager next H (v::hist) t) H
    change (table c).bind (fun H => rest (H k) H) = _
    rw [split_table c k rest]
    simp only [coins,PMF.bind_bind,PMF.bind_map]
    apply congrArg (PMF.bind _)
    funext y
    let v := (c.lookup k).getD y
    change (table ((k,v)::c)).bind (fun H => f ((k,v)::eager next H (v::hist) t) H) = _
    rw [ih ((k,v)::c) (v::hist) (fun tr H => f ((k,v)::tr) H)]
    apply congrArg (PMF.bind _)
    funext bs
    simp only [Function.comp_apply,trace,List.reverse_cons,List.append_assoc,List.cons_append,List.nil_append]
    rfl

end Foundations.SaltedTrace
