import Definitions.Def_Foundations_Sigma
import CslibFrontier.Probability.Conditioning
import CslibFrontier.Probability.PMF.Bind

/-!
# Concurrent Sigma conversations conditioned on their public commitments

Boneh–Shoup v0.6, Theorem 19.21, p. 791. Each pending private state is distributed
conditionally on the corresponding commitment. Opening an instance appends a fresh
conditional state. Answering its challenge consumes that state. The conditional states
of the other live instances remain independent. The oracle program may choose the order,
commitments to address, and challenges using the entire history. All identities are exact.
-/

namespace Foundations.SigmaConcurrent

open SigabaNeo Cslib
open Cslib.Probability.PMF

abbrev W := List Bool
abbrev Slots := List (Option W)
abbrev Q := Fin 2 × W

/-- Independently sample the hidden states of the live sessions in a public session list. -/
noncomputable def draw {α : Type} (hidden : W → PMF W) : Slots → (Slots → PMF α) → PMF α
  | [], k => k []
  | none :: ts, k => draw hidden ts fun ss => k (none :: ss)
  | some t :: ts, k => (hidden t).bind fun s => draw hidden ts fun ss => k (some s :: ss)

private theorem draw_congr {α : Type} (h : W → PMF W) (ts : Slots) (f g : Slots → PMF α)
    (e : ∀ ss, ss.length = ts.length → f ss = g ss) : draw h ts f = draw h ts g := by
  induction ts generalizing f g with
  | nil => exact e [] rfl
  | cons t ts ih =>
    cases t with
    | none => exact ih _ _ fun ss he => e _ (by simpa using he)
    | some t =>
      apply congrArg ((h t).bind)
      funext s
      exact ih _ _ fun ss he => e _ (by simpa using he)

private theorem draw_const {α : Type} (h : W → PMF W) (ts : Slots) (v : PMF α) :
    draw h ts (fun _ => v) = v := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    cases t <;> simp [draw, ih, PMF.bind_const]

private theorem draw_comm {α β : Type} (h : W → PMF W) (ts : Slots) (μ : PMF α)
    (f : Slots → α → PMF β) :
    draw h ts (fun ss => μ.bind (f ss)) = μ.bind fun a => draw h ts fun ss => f ss a := by
  induction ts generalizing f with
  | nil => rfl
  | cons t ts ih =>
    cases t with
    | none => exact ih _
    | some t =>
      simp only [draw]
      conv_lhs => arg 2; ext s; rw [ih]
      exact PMF.bind_comm _ _ _

private theorem draw_snoc {α : Type} (h : W → PMF W) (ts : Slots) (t : W)
    (f : Slots → PMF α) :
    draw h (ts ++ [some t]) f =
      draw h ts fun ss => (h t).bind fun s => f (ss ++ [some s]) := by
  induction ts generalizing f with
  | nil => rfl
  | cons a ts ih =>
    cases a with
    | none => exact ih _
    | some a =>
      apply congrArg ((h a).bind)
      funext s
      exact ih _

/-- A response consumes its session. All other pending states retain their independent laws. -/
private theorem draw_read {α : Type} (h : W → PMF W) (ts : Slots) (i : ℕ)
    (ans : W → PMF W) (k : W → Slots → PMF α) :
    draw h ts (fun ss => match ss.getD i none with
      | none => k [] ss
      | some s => (ans s).bind fun z => k z (ss.set i none)) =
    match ts.getD i none with
    | none => draw h ts (k [])
    | some t => ((h t).bind ans).bind fun z => draw h (ts.set i none) (k z) := by
  induction ts generalizing i k with
  | nil => simp [draw, List.getD]
  | cons t ts ih =>
    cases i with
    | zero =>
      cases t with
      | none => rfl
      | some t =>
        simp only [draw, List.getD, List.getElem?_cons_zero, Option.getD_some,
          List.set_cons_zero, PMF.bind_bind]
        apply congrArg ((h t).bind)
        funext s
        exact draw_comm _ _ _ _
    | succ i =>
      cases t with
      | none =>
        simpa [draw, List.getD, List.set] using
          (ih i (fun z ss => k z (none :: ss)))
      | some a =>
        simp only [draw, List.getD, List.getElem?_cons_succ, List.set_cons_succ]
        conv_lhs => arg 2; ext s; rw [show
          (draw h ts fun ss => match (ss[i]?).getD none with
            | none => k [] (some s :: ss)
            | some v => (ans v).bind fun z => k z (some s :: ss.set i none)) = _
          from ih i (fun z ss => k z (some s :: ss))]
        simp only [List.getD]
        cases (ts[i]?).getD none with
        | none => rfl
        | some t => exact PMF.bind_comm _ _ _


variable {R : SigmaProtocol.Relation} (p : SigmaProtocol.Params) (I : Impl SigmaProtocol.sig)
variable (x : R.X) (y : R.Y)

noncomputable abbrev joint := SigmaProtocol.commit p I x y
noncomputable abbrev marg := (joint p I x y).map Prod.fst
noncomputable abbrev hid := conditionalSnd (joint p I x y)
noncomputable abbrev response (t c : W) :=
  (hid p I x y t).bind fun s => SigmaProtocol.respond p I x y s c

private theorem honest_split (c : W) :
    SigmaProtocol.honestGiven p I x y c =
      (marg p I x y).bind fun t => (response p I x y t c).map (t, ·) := by
  unfold SigmaProtocol.honestGiven
  conv_lhs => arg 1; rw [← bind_conditionalSnd (SigmaProtocol.commit p I x y)]
  simp only [PMF.bind_bind, PMF.bind_map, Function.comp_def, response, PMF.map_bind]

private theorem marg_eq (hs : SigmaProtocol.SpecialHVZK R p I) (x' : R.X)
    (hx : R.rel x y) (hx' : R.rel x' y) :
    marg p I x y = marg p I x' y := by
  let c := unary p.chalLen
  have hc : SigmaProtocol.IsChal p c := by simp [SigmaProtocol.IsChal,c,unary]
  have eq := (hs.2 x y hx c hc).symm.trans (hs.2 x' y hx' c hc)
  rw [honest_split, honest_split] at eq
  simpa only [map_fst_bind_pair] using congrArg (fun μ : PMF (W × W) => μ.map Prod.fst) eq

private theorem response_eq (hs : SigmaProtocol.SpecialHVZK R p I) (x' : R.X)
    (hx : R.rel x y) (hx' : R.rel x' y) (t c : W)
    (ht : t ∈ (marg p I x y).support) (hc : SigmaProtocol.IsChal p c) :
    response p I x y t c = response p I x' y t c := by
  have eq := (hs.2 x y hx c hc).symm.trans (hs.2 x' y hx' c hc)
  rw [honest_split, honest_split] at eq
  have ht' := (marg_eq p I x y hs x' hx hx' ▸ ht : t ∈ (marg p I x' y).support)
  have he := congrArg (fun J : PMF (W × W) => conditionalSnd J t) eq
  simpa only [conditionalSnd_bind_pair _ _ _ ht, conditionalSnd_bind_pair _ _ _ ht'] using he

private noncomputable def request (p : SigmaProtocol.Params) (w : W) : Option (ℕ × W) :=
  match decodeArgs 2 w with
  | some [iw,c] =>
    if iw = unary iw.length ∧ SigmaProtocol.IsChal p c then some (iw.length,c) else none
  | _ => none

private theorem request_valid (w : W) (i : ℕ) (c : W) (h : request p w = some (i,c)) :
    SigmaProtocol.IsChal p c := by
  unfold request at h
  split at h
  · split at h
    · cases h; exact ‹_ ∧ _›.2
    · contradiction
  · contradiction

private theorem oracle_read {q : Q} (hq : q.1 ≠ 0) (ss : Slots) :
    SigmaProtocol.wiOracle R p I x y q ss =
      match request p q.2 with
      | none => PMF.pure ([], ss)
      | some (i,c) => match ss.getD i none with
        | none => PMF.pure ([], ss)
        | some s => (SigmaProtocol.respond p I x y s c).map fun z => (z, ss.set i none) := by
  unfold SigmaProtocol.wiOracle request
  simp only [ite_eq_right hq]
  generalize decodeArgs 2 q.2 = v
  rcases v with _ | ⟨_ | ⟨iw, _ | ⟨c, _ | ⟨a,as⟩⟩⟩⟩ <;> try rfl
  by_cases hv : iw = unary iw.length ∧ SigmaProtocol.IsChal p c
  · simp only [ite_eq_left hv]
    cases ss.getD iw.length none <;> rfl
  · simp only [ite_eq_right hv]
    cases ss.getD iw.length none <;> rfl

/-- Average a single query over the conditional private state of every pending session. -/
private theorem step {α : Type} (ts : Slots) (q : Q) (k : W → Slots → PMF α) :
    draw (hid p I x y) ts (fun ss =>
      (SigmaProtocol.wiOracle R p I x y q ss).bind fun a => k a.1 a.2) =
    if q.1 = 0 then (marg p I x y).bind fun t =>
      draw (hid p I x y) (ts ++ [some t]) (k (encodeTuple [unary ts.length, t]))
    else match request p q.2 with
      | none => draw (hid p I x y) ts (k [])
      | some (i,c) => match ts.getD i none with
        | none => draw (hid p I x y) ts (k [])
        | some t => (response p I x y t c).bind fun z =>
          draw (hid p I x y) (ts.set i none) (k z) := by
  by_cases hopen : q.1 = 0
  · simp only [ite_eq_left hopen]
    calc
      _ = draw (hid p I x y) ts (fun ss => (marg p I x y).bind fun t =>
          (hid p I x y t).bind fun s =>
            k (encodeTuple [unary ts.length,t]) (ss ++ [some s])) := by
        apply draw_congr
        intro ss hlen
        simp only [SigmaProtocol.wiOracle, ite_eq_left hopen, PMF.bind_map, Function.comp_def, hlen]
        conv_lhs => arg 1; rw [← bind_conditionalSnd (SigmaProtocol.commit p I x y)]
        simp [PMF.bind_bind, PMF.bind_map,Function.comp_def]
      _ = _ := by
        rw [draw_comm]
        apply congrArg ((marg p I x y).bind)
        funext t
        exact (draw_snoc _ _ _ _).symm
  · simp only [ite_eq_right hopen, oracle_read p I x y hopen]
    cases hreq : request p q.2 with
    | none => simp [PMF.pure_bind]
    | some req =>
      obtain ⟨i,c⟩ := req
      apply Eq.trans _ (draw_read (hid p I x y) ts i
        (fun s => SigmaProtocol.respond p I x y s c) k)
      apply draw_congr
      intro ss _
      simp only [List.getD]
      cases (ss[i]?).getD none <;> simp [PMF.bind_map,Function.comp_def]



/-- Equal observable laws for every continuation and every supported list of public sessions. -/
theorem run_eq {α : Type} (hs : SigmaProtocol.SpecialHVZK R p I) (x' : R.X)
    (hx : R.rel x y) (hx' : R.rel x' y)
    (P : ProbOracleComp (fun _ : Q => W) α) :
    ∀ ts : Slots, (∀ t, some t ∈ ts → t ∈ (marg p I x y).support) →
    draw (hid p I x y) ts (fun ss =>
      (ProbOracleComp.runWith (SigmaProtocol.wiOracle R p I x y) P ss).map Prod.fst) =
    draw (hid p I x' y) ts (fun ss =>
      (ProbOracleComp.runWith (SigmaProtocol.wiOracle R p I x' y) P ss).map Prod.fst) := by
  induction P using ProbOracleComp.induction with
  | pure a => intro ts _; simp [draw_const]
  | sample_bind n cont ih =>
    intro ts hts
    simp only [ProbOracleComp.runWith_sample_bind, PMF.map_bind]
    rw [draw_comm, draw_comm]
    exact congrArg _ (funext fun i => ih i ts hts)
  | query_bind q cont ih =>
    intro ts hts
    simp only [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query, PMF.map_bind]
    let k (w : R.X) (z : W) (ss : Slots) :=
      (ProbOracleComp.runWith (SigmaProtocol.wiOracle R p I w y) (cont z) ss).map Prod.fst
    rw [step p I x y ts q (k x), step p I x' y ts q (k x')]
    dsimp only [k]
    split
    · rw [← marg_eq p I x y hs x' hx hx']
      apply bind_congr_on_support
      intro t ht
      apply ih
      intro u hu
      rcases List.mem_append.mp hu with old | new
      · exact hts u old
      · have h : u = t := by simpa using new
        exact h ▸ ht
    · cases hreq : request p q.2 with
      | none => exact ih [] ts hts
      | some req =>
        obtain ⟨i,c⟩ := req
        dsimp only
        cases hget : ts.getD i none with
        | none => exact ih [] ts hts
        | some t =>
          have ht : some t ∈ ts := by
            unfold List.getD at hget
            cases hj : ts[i]? with
            | none => simp [hj] at hget
            | some v =>
              simp [hj] at hget
              exact hget ▸ List.mem_of_getElem? hj
          dsimp only
          rw [response_eq p I x y hs x' hx hx' t c (hts t ht)
            (request_valid p q.2 i c hreq)]
          apply congrArg
          funext z
          apply ih
          intro u hu
          exact hts u (by
            have hm := List.mem_or_eq_of_mem_set hu
            simpa using hm)

end Foundations.SigmaConcurrent
