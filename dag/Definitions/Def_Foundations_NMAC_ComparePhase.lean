import Definitions.Def_Foundations_MachineRoutine_Seq

/-! # The two host queries of the NMAC collision finder

Both calls use channel zero. Disjoint work tapes retain the first reply and
the second prepared query while the host state passes between the two calls.
The phase clock bounds each answer read independently. -/
namespace Foundations.NMAC.ComparePhase

open SigabaNeo SigabaNeo.Tape Cslib Turing MultiTapeMachine MultiTapeTM Foundations.MRoutine

def request (q : List Bool) (lim : ℕ) := MultiTapeTM.frame q ++ List.replicate lim true

abbrev ReplyState := MarkWorkState ⊕ ((MultiTapePTM.QueryTakeState ⊕ MultiTapeTM.RewindState) ⊕
  RewindWorkState) ⊕ MarkWorkState

noncomputable def calls {n : ℕ} (e f : Fin 3 ↪ Fin n) :=
  (queryPhase (0 : Fin 1) e).seq (queryPhase 0 f)

def replies (x y : List Bool) (lim : ℕ) :
    ProbOracleComp (fun _ : Fin 1 × List Bool => List Bool) (List Bool × List Bool) :=
  (List.take lim <$> ProbOracleComp.query (0,x)) >>= fun a =>
    (fun b => (a,b)) <$> (List.take lim <$> ProbOracleComp.query (0,y))

def stored {n : ℕ} (s : Store n) (e f : Fin 3 ↪ Fin n) (ab : List Bool × List Bool) :=
  Function.update (Function.update s (e tOut) ab.1) (f tOut) ab.2

theorem runs_calls {n : ℕ} (e f : Fin 3 ↪ Fin n) (apart : ∀ j, f j ≠ e tOut)
    (q r : List Bool) (lim B : ℕ) (hq : q.length ≤ B) (hr : r.length ≤ B)
    (s : Store n) (he : s (e tIn) = request q lim) (hf : s (f tIn) = request r lim)
    (he0 : s (e tOut) = []) (he2 : s (e 2) = [])
    (hf0 : s (f tOut) = []) (hf2 : s (f 2) = []) (x out : List Bool) :
    (calls e f).RunsWords x s out (queryTime B lim + queryTime B lim) (replies q r lim)
      (stored s e f) (fun _ => []) := by
  let t := queryTime B lim
  have hi (z : List Bool) (hz : z.length ≤ B) : queryTime z.length lim ≤ t := by
    unfold t queryTime
    omega
  have first := (runsWords_queryPhase (0 : Fin 1) e q lim s he he0 he2 x out).mono (hi q hq)
  apply MultiTapePTM.RunsWords.seq_bind (ws₁ := fun v => Function.update s (e tOut) v)
    (emit₁ := fun _ => []) (ws₂ := fun a b => stored s e f (a,b))
    (emit₂ := fun _ _ => []) (prog₂ := fun _ => List.take lim <$> ProbOracleComp.query (0,r)) _ first
  · intro a τ O u v ha
    exact (runsWords_queryPhase (0 : Fin 1) f r lim _ (by simpa [apart,request] using hf)
      (by simpa [apart] using hf0) (by simpa [apart] using hf2) x _).mono (hi r hr)
  · intro a b hab
    have h := congrArg (fun z : Store n × List Bool => z.1 (e tOut)) hab
    simpa only [Function.update_self] using h

theorem states_calls :
    Nat.card (ReplyState ⊕ ReplyState) = 24 := by
  rw [Nat.card_sum]
  have h : Nat.card ReplyState = 12 := natCard_queryPhase
  omega

theorem law_replies {τ : Type} (O : Fin 1 × List Bool → StateT τ PMF (List Bool))
    (u : τ) (q r : List Bool) (lim : ℕ) :
    ProbOracleComp.runWith O (replies q r lim) u =
      (O (0,q) u).bind fun a => (O (0,r) a.2).map fun b =>
        ((a.1.take lim,b.1.take lim),b.2) := by
  simp [replies,ProbOracleComp.runWith_bind,ProbOracleComp.runWith_map,ProbOracleComp.runWith_query,
    Prod.map_def]

end Foundations.NMAC.ComparePhase
