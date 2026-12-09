import Definitions.Def_Foundations_FSClockedReplay
import Definitions.Def_Foundations_RevealInversion

/-! # From a clocked ROM forger to an adaptive finite reveal strategy
The strategy runs the original native tape adversary with exactly its
clock's private coins. Public hash queries are answered from the given
eager image table. The only exposed queries are admitted signing requests.
Replaying a prefix of replies yields the next requested message or the
final candidate. The law includes the entire signature transcript. -/
namespace Foundations.FDHMachineStrategy
open SigabaNeo Cslib ROM RevealInversion OracleComp
variable {I X Y : Type}
abbrev Tree (I X : Type) := OracleComp (fun _ : I => X) (I × X)
def next : Tree I X → List X → I ⊕ (I × X)
  | .pure a,_ => .inr a
  | .liftBind q _,[] => .inl q
  | .liftBind _ k,x::xs => next (k x) xs

def trace (reveal : I → X) : Tree I X → Transcript I X → (I × X) × Transcript I X
  | .pure a,l => (a,l)
  | .liftBind q k,l => trace reveal (k (reveal q)) ((q,reveal q)::l)

theorem follows (reveal : I → X) (ys : I → Y) (A : Strategy I X Y) (tree : Tree I X)
    (Q : ℕ) (hb : tree.IsQueryBounded Q) (old : Transcript I X)
    (history : ∀ l : Transcript I X,A ys (l++old)=next tree (l.reverse.map Prod.snd)) :
    RevealInversion.run A ys (fun j => some (reveal j)) (Q+1) old=some (trace reveal tree old) := by
  induction tree generalizing Q old with
  | pure a =>
    have h := history []
    simp only [List.nil_append,List.reverse_nil,List.map_nil,next] at h
    simp [RevealInversion.run,h,trace]
  | liftBind q k ih =>
    have he := history []
    simp only [List.nil_append,List.reverse_nil,List.map_nil,next] at he
    have ⟨pos,tail⟩ := IsCostBounded.liftBind_iff.mp hb
    cases Q with
    | zero => contradiction
    | succ Q =>
      simp only [RevealInversion.run,he,Option.bind_some,trace]
      apply ih (reveal q) Q (tail _) ((q,reveal q)::old)
      intro l
      have h := history (l++[(q,reveal q)])
      simp only [List.append_assoc,List.singleton_append,List.reverse_append,List.reverse_cons,
        List.reverse_nil,List.nil_append,List.cons_append,List.map_cons,List.map_append,List.map_reverse,
        List.map_nil,List.nil_append] at h
      rw [List.map_reverse]
      exact h.trans (by rw [next])

structure Codec (I X Y : Type) where
  message : Word → Option I
  signature : X → Word
  hash : (I → Y) → Word → Word
  candidate : Word → I × X

def ask (c : Codec I X Y) (ys : I → Y) (op : Fin 2) (w : Word) : OracleComp (fun _ : I => X) Word :=
  if op=1 then pure (c.hash ys w) else
    match c.message w with
    | none => pure []
    | some j => c.signature <$> OracleComp.query j

noncomputable def client (c : Codec I X Y) (ys : I → Y) (A : Machine 2) (input coins : Word) : Tree I X :=
  (c.candidate <$> A.machine.runCoins (ask c ys) (coins.take A.time) input : OracleComp (fun _ : I => X) (I × X))

theorem bound (c : Codec I X Y) (ys : I → Y) (A : Machine 2) (input coins : Word) :
    (client c ys A input coins).IsQueryBounded A.time := by
  apply (isCostBounded_map_iff ..).mpr
  have one (op : Fin 2) (w : Word) : (ask c ys op w).IsQueryBounded 1 := by
    unfold ask;split
    · exact .pure _ _
    split
    · exact .pure _ _
    · apply (isCostBounded_map_iff ..).mpr; exact IsCostBounded.query _
  exact (A.machine.isCostBounded_runCoins (ask c ys) 1 one _ input).mono (by simp)
noncomputable def strategy (c : Codec I X Y) (A : Machine 2) (input coins : Word) : Strategy I X Y :=
  fun ys l => next (client c ys A input coins) (l.reverse.map Prod.snd)

noncomputable def revealHost (v : I → X) (q : I) : StateT (Transcript I X) PMF X := fun l =>
  PMF.pure (v q,(q,v q)::l)

noncomputable def host (c : Codec I X Y) (ys : I → Y) (v : I → X) (q : Fin 2 × Word) : StateT (Transcript I X) PMF Word :=
  interpret (revealHost v) (ask c ys q.1 q.2)

theorem eager (v : I → X) (p : Tree I X) (l : Transcript I X) :
    (interpret (revealHost v) p).run l=PMF.pure (trace v p l) := by
  induction p generalizing l with
  | pure _ => rfl
  | liftBind q k ih =>
    change (PMF.pure (_, _)).bind _=_
    rw [PMF.pure_bind]
    exact ih (v q) _

theorem execution (c : Codec I X Y) (A : Machine 2) (input : Word) (ys : I → Y) (v : I → X) :
    (A.runWith (host c ys v) input []).map (fun r => some (c.candidate r.1,r.2)) =
      (uniformWord A.time).map fun b => RevealInversion.run (strategy c A input b) ys (fun j => some (v j)) (A.time+1) [] := by
  let H := revealHost v
  let O := host c ys v
  let base := fun (op : Fin 2) (w : Word) => OracleComp.query (spec:=fun _ : Fin 2 × Word => Word) (op,w)
  have step {α : Type} (P : OracleComp (fun _ : Fin 2 × Word => Word) α) (st : Transcript I X) :
      ProbOracleComp.runWith O (interpret (fun q => FSClockedReplay.raw q.1 q.2) P) st =
        (interpret H (interpret (fun q : Fin 2 × Word => ask c ys q.1 q.2) P)).run st := by
    induction P using OracleComp.induction generalizing st with
    | pure x => simp [interpret_pure,ProbOracleComp.runWith_pure]
    | query_bind q cont ih =>
      simp only [interpret_bind,interpret_query,FSClockedReplay.raw,ProbOracleComp.runWith_bind,
        ProbOracleComp.runWith_query,StateT.run_bind,Probability.PMF.monad_bind_eq_bind]
      exact congrArg _ (funext fun r => ih r.1 r.2)
  rw [FSClockedReplay.coins,PMF.map_bind,←PMF.bind_pure_comp]
  apply Probability.PMF.bind_congr_on_support
  intro b hb
  have len := BitString.length_of_mem_support_uniformList hb
  have eq := step (A.machine.runCoins base b input) []
  simp only [Turing.MultiTapePTM.interpret_runCoins,base,interpret_query] at eq
  have tr := eager v (client c ys A input b) []
  simp only [client,List.take_of_length_le len.le,interpret_map,StateT.run_map] at tr
  simp only [Function.comp_apply]
  rw [show RevealInversion.run (strategy c A input b) ys (fun j => some (v j)) (A.time+1) [] =
    some (trace v (client c ys A input b) []) from follows v ys _ _ _ (bound ..) [] (by intro l;simp [strategy])]
  have e := congrArg (PMF.map some) ((congrArg (PMF.map (Prod.map c.candidate id)) eq).trans tr)
  simpa only [PMF.map_comp,Function.comp_def,PMF.pure_map,Prod.map_def,id_eq,O,client,List.take_of_length_le len.le] using e
end Foundations.FDHMachineStrategy
