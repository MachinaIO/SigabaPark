import Definitions.Def_Foundations_CramerShoup_RedLocalRoutine

/-! # The TCR host query on the private reduction tapes

The program sends precisely the framed coordinate pair and saves its continuation.
The reply is capped at the hash-key length and installed ahead of the saved fields.
-/
namespace Foundations.CSM.CommitQuery
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib Turing MRoutine EtMR ElGamalM
open LocalRoutine (buffered)
open QueryPhase
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000
variable (C : CramerShoup.Comp)

def limit (lim : ℕ) := min lim (nn C)

def before (lim : ℕ) : Move (nn C) :=
  (Move.copy 30 41).seq <| (Move.clear 41).seq <| (Move.clear 40).seq <|
  (Move.read 3 30 (by decide) (by decide) (by decide)).seq <|
  (Move.read 38 30 (by decide) (by decide) (by decide)).seq <|
  (Move.write 36 3 (by decide)).seq <|
  (Move.literal 3 (List.replicate (limit C lim) true)).seq <|
  Move.takeWord 36 3 (by decide) (limit C lim) (Nat.min_le_right ..)

def after : Move (nn C) :=
  (Move.clear 36).seq <| (Move.write 40 37 (by decide)).seq <|
    Move.takeWord 40 38 (by decide) (nn C) le_rfl

def waitStore (lim : ℕ) (target tail : List Bool) : Store 42 :=
  Function.update (Function.update (lv [] []) 38 tail) 36
    (MultiTapeTM.frame target ++ List.replicate (limit C lim) true)

theorem before_law (lim : ℕ) (I target tail : List Bool) (ht : target.length < nn C) (hp : tail.length < nn C) :
    Prog.run (before C lim).block.prog (Function.update (buffered I) 41 (encodeTuple [target,tail])) =
      waitStore C lim target tail := by
  have hk : (limit C lim) ≤ nn C := Nat.min_le_right ..
  rw [(before C lim).law]
  · simp [before,buffered,waitStore,Move.seq,Move.copy,Move.clear,Move.read,Move.write,Move.literal,
      Move.takeWord,lv,encodeTuple_cons,encodeTuple_nil,peel_frame,peel_single]
    funext j
    simp only [Function.update_apply]
    split_ifs <;> simp_all [lv]
  · simp [before,buffered,Move.seq,Move.copy,Move.clear,Move.read,Move.write,Move.literal,Move.takeWord,
      lv,encodeTuple_cons,encodeTuple_nil,peel_frame,peel_single,ht,hp,hk,ht.le]

theorem after_law (lim : ℕ) (target tail s : List Bool) (hp : tail.length ≤ nn C) (hs : s.length ≤ nn C) :
    Prog.run (after C).block.prog (Function.update (waitStore C lim target tail) 37 s) =
      buffered (MultiTapeTM.frame s ++ tail) := by
  rw [(after C).law]
  · funext j
    by_cases h36 : j=36 <;> by_cases h37 : j=37 <;> by_cases h38 : j=38 <;> by_cases h40 : j=40 <;>
      simp_all [after,buffered,waitStore,Move.seq,Move.clear,Move.write,Move.takeWord,Function.update_apply,lv,
        List.take_of_length_le,List.drop_eq_nil_of_le]
  · simp [after,Move.seq,Move.clear,Move.write,Move.takeWord,hs]

noncomputable def exchange {ops : ℕ} (op : Fin ops) (Mc : Machine) (lim : ℕ) :=
  (view ops Mc (before C lim).block.prog).seq ((queryPhase op (eQ Mc)).seq (view ops Mc (after C).block.prog))

def clock (lim B : ℕ) :=
  timeBoundT (before C lim).block.prog (fun _ => B) + (queryTime (nn C) (limit C lim) +
    timeBoundT (after C).block.prog (fun _ => B))

theorem at_exchange {ops : ℕ} (op : Fin ops) (Mc : Machine) (lim B : ℕ) (q I target tail : List Bool) (ht : target.length < nn C)
    (hp : tail.length < nn C) (hI : I.length ≤ B)
    (hwords : (encodeTuple [target,tail]).length ≤ B) (hspace : 4*nn C+4 ≤ B) :
    At (exchange C op Mc lim) (clock C lim B) (G Mc q (Function.update (buffered I) 41 (encodeTuple [target,tail])))
      ((fun s : List Bool => G Mc q (buffered (MultiTapeTM.frame (s.take (limit C lim)) ++ tail))) <$>
        ProbOracleComp.query (op,target)) := by
  let v := waitStore C lim target tail
  have hk : (limit C lim) ≤ nn C := Nat.min_le_right ..
  have pre := at_view ops Mc (before C lim).block.prog (before C lim).block.loops (before C lim).block.coins B q (Function.update (buffered I) 41 (encodeTuple [target,tail]))
    (fits_upd (fits_upd (fits_lv (a := []) (w := []) (B := B) (by simp) (by simp)) 40 hI) 41 hwords)
  rw [before_law C lim I target tail ht hp] at pre
  apply thenPure pre
  have ask := at_query Mc op (limit C lim) (nn C) q target v (by simp [v,waitStore]) ht.le
    (by simp [v,waitStore,lv]) (by simp [v,waitStore,lv])
  let g := fun z : Store (nT Mc) => (pure (G Mc q (Prog.run (after C).block.prog (fun i => z (eW Mc i)))) : Call (ops := ops))
  have fit : Tape.Fits v (fun _ => B) :=
    fits_upd (fits_upd (fits_lv (a := []) (w := []) (B := B) (by simp) (by simp)) 38 (show tail.length ≤ B by omega)) 36 (by simp; omega)
  have done := thenReply op target (fun s => G Mc q (Function.update v 37 (s.take (limit C lim)))) g ask (by
    intro s
    have hs := List.length_take_le (limit C lim) s
    simpa only [g,G_comp] using at_view ops Mc (after C).block.prog (after C).block.loops
      (after C).block.coins B q _ (fits_upd fit 37 (hs.trans (by omega))))
  simpa only [g,G_comp,v,after_law C lim target tail _ hp.le ((List.length_take_le ..).trans hk),← bind_pure_comp] using done

end Foundations.CSM.CommitQuery
