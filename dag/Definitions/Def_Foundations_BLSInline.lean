import Definitions.Def_Foundations_GeneralLamportRedInline

/-! # Closed multi-port BLS simulation on an input-dependent private state
The driver consumes its encoded state from its ordinary input. All ports use
one persistent state tape. Their machines may have different work-tape counts. -/
namespace Foundations.BLSInline
open SigabaNeo SigabaNeo.Inline SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib
open MRoutine GGMRoutine
abbrev W := List Bool

structure Config where
  ops : ℕ
  localM : Fin ops → Machine
  stateLen : ℕ
  replyLen : ℕ

def bank (c : Config) := Finset.univ.sup (fun o => (c.localM o).tapes)
theorem fits (c : Config) (o : Fin c.ops) : (c.localM o).tapes ≤ bank c :=
  Finset.le_sup (f:=fun j => (c.localM j).tapes) (Finset.mem_univ o)
noncomputable def padded (c : Config) (o : Fin c.ops) :=
  Yao.AuthRedInstall.reserve (c.localM o) (bank c) (fits c o)
noncomputable def handlers (c : Config) (V : ℕ) (o : Fin c.ops) :
    Routine (42+(bank c+bank c+1+2)+3) := routM V c.stateLen (padded c o) 0
noncomputable def clock (c : Config) (V : ℕ) :=
  Finset.univ.sup (fun o => tT V c.stateLen (padded c o))
theorem within (c : Config) (V : ℕ) (o : Fin c.ops) : tT V c.stateLen (padded c o) ≤ clock c V :=
  Finset.le_sup (f:=fun j => tT V c.stateLen (padded c j)) (Finset.mem_univ o)

noncomputable def machine (c : Config) (A : Machine c.ops) : Machine :=
  A.inlineOracleInit (handlers c A.time) [] c.stateLen (clock c A.time+0*c.ops) c.replyLen

theorem run {S : Type} (c : Config) (A : Machine c.ops) (O : Fin c.ops × W → StateT S PMF W)
    (E : S → W) (ok : S → Prop) (cap : ∀ s, ok s → (E s).length≤c.stateLen)
    (localLaw : ∀ o w s, w.length≤A.time → ok s →
      (c.localM o).run (encodeTuple [w,E s]) = (O (o,w) s).map (fun z => encodeTuple [z.1,E z.2]))
    (stable : ∀ o w s, w.length≤A.time → ok s → ∀ z ∈ (O (o,w) s).support,
      ok z.2 ∧ z.1.length≤c.replyLen) (s : S) (hs : ok s) :
    (machine c A).run (E s) = (A.runWith O [] s).map (fun z => pairOut z.1 (E z.2)) := by
  refine Machine.run_inlineOracleInitP A _ [] O E ok _ _ 0 _ ?_ cap s hs _ rfl
  constructor
  · intro o w st hw ho
    have h := GeneralLamport.Native.RedInline.typed A.time c.stateLen (padded c o) w (E st) (cap st ho)
      (O (o,w) st) E (by
        rw [padded,Yao.AuthRedInstall.run_reserve,List.take_of_length_le (by omega)]
        exact localLaw o w st hw ho)
    exact h.mono ((within c A.time o).trans (Nat.le_add_right ..))
  · exact stable

end Foundations.BLSInline
