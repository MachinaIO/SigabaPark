import Definitions.Def_Foundations_SigncryptionXYGame

/-! # Moving DH challenge keys ahead of adaptive identity selection
The first valid selection installs the two pre-sampled keys. Earlier public
hash queries share the same table with all subsequent calls. Invalid pairs,
repeated selections, and the forward sender-secret disclosure follow the
chosen-identity game's existing channel semantics. -/
namespace Foundations.SigncryptionAdaptiveSelection
open SigabaNeo Cslib ROM Signcryption
abbrev Joint := GameState × ROM.State
abbrev Key := Word × Word
abbrev Pair := Key × Key

noncomputable def selected (p : Signcryption.Params) (q : Fin 5 × Word) (s : GameState) : Option (Word × Word) :=
  if q.1=selectOp then
    match s.ids,decodeArgs 2 q.2 with
    | none,some [a,b] => if IsId p a ∧ IsId p b ∧ a≠b then some (a,b) else none
    | _,_ => none
  else none

def install (forward : Bool) (ids : Word × Word) (keys : Pair) (s : Joint) : Word × Joint :=
  (encodeTuple (if forward then [keys.1.1,keys.2.1,keys.1.2] else [keys.1.1,keys.2.1]),
    {s.1 with ids:=some ids,keyS:=keys.1,keyR:=keys.2},s.2)
noncomputable def pairs (kg : PMF Key) := kg.bind fun a => kg.map fun b => (a,b)

theorem admission (h : ROM.Params) (p : Signcryption.Params) (i : ROMSigncryption.Implementation)
    (kg : PMF Key) (law : ∀ s,ROMSigncryption.gen h p i s=kg.map (fun x => (x,s)))
    (cca forward bit : Bool) (q : Fin 5 × Word) (s : Joint) (ids : Word × Word)
    (ok : selected p q s.1=some ids) :
    ROMSigncryption.handler h p i cca forward bit q s=(pairs kg).map (fun keys => install forward ids keys s) := by
  unfold selected at ok
  split at ok
  next op =>
    split at ok
    next a b hid parse =>
      split at ok
      next legal =>
        cases ok
        simp [ROMSigncryption.handler,op,hid,parse,legal,law,pairs,install,PMF.map_bind,PMF.bind_map,
          PMF.map_comp,Function.comp_def]
      next => contradiction
    next => contradiction
  next => contradiction

variable {n : ℕ}
abbrev Client (n : ℕ) (α : Type) := ProbOracleComp (fun _ : Fin (n+1) × Word => Word) α
noncomputable def ordinary (h : ROM.Params) (p : Signcryption.Params) (i : ROMSigncryption.Implementation)
    (channel : Fin n → Fin 5) (cca forward bit : Bool) (q : Fin (n+1) × Word) : StateT Joint PMF Word :=
  Fin.lastCases (liftGame (ROM.hash h true q.2))
    (fun o => ROMSigncryption.handler h p i cca forward bit (channel o,q.2)) q.1
noncomputable def accepts (p : Signcryption.Params) (channel : Fin n → Fin 5) (q : Fin (n+1) × Word) (s : Joint) : Option (Word × Word) :=
  Fin.lastCases (none : Option (Word × Word)) (fun o => selected p (channel o,q.2) s.1) q.1

noncomputable def preload {α : Type} (O : Fin (n+1) × Word → StateT Joint PMF Word)
    (p : Signcryption.Params) (channel : Fin n → Fin 5) (forward : Bool) (keys : Pair) :
    Client n α → Joint → PMF (α × Joint)
  | .pure z,s => PMF.pure (z,s)
  | .liftBind (.inl b) k,s => (ProbComp.unifOracle b).bind fun z => preload O p channel forward keys (k z) s
  | .liftBind (.inr q) k,s =>
    match accepts p channel q s with
    | some ids =>
      let z := install forward ids keys s
      ProbOracleComp.runWith O (k z.1) z.2
    | none => (O q s).bind fun z => preload O p channel forward keys (k z.1) z.2

theorem exchange {α : Type} (h : ROM.Params) (p : Signcryption.Params) (i : ROMSigncryption.Implementation)
    (kg : PMF Key) (law : ∀ s,ROMSigncryption.gen h p i s=kg.map (fun x => (x,s)))
    (channel : Fin n → Fin 5) (cca forward bit : Bool) (C : Client n α) (s : Joint) :
    let O := ordinary h p i channel cca forward bit
    (pairs kg).bind (fun keys => preload O p channel forward keys C s)=ProbOracleComp.runWith O C s := by
  intro O
  induction C generalizing s with
  | pure z => simp [preload,ProbOracleComp.runWith_pure]
  | liftBind q k ih =>
    cases q with
    | inl b =>
      simp only [preload]
      rw [PMF.bind_comm]
      simp_rw [ih]
      change _ = ((ProbComp.unifOracle b).map (fun z => (z,s))).bind _
      rw [PMF.bind_map];rfl
    | inr q =>
      change _=(O q s).bind _
      cases eq : accepts p channel q s with
      | none =>
        simp only [preload,eq];rw [PMF.bind_comm];simp_rw [ih];rfl
      | some ids =>
        have step : O q s=(pairs kg).map (fun keys => install forward ids keys s) := by
          obtain ⟨op,w⟩ := q
          induction op using Fin.lastCases with
          | last => simp [accepts] at eq
          | cast o =>
            simpa [O,ordinary] using admission h p i kg law cca forward bit (channel o,w) s ids
              (by simpa [accepts] using eq)
        simp only [preload,eq,step,PMF.bind_map];rfl
end Foundations.SigncryptionAdaptiveSelection
