import Definitions.Def_Foundations_SAEPChallengeCoupling

/-! # Joint adaptive challenge programming for the OAEP masking passes
The coupling samples the complete vector of raw replies once. Along the
programmed path it checks each address against the current shared table.
On all paths avoiding a hit, the honest and programmed executions return
the same padded word, table and query logs. -/
namespace Foundations.OAEPPadScript
open Cslib Cslib.Probability Cslib.Interactive SigabaNeo ROM
open scoped ENNReal

inductive Script (α : Type) : ℕ → Type where
  | ret (value : α) : Script α 0
  | ask {n} (key : Word) (next : Word → Script α n) : Script α (n+1)

def Coins : ℕ → Type
  | 0 => Unit
  | n+1 => Word × Coins n

noncomputable def draw (p : ROM.Params) : (n : ℕ) → PMF (Coins n)
  | 0 => PMF.pure ()
  | n+1 => (uniformWord p.outLen).bind fun x => (draw p n).map (x,·)

noncomputable def honest {α} (p : ROM.Params) : {n : ℕ} → Script α n → ROM.Game α
  | _,.ret a => pure a
  | _,.ask key next => do
    let r ← hash p false key
    honest p (next r)

def assign (st : ROM.State) (key raw : Word) :=
  (raw,program (record false st key) key raw)

def reply (force : Bool) (p : ROM.Params) (st : ROM.State) (key raw : Word) : Word × ROM.State :=
  if key.length≤p.maxInput then
    if force then assign st key raw else
      match st.table.lookup key with
      | none => assign st key raw
      | some v => (v,record false st key)
  else ([],record false st key)

theorem raw_law (p : ROM.Params) (st : ROM.State) (key : Word) :
    hash p false key st=(uniformWord p.outLen).map (reply false p st key) := by
  change ROM.hash p false key st=(uniformWord p.outLen).map (fun r => reply false p st key r)
  by_cases ok : key.length≤p.maxInput
  · cases eq : st.table.lookup key with
    | none => rw [hash_fresh _ _ _ _ ok eq];simp [reply,assign,ok,eq]
    | some v => rw [hash_hit _ _ _ _ _ ok eq];simp only [reply,ok,if_true,Bool.false_eq_true,if_false,eq];exact (PMF.map_const ..).symm
  · simp only [ROM.hash,reply,ok,if_false];exact (PMF.map_const ..).symm

def exec {α} (force : Bool) (p : ROM.Params) : {n : ℕ} → Script α n → Coins n → ROM.State → α × ROM.State
  | _,.ret a,_,st => (a,st)
  | _,.ask key next,(r,rs),st =>
    let t := reply force p st key r
    exec force p (next t.1) rs t.2

theorem honest_law {α n} (p : ROM.Params) (S : Script α n) (st : ROM.State) :
    honest p S st=(draw p n).map (fun coins => exec false p S coins st) := by
  induction S generalizing st with
  | ret a => exact (PMF.pure_map (fun _ : Unit => (a,st)) ()).symm
  | ask key next ih =>
    change ((hash p false key st).bind fun t => honest p (next t.1) t.2)=_
    simp [raw_law,PMF.bind_map,Function.comp_def,ih,draw,PMF.map_bind,PMF.map_comp,exec]
    apply congrArg ((uniformWord p.outLen).bind)
    funext r
    symm
    exact PMF.map_comp (fun x => (r,x)) _ (fun coins => exec false p (.ask key next) coins st)

def clearPath {α} (p : ROM.Params) : {n : ℕ} → Script α n → Coins n → ROM.State → Prop
  | _,.ret _,_,_ => True
  | _,.ask key next,(r,rs),st =>
    (key.length≤p.maxInput → st.table.lookup key=none) ∧
      let t := reply true p st key r
      clearPath p (next t.1) rs t.2

theorem agree {α n} (p : ROM.Params) (S : Script α n) (coins : Coins n) (st : ROM.State)
    (hc : clearPath p S coins st) : exec false p S coins st=exec true p S coins st := by
  induction S generalizing st with
  | ret _ => rfl
  | ask key next ih =>
    obtain ⟨r,rs⟩ := coins
    obtain ⟨fresh,rest⟩ := hc
    have eq : reply false p st key r=reply true p st key r := by
      by_cases ok : key.length≤p.maxInput
      · simp [reply,ok,fresh ok]
      · simp [reply,ok]
    simp only [exec,eq];exact ih _ _ _ rest

theorem coupled {α β n} (p : ROM.Params) (S : Script α n) (st : ROM.State)
    (next : α × ROM.State → PMF β) :
    CloseTo ((honest p S st).bind next)
      ((draw p n).bind fun coins => next (exec true p S coins st))
      ((draw p n).toOuterMeasure {coins | ¬clearPath p S coins st}) := by
  rw [honest_law,PMF.bind_map]
  apply CloseTo.bind_of_eq_on
  intro coins _ ok
  exact congrArg next (agree _ _ _ _ (Classical.not_not.mp ok))

def guarded (h z : ℕ) (r d : Word) : Script OAEPMaskingROM.Pair 2 :=
  .ask (false::r) fun g =>
    let s := OTP.xorWord d (g.take z)
    .ask (true::s) fun raw => .ret (OTP.xorWord r (raw.take h),s)

def plus (w : OAEPPlusROM.Widths) (m r : Word) : Script Word 3 :=
  .ask (false::false::r) fun g =>
    .ask (false::true::(r++m)) fun t =>
      let s := OTP.xorWord m (g.take w.msg)++t.take w.tag
      .ask (true::false::s) fun raw => .ret (s++OTP.xorWord r (raw.take w.seed))

theorem guarded_law (h z : ℕ) (r d : Word) (st : ROM.State) :
    OAEPMaskingROM.pad h z r d st=honest (OAEPMaskingROM.params h z) (guarded h z r d) st := by
  simp [OAEPMaskingROM.pad,OAEPMaskingROM.call,OAEPMaskingROM.code,honest,guarded,
    StateT.bind,bind,PMF.bind_map,Function.comp_def]

theorem plus_law (w : OAEPPlusROM.Widths) (m r : Word) (st : ROM.State) :
    OAEPPlusROM.pad w m r st=honest (OAEPPlusROM.params w) (plus w m r) st := by
  simp [OAEPPlusROM.pad,OAEPPlusROM.call,OAEPMaskingROM.call,OAEPMaskingROM.code,honest,plus,
    StateT.bind,bind,PMF.bind_map,Function.comp_def]

end Foundations.OAEPPadScript
