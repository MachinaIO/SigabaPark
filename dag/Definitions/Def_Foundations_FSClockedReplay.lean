import Definitions.Def_Foundations_FSSignatureReplay
import Definitions.Def_Foundations_FiatShamirROMSound
import CslibFrontier.Computability.Machines.Turing.MultiTape.Probabilistic.CoinTape.QueryBounds
import CslibFrontier.Computability.Machines.Turing.MultiTape.Probabilistic.CoinTape.Substitution

/-! # Native two-port Fiat–Shamir replay with a finite private coin tape
Every clocked signing/hash machine is routed into the typed signature forker.
The caller's clock bounds the replay even for an externally supplied overlong coin
tape. Hash requests beyond the domain cap receive the stable ROM's empty reply. -/
namespace Foundations.FSClockedReplay
open SigabaNeo Cslib ROM SigmaProtocol FSSignatureReplay OracleComp Probability
open Cslib.Crypto.Protocols.ROMSignature
open scoped ENNReal Real

abbrev Spec (p : SigmaProtocol.Params) := ForgerSpec Word Word Word (Challenge p)

def ask (p : SigmaProtocol.Params) (cap : ℕ) (op : Fin 2) (w : Word) : OracleComp (Spec p) Word :=
  if op=0 then OracleComp.query (spec := Spec p) (Sum.inl w) else
  if w.length ≤ cap then List.ofFn <$> OracleComp.query (spec := Spec p) (Sum.inr w) else pure []

noncomputable def candidate (out : Word) := (FiatShamirROMSound.candidate out).getD ([],[],[])

noncomputable def client (p : SigmaProtocol.Params) (cap : ℕ) (A : Machine 2) (input coins : Word) : Client p :=
  candidate <$> A.machine.runCoins (ask p cap) (coins.take A.time) input

theorem budget (p : SigmaProtocol.Params) (cap : ℕ) (A : Machine 2) (input coins : Word) :
    IsCostBounded hashCost (client p cap A input coins) A.time := by
  apply (isCostBounded_map_iff ..).mpr
  have hq : ∀ op w, IsCostBounded hashCost (ask p cap op w) 1 := by
    intro op w
    unfold ask
    split
    · exact (IsCostBounded.query _).mono (by simp [hashCost])
    · split
      · apply (isCostBounded_map_iff ..).mpr
        exact IsCostBounded.query _
      · exact .pure _ _
  exact (A.machine.isCostBounded_runCoins (ask p cap) 1 hq _ input).mono (by simp)

def raw (op : Fin 2) (w : Word) : ProbOracleComp (fun _ : Fin 2 × Word => Word) Word :=
  ProbOracleComp.query (op,w)

theorem coins {S : Type} (A : Machine 2) (o : Fin 2 × Word → StateT S PMF Word) (x : Word) (s : S) :
    A.runWith o x s=(uniformWord A.time).bind fun b => ProbOracleComp.runWith o (A.machine.runCoins raw b x) s := by
  let handle := OracleComp.sumHandler (fun n => StateT.lift (ProbComp.unifOracle n)) o
  let coin : ProbOracleComp (fun _ : Fin 2 × Word => Word) Bool := ProbOracleComp.sample (ProbComp.uniform Bool)
  have hc (u : S) : (OracleComp.interpret handle coin).run u=(PMF.uniformOfFintype Bool).map (fun b => (b,u)) := by
    change ProbOracleComp.runWith o (ProbOracleComp.sample (ProbComp.uniform Bool)) u=_
    rw [ProbOracleComp.runWith_sample,ProbComp.eval_uniform]
  have eq := A.machine.run_interpret_runConfigFrom_eq_coins coin raw handle hc A.time (A.machine.initialConfig x) s
  change ProbOracleComp.runWith o (_ <$> A.machine.runConfigFrom coin raw A.time (A.machine.initialConfig x)) s=_
  rw [ProbOracleComp.runWith_map]
  change (PMF.map _ ((OracleComp.interpret handle _).run s))=_
  rw [eq,PMF.map_bind]
  apply congrArg (PMF.bind (uniformWord A.time))
  funext bits
  exact (ProbOracleComp.runWith_map o _ _ s).symm

/-- Fixing all native private bits and routing the two channels preserves the joint
candidate and full handler state for any typed stateful handler. -/
theorem execution {S : Type} (p : SigmaProtocol.Params) (cap : ℕ) (A : Machine 2) (input : Word)
    (H : (q : Word ⊕ Word) → StateT S PMF (Spec p q)) (s : S) :
    (A.runWith (fun q => interpret H (ask p cap q.1 q.2)) input s).map (Prod.map candidate id) =
    (uniformWord A.time).bind fun b => (interpret H (client p cap A input b)).run s := by
  let O := fun q : Fin 2 × Word => interpret H (ask p cap q.1 q.2)
  rw [coins,PMF.map_bind]
  apply Probability.PMF.bind_congr_on_support
  intro bits hb
  have len := BitString.length_of_mem_support_uniformList hb
  rw [client,List.take_of_length_le len.le,interpret_map,StateT.run_map]
  let base := fun (op : Fin 2) (w : Word) => OracleComp.query (spec := fun _ : Fin 2 × Word => Word) (op,w)
  have step {α : Type} (P : OracleComp (fun _ : Fin 2 × Word => Word) α) (st : S) :
      ProbOracleComp.runWith O (interpret (fun q => raw q.1 q.2) P) st =
        (interpret H (interpret (fun q => ask p cap q.1 q.2) P)).run st := by
    induction P using OracleComp.induction generalizing st with
    | pure x => simp [interpret_pure,ProbOracleComp.runWith_pure]
    | query_bind q cont ih =>
      simp only [interpret_bind,interpret_query,raw,ProbOracleComp.runWith_bind,
        ProbOracleComp.runWith_query,StateT.run_bind,Probability.PMF.monad_bind_eq_bind]
      exact congrArg _ (funext fun r => ih r.1 r.2)
  have eq := step (A.machine.runCoins base bits input) s
  simp only [Turing.MultiTapePTM.interpret_runCoins,base,interpret_query] at eq
  exact congrArg (PMF.map (Prod.map candidate id)) eq

open Cslib.Crypto.Protocols.SigmaProtocol.ForkingReduction

variable {R : Relation} (ps : Signature.Params) (p : SigmaProtocol.Params)
    (I : SigabaNeo.Impl SigmaProtocol.sig) (y : R.Y) (cap : ℕ) (A : Machine 2)

def input := encodeTuple [Signature.paramsWord ps,R.encY y]

abbrev Table (p : SigmaProtocol.Params) := (List (Word × Challenge p) × List Word) × List (Sample p)

noncomputable def host : (q : Word ⊕ Word) → StateT (Table p) PMF (Spec p q) :=
  withSampleList (signer ps p).fallback (gameHandler (signer ps p))

/-- Run the native forger, using a private sequence of signing transcripts and a shared
lazy hash table. The raw candidate goes through the length-two tuple parsers. -/
noncomputable def nativeGame (bank : PMF (List (Sample p))) : PMF Bool :=
  bank.bind fun ts =>
    (A.runWith (fun q => interpret (host ps p) (ask p cap q.1 q.2)) (input ps y) (([],[]),ts)).bind
      fun (out,st,_) => finishGame (check ps p I y) (candidate out,st)

noncomputable def seeds (bank : PMF (List (Sample p))) :=
  bank.bind fun ts => (uniformWord A.time).map fun bits => (bits,ts)

theorem native_eq (bank : PMF (List (Sample p))) :
    nativeGame ps p I y cap A bank =
    signatureGame ps p I y (seeds p A bank)
      (fun s => client p cap A (input ps y) s.1) Prod.snd := by
  unfold nativeGame signatureGame seeds
  rw [PMF.bind_bind]
  apply congrArg
  funext ts
  rw [PMF.bind_map]
  have e := execution p cap A (input ps y) (host ps p) (([],[]),ts)
  have z := congrArg (fun law => PMF.bind law (fun (o,st,_) => finishGame (check ps p I y) (o,st))) e
  simp only [PMF.bind_map,PMF.bind_bind,Function.comp_apply,Prod.map_fst,Prod.map_snd,id_eq] at z
  exact z

/-- Native clocked ROM forking, with the same bit tape on both passes and a common
bank of signing transcripts. The bound includes a final verifier hash. -/
theorem inversion (ss : SpecialSound R p I) (bank : PMF (List (Sample p))) :
    ((nativeGame ps p I y cap A bank) true).toReal ≤
      (A.time+1 : ℕ)/(2:ℝ)^p.chalLen + √((A.time+1 : ℕ)*
        ((invert ps p I y (seeds p A bank) (fun s => client p cap A (input ps y) s.1) Prod.snd A.time).toOuterMeasure
          {v | ∃ w, v=some w ∧ R.IsWitWord w y}).toReal) := by
  rw [native_eq]
  exact FSSignatureReplay.inversion ps p I y _ _ _ ss A.time (fun _ => budget ..)

/-- One independent signing sample per native transition is sufficient even if the next
external call depends on all earlier signatures and hashes. -/
noncomputable def bank (p : SigmaProtocol.Params) (A : Machine 2) (D : PMF (Sample p)) :=
  (Probability.PMF.iid D A.time).map List.ofFn

noncomputable def freshHost (D : PMF (Sample p)) (q : Word ⊕ Word)
    (st : List (Word × Challenge p) × List Word) : PMF (Spec p q × (List (Word × Challenge p) × List Word)) :=
  D.bind fun v => gameHandler (signer ps p) v q st

noncomputable def freshGame (D : PMF (Sample p)) :=
  (A.runWith (fun q => interpret (freshHost ps p D) (ask p cap q.1 q.2)) (input ps y) ([],[])).bind
    fun (out,st) => finishGame (check ps p I y) (candidate out,st)

theorem bounded (bits : Word) : (client p cap A (input ps y) bits).IsQueryBounded A.time := by
  apply (isCostBounded_map_iff ..).mpr
  have hq : ∀ op w, IsQueryBounded (ask p cap op w) 1 := by
    intro op w
    unfold ask
    split
    · exact IsCostBounded.query _
    · split
      · exact (isCostBounded_map_iff ..).mpr (IsCostBounded.query _)
      · exact .pure _ _
  exact (A.machine.isCostBounded_runCoins (ask p cap) 1 hq _ _).mono (by simp)

theorem fresh_eq (D : PMF (Sample p)) :
    nativeGame ps p I y cap A (bank p A D) = freshGame ps p I y cap A D := by
  rw [native_eq]
  unfold signatureGame seeds
  rw [PMF.bind_bind]
  simp only [PMF.bind_map,Function.comp_apply]
  rw [PMF.bind_comm (bank p A D) (uniformWord A.time)]
  have e := execution p cap A (input ps y) (freshHost ps p D) ([],[])
  have obs := congrArg (fun law => PMF.bind law (finishGame (check ps p I y))) e
  simp only [PMF.bind_map,PMF.bind_bind,Function.comp_apply] at obs
  apply Eq.trans _ obs.symm
  apply congrArg
  funext bits
  have z := (bounded ps p y cap A bits).run_interpret_presample D (signer ps p).fallback
    (gameHandler (signer ps p)) ([],[])
  have endLaw := congrArg (fun law => PMF.bind law (finishGame (check ps p I y))) z
  simp only [bank,PMF.bind_bind,PMF.bind_map,Function.comp_def,freshHost] at endLaw ⊢
  exact endLaw

/-- End-to-end forking bound for the clocked native client in the fresh typed signing
experiment. Extraction draws its entire replay bank before the first run. -/
theorem fresh_inversion (ss : SpecialSound R p I) (D : PMF (Sample p)) :
    ((freshGame ps p I y cap A D) true).toReal ≤
      (A.time+1 : ℕ)/(2:ℝ)^p.chalLen + √((A.time+1 : ℕ)*
        ((invert ps p I y (seeds p A (bank p A D)) (fun s => client p cap A (input ps y) s.1) Prod.snd A.time).toOuterMeasure
          {v | ∃ w, v=some w ∧ R.IsWitWord w y}).toReal) := by
  rw [← fresh_eq]
  exact inversion ps p I y cap A ss _

end Foundations.FSClockedReplay
