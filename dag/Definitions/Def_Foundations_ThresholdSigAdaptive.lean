import Definitions.Def_Foundations_ThresholdOracleBatch
import Definitions.Def_Foundations_ThresholdOracleDriver

/-! # Stateful threshold signing simulation for one embedded verification key

The simulator records whether setup has installed an honest challenge index.
Only the public keys and the other signing keys enter its query handler.
Every legal signing call advances the ordinary signer's actual state once.
-/
namespace Foundations.GenericThresholdSig.Adaptive
open SigabaNeo Cslib Threshold
inductive Mode | fresh | active | aborted deriving DecidableEq

abbrev Log := List (Word × Word)
def view (s : Mode × Log) : Mode × List Word := (s.1,s.2.map Prod.fst)

open Classical in
noncomputable def setup (p : ThresholdSig.Params) (j : Fin p.n) (pk shares w : Word) : Word × Mode :=
  match decodeSet w with
  | none => ([],.fresh)
  | some L =>
    if IsIndexSet p.n (p.t-1) L then
      if j.val+1 ∈ L then ([],.aborted)
      else (encodeTuple [pk,pk,encodeTuple (sharesAt p.n shares L)],.active)
    else ([],.fresh)

/-- The host argument is the stateful single-channel signing port. -/
noncomputable def handler {τ : Type} (p : ThresholdSig.Params) (b : Signature.Params) (S : Impl Signature.sig)
    (j : Fin p.n) (pk shares : Word) (host : Fin 1 × Word → StateT τ PMF Word) :
    Fin 2 × Word → StateT (Mode × τ) PMF Word := fun q s =>
  if s.1=.fresh ∧ q.1=ThresholdSig.setupOp then
    let r := setup p j pk shares q.2
    PMF.pure (r.1,r.2,s.2)
  else if s.1=.active ∧ q.1≠ThresholdSig.setupOp ∧ ThresholdSig.IsMsg p q.2 then
    (ThresholdOracleBatch.exchange ((Finset.Icc 1 p.n).sort (· ≤ ·)) (j.val+1) (host (0,q.2) s.2)
      (fun i => Signature.sign b S (share p.n shares i) q.2)).map
        (fun r => (encodeTuple r.1,.active,r.2))
  else PMF.pure ([],s)

noncomputable def reference (p : ThresholdSig.Params) (I : Impl ThresholdSig.sig) (j : Fin p.n) (pk shares : Word) :
    Fin 2 × Word → StateT (Mode × List Word) PMF Word := fun q s =>
  if s.1=.fresh ∧ q.1=ThresholdSig.setupOp then
    let r := setup p j pk shares q.2
    PMF.pure (r.1,r.2,s.2)
  else if s.1=.active ∧ q.1≠ThresholdSig.setupOp ∧ ThresholdSig.IsMsg p q.2 then
    (ThresholdSig.signAt p I shares q.2 (Finset.Icc 1 p.n)).map
      (fun ws => (encodeTuple ws,.active,s.2++[q.2]))
  else PMF.pure ([],s)

theorem setup_hidden (p : ThresholdSig.Params) (j : Fin p.n) (pk w : Word) (keys : Fin p.n → Word) :
    setup p j pk (encodeTuple (List.ofFn (SecurityTrace.hidden j keys))) w =
    setup p j pk (encodeTuple (List.ofFn keys)) w := by
  classical
  unfold setup
  split
  · rfl
  · split
    · next L h =>
        split
        · rfl
        · next honest => rw [SecurityTrace.setup_projection _ _ _ h.1 honest]
    · rfl

theorem step_law (p : ThresholdSig.Params) (b : Signature.Params) (S : Impl Signature.sig) (I : Impl ThresholdSig.sig)
    (B : ℕ) (law : Laws p b S I B) (lens : b.msgLens=p.msgLens) (keys : Fin p.n → Key)
    (hk : ∀ i, keys i ∈ (Signature.keyGen b S).support) (j : Fin p.n) (pk : Word)
    (q : Fin 2 × Word) (s : Mode × Log) :
    (handler p b S j pk (encodeTuple (List.ofFn (SecurityTrace.hidden j fun i => (keys i).2)))
      (Signature.signOracle b S none (keys j).2) q s).map (fun r => (r.1,view r.2)) =
      reference p I j pk (encodeTuple (List.ofFn fun i => (keys i).2)) q (view s) := by
  unfold view
  unfold reference handler
  dsimp only
  by_cases init : s.1=.fresh ∧ q.1=ThresholdSig.setupOp
  · rw [if_pos init,if_pos init,PMF.pure_map,setup_hidden]
  · rw [if_neg init,if_neg init]
    by_cases z : s.1=.active ∧ q.1≠ThresholdSig.setupOp ∧ ThresholdSig.IsMsg p q.2
    · rw [if_pos z,if_pos z]
      have e := ThresholdOracleBatch.sign_exchange p b S I B law lens keys hk j q.2 z.2.2 s.2
      have g := congrArg (PMF.map (fun r : List Word × List Word => (encodeTuple r.1,Mode.active,r.2))) e
      simpa only [PMF.map_comp,Function.comp_def] using g
    · rw [if_neg z,if_neg z,PMF.pure_map]

theorem run_law (p : ThresholdSig.Params) (b : Signature.Params) (S : Impl Signature.sig) (I : Impl ThresholdSig.sig)
    (B : ℕ) (law : Laws p b S I B) (lens : b.msgLens=p.msgLens) (keys : Fin p.n → Key)
    (hk : ∀ i, keys i ∈ (Signature.keyGen b S).support) (j : Fin p.n) (pk : Word) (A : Machine 2) :
    A.runWith (reference p I j pk (encodeTuple (List.ofFn fun i => (keys i).2))) (ThresholdSig.paramsWord p) (.fresh,[]) =
      (A.runWith (handler p b S j pk (encodeTuple (List.ofFn (SecurityTrace.hidden j fun i => (keys i).2)))
        (Signature.signOracle b S none (keys j).2)) (ThresholdSig.paramsWord p) (.fresh,[])).map
          (fun r => (r.1,view r.2)) := by
  apply Relay.runWith_stateMap _ _ view _ (A.machine.runOracle A.time _) (Mode.fresh,([] : Log))
  intro q s
  exact (step_law p b S I B law lens keys hk j pk q s).symm

end Foundations.GenericThresholdSig.Adaptive
