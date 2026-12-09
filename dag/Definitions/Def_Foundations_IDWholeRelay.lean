import Definitions.Def_Foundations_IDSessionHandler
import Definitions.Def_Foundations_InlineForward
/-! # Compiling a session interpreter around the original oracle adversary
Each physical handler runs two supplied closed machines and can make one
stateful external call. The relay returns control to the original machine
after every handler, until its original clock expires. -/
namespace Foundations.IDWholeRelay
open SigabaNeo Cslib Turing EtMR ElGamalM MRoutine IDSessionHandler
abbrev W := List Bool
structure Ports (n m : ℕ) where
  carrier : Machine
  pre : Fin n → Machine
  post : Fin n → Machine
  preFit : ∀ o,(pre o).tapes≤carrier.tapes
  postFit : ∀ o,(post o).tapes≤carrier.tapes
  port : Fin n → Fin m
  limit : ℕ
  stateCap : ℕ
noncomputable def family {n m : ℕ} (p : Ports n m) (T : ℕ) (o : Fin n) :=
  IDSessionHandler.machine p.carrier (p.pre o) (p.post o) (p.preFit o) (p.postFit o) (p.port o) T p.stateCap p.limit
noncomputable def clock {n m : ℕ} (p : Ports n m) (T : ℕ) := ∑ o,(family p T o).time
noncomputable def wrapper {n m : ℕ} (p : Ports n m) (A : Machine n) (ws : W) (L : ℕ) :=
  InlineFwd.fwdMachine (family p A.time) A ws (clock p A.time) L
theorem run {n m : ℕ} {σ τ : Type} (p : Ports n m) (A : Machine n) (L : ℕ)
    (O : Fin m × W → StateT τ PMF W) (enc : σ → W) (inv : σ → Prop)
    (ask : Fin n → W → σ → Option W) (joint : Fin n × W → StateT (σ × τ) PMF W)
    (width : ∀ s,inv s → (enc s).length≤p.stateCap)
    (pre : ∀ o q s,q.length≤A.time → inv s → (p.pre o).run (encodeTuple [q,enc s])=
      PMF.pure (IDRequestRoute.optionWord (ask o q s)))
    (post : ∀ o q s t,q.length≤A.time → inv s →
      serve (p.post o) (p.port o) p.limit q (enc s) (ask o q s) O t=
        (joint (o,q) (s,t)).map fun a => ((a.1,enc a.2.1),a.2.2))
    (bounded : ∀ o q s t,q.length≤A.time → inv s → ∀ a∈(joint (o,q) (s,t)).support, inv a.2.1 ∧ a.1.length≤L)
    (s : σ) (valid : inv s) (x : W) (t : τ) :
    (wrapper p A (enc s) L).runWith O x t=(A.runWith joint x (s,t)).map (fun a => (a.1,a.2.2)) := by
  apply InlineFwd.runWith_fwdMachine (family p A.time) A (enc s) _ L O enc inv joint _ _ bounded s valid rfl
  · intro o
    exact Finset.single_le_sum (fun k _ => Nat.zero_le ((family p A.time k).time)) (Finset.mem_univ o)
  · intro o q s hq valid
    have h := IDSessionHandler.runs p.carrier (p.pre o) (p.post o) (p.preFit o) (p.postFit o) (p.port o)
      A.time p.stateCap p.limit q (enc s) hq (width s valid) (ask o q s) (pre o q s hq valid) O
    simpa only [family,post o q s _ hq valid,PMF.map_comp,Function.comp_def] using h
end Foundations.IDWholeRelay
