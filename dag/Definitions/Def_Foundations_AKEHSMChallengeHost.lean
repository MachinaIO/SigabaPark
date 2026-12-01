import Definitions.Def_Foundations_AKEHSMPrequery

/-! # Erasing the HSM prequery monitor for a clocked Chapter 21 scheduler
The uninstrumented interface issues a fresh encryption on each encryption
action. An HSM signing request and ordinary application traffic call the
underlying reply kernel directly. The adversary observes exactly the same
answers with and without the prequery monitor.
-/
namespace Foundations.AKEHSMChallengeHost
open SigabaNeo Cslib AKEPartner AKEHSMPrequery
variable {S : Type} {ports : ℕ}

noncomputable def raw (p : PKE.Params) (I : Impl PKE.sig) (plan : Query ports → S → Action)
    (reply : Query ports → Option W → S → PMF (W × S)) (q : Query ports) (s : S) :=
  match plan q s with
  | .ordinary | .sign _ => reply q none s
  | .encrypt pk D => D.bind fun m => (PKE.enc p I pk m).bind fun c => reply q (some c) s

theorem projection (p : PKE.Params) (I : Impl PKE.sig) (four : Bool) (error : W)
    (plan : Query ports → S → Action) (reply : Query ports → Option W → S → PMF (W × S))
    (q : Query ports) (s : Monitor S) :
    (oracle p I four error plan reply q s).map (fun z => (z.1,z.2.state))=raw p I plan reply q s.state := by
  cases h : plan q s.state <;> simp only [oracle,raw,h,PMF.map_bind,PMF.map_comp,Function.comp_def]
  all_goals simp only [show (fun z : W × S => (z.1,z.2))=id from rfl,PMF.map_id]

theorem game (p : PKE.Params) (I : Impl PKE.sig) (four : Bool) (error : W)
    (plan : Query ports → S → Action) (reply : Query ports → Option W → S → PMF (W × S))
    (A : Machine ports) (input : W) (s : S) :
    A.runWith (raw p I plan reply) input s=
      (A.runWith (oracle p I four error plan reply) input ({state:=s} : Monitor S)).map
        (fun z => (z.1,z.2.state)) :=
  Relay.runWith_stateMap _ _ Monitor.state (fun q t => (projection _ _ _ _ _ _ q t).symm)
    (A.machine.runOracle A.time input) ({state:=s} : Monitor S)

end Foundations.AKEHSMChallengeHost
