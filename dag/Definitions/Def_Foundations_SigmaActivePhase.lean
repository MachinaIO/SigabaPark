import Definitions.Def_Foundations_SigmaActiveTick
import Definitions.Def_Foundations_SigmaActiveRetirement

/-! # Capturing the original active game's probing phase
Opening the impersonation phase erases the private prover bank. The original
five-channel configuration and all unused private bits resume unchanged. -/
namespace Foundations.SigmaActivePhase
open SigabaNeo Cslib Turing StopSim SigmaNativeProbeCapture SigmaActiveFiveGame
open SigmaActiveTick (Cfg eval)
abbrev Word := List Bool
abbrev State := ID.GameState
def before (ss : Bank) : State := {provers:=ss}
def after : State := {impersonating:=true}
def erase (s : State) : State := {s with provers:=[]}

theorem post_step (p : ID.Params) (I : Impl ID.sig) (vk sk : Word) (q : Fin 5 × Word)
    (s : State) (on : s.impersonating=true) :
    (active p I vk sk q s).map (fun a => (a.1,erase a.2))=active p I vk sk q (erase s) := by
  obtain ⟨j,w⟩ := q
  fin_cases j <;> simp [active,ID.oracle,ID.Attack.active,ID.Attack.channels,erase,on,
    ID.mayOpenVerifier,ID.GameState.attemptPending,PMF.pure_map,PMF.map_comp,Function.comp_def]
  all_goals try (split <;> simp_all [PMF.pure_map,PMF.map_comp,Function.comp_def])
  all_goals generalize dsEq : decodeArgs 2 w = ds
  all_goals rcases ds with _|⟨_|⟨i,_|⟨z,_|⟨_,_⟩⟩⟩⟩ <;> simp_all [PMF.pure_map,PMF.map_comp,Function.comp_def]
  all_goals cases ix : ID.decodeIndex _ <;> simp_all [PMF.pure_map,PMF.map_comp,Function.comp_def]
  all_goals rename_i j
  all_goals cases st : s.verifiers[j]?.getD none <;> simp_all [PMF.pure_map,PMF.map_comp,Function.comp_def]

theorem post_on (p : ID.Params) (I : Impl ID.sig) (vk sk : Word) (q : Fin 5 × Word)
    (s : State) (on : s.impersonating=true) (v) (hv : v∈(active p I vk sk q s).support) :
    v.2.impersonating=true := by
  unfold active ID.oracle at hv
  repeat' split at hv
  all_goals first | obtain rfl := (PMF.mem_support_pure_iff ..).mp hv | obtain ⟨_,_,rfl⟩ := (PMF.mem_support_map_iff ..).mp hv
  all_goals first | exact on | rfl

theorem post (A : Machine 5) (x : Word) (p : ID.Params) (I : Impl ID.sig) (vk sk : Word)
    (bs : Word) (cfg : Cfg A x) (s : State) (on : s.impersonating=true) :
    eval A x (active p I vk sk) ID.GameState.won bs cfg s =
      eval A x (active p I vk sk) ID.GameState.won bs cfg (erase s) := by
  induction bs generalizing cfg s with
  | nil => rfl
  | cons b bs ih =>
    simp only [eval]
    split
    · rfl
    · split
      · exact ih _ _ on
      · rename_i q recv
        rw [←post_step p I vk sk _ s on,PMF.bind_map]
        apply Probability.PMF.bind_congr_on_support
        intro v hv
        exact ih _ v.2 (post_on p I vk sk _ s on v hv)

theorem private_step (p : ID.Params) (I : Impl ID.sig) (vk sk : Word)
    (j : Fin 2) (w : Word) (ss : Bank) :
    active p I vk sk (j.castLE (by decide),w) (before ss)=
      (SigmaActiveRetirement.direct p I sk (j,w) ss).map (fun v => (v.1,before v.2)) := by
  fin_cases j <;> simp [active,ID.oracle,ID.Attack.active,ID.Attack.channels,SigmaActiveRetirement.direct,before,
    PMF.pure_map,PMF.map_comp,Function.comp_def]
  generalize decodeArgs 2 w = ds
  rcases ds with _|⟨_|⟨i,_|⟨c,_|⟨a,as⟩⟩⟩⟩ <;> simp [PMF.pure_map]
  cases ix : ID.decodeIndex i with
  | none => simp
  | some j => cases hslot : ss[j]?.getD none <;> simp [hslot,PMF.map_comp,PMF.pure_map,Function.comp_def]

theorem ignored (p : ID.Params) (I : Impl ID.sig) (vk sk : Word) (j : Fin 5)
    (high : 2<j.val) (w : Word) (ss : Bank) :
    active p I vk sk (j,w) (before ss)=PMF.pure ([],before ss) := by
  fin_cases j <;> simp [active,ID.oracle,ID.Attack.active,ID.Attack.channels,ID.mayOpenVerifier,
    before,List.getD] at high ⊢
  generalize decodeArgs 2 w = ds
  rcases ds with _|⟨_|⟨i,_|⟨z,_|⟨_,_⟩⟩⟩⟩ <;> simp
  cases ID.decodeIndex i <;> rfl

noncomputable def rest (A : Machine 5) (p : ID.Params) (I : Impl ID.sig) (vk sk : Word) :
    Option (SigmaNativeFinalResume.Saved A) → PMF Bool
  | none => PMF.pure false
  | some s => eval A s.input (active p I vk sk) ID.GameState.won s.bits s.cfg after

theorem splitAtBegin (A : Machine 5) (x : Word) (p : ID.Params) (I : Impl ID.sig) (vk sk : Word)
    (bits : Word) (cfg : Cfg A x) (ss : Bank) :
    eval A x (active p I vk sk) ID.GameState.won bits cfg (before ss)=
      (ProbOracleComp.runWith (SigmaActiveRetirement.direct p I sk) (scan A x bits cfg) ss).bind
        (fun v => rest A p I vk sk v.1) := by
  induction bits generalizing cfg ss with
  | nil => simp [eval,scan,ProbOracleComp.runWith_pure,rest,before]
  | cons b bs ih =>
    simp only [eval,scan]
    cases hc : cfg.tapes.state with
    | none => simp [ProbOracleComp.runWith_pure,rest,before]
    | some q =>
      simp only
      cases he : stepO A.machine cfg q b with
      | inl c => simpa only [he] using ih c ss
      | inr pair =>
        obtain ⟨⟨j,w⟩,recv⟩ := pair
        simp only [he]
        split
        next eq =>
          subst j
          simp only [ProbOracleComp.runWith_pure,PMF.pure_bind,rest]
          change (PMF.pure ([],{before ss with impersonating:=true})).bind _=_
          rw [PMF.pure_bind]
          exact post A x p I vk sk bs _ _ rfl
        next ne =>
          split
          next low =>
            let i : Fin 2 := ⟨j.val,low⟩
            rw [show active p I vk sk (j,w) (before ss)=_ from private_step p I vk sk i w ss,
              ProbOracleComp.runWith_bind,ProbOracleComp.runWith_query,PMF.bind_bind,PMF.bind_map]
            exact congrArg (PMF.bind _) (funext fun v => ih (recv v.1) v.2)
          next high =>
            have gt : 2<j.val := by have h : j.val≠2 := fun e => ne (Fin.ext e);omega
            rw [ignored p I vk sk j gt w ss,PMF.pure_bind]
            exact ih _ _
theorem game (p : ID.Params) (I : Impl ID.sig) (vk sk : Word) (A : Machine 5) :
    SigmaOrPublicForkEvent.activeWin p I vk sk A =
      (sampled A (IDClosedRewind.input p vk) (SigmaActiveRetirement.direct p I sk)).bind (rest A p I vk sk) := by
  unfold SigmaOrPublicForkEvent.activeWin sampled view
  rw [SigmaActiveTick.sampled,PMF.bind_bind]
  apply congrArg (PMF.bind _)
  funext bits
  rw [PMF.bind_map]
  exact splitAtBegin A _ p I vk sk bits _ []
end Foundations.SigmaActivePhase
