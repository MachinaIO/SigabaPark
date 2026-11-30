import Definitions.Def_Foundations_SigChallengeIDKeyedGames
import Definitions.Def_Foundations_MACChallengeIDTrace
import Definitions.Def_Foundations_Impl_SchnorrID_Split

/-! # Extracting an accepting verifier completion from a full active run

The identification adversary may return any output, including the empty
word. The extraction records the transition of the challenger's win bit,
retains the corresponding challenge and response, and preserves the exact
joint law of the adversary output, session state and replay flag.
-/
namespace Foundations.SigChallengeIDExtraction
open SigabaNeo Cslib MACChallengeIDTrace
abbrev W := List Bool
abbrev Pair := W × W
abbrev State := Trace × Option Pair

noncomputable def pending (req : W) (s : ID.GameState) : Option Pair := do
  let [idx,z] ← decodeArgs 2 req | none
  let i ← ID.decodeIndex idx
  let (c,true) ← s.verifiers.getD i none | none
  return (c,z)

noncomputable def capture (s : State) (g : ID.GameState) (req : W) : Option Pair :=
  if !s.1.game.won && g.won then pending req s.1.game else s.2

noncomputable def oracle (p : ID.Params) (I : Impl ID.sig) (atk : ID.Attack) (vk sk : W)
    (q : Fin atk.channels.length × W) (s : State) : PMF (W × State) :=
  (handle p I atk vk sk q s.1).map fun x => (x.1,x.2,capture s x.2.game q.2)

noncomputable def experiment (p : ID.Params) (I : Impl ID.sig) (atk : ID.Attack)
    (A : Machine atk.channels.length) :=
  (ID.gen p I).bind fun k => A.runWith (oracle p I atk k.1 k.2)
    (encodeTuple [ID.paramsWord p,if atk.givesVk then k.1 else []]) (({} : Trace),none)

theorem projection (p : ID.Params) (I : Impl ID.sig) (atk : ID.Attack)
    (A : Machine atk.channels.length) :
    MACChallengeIDTrace.experiment p I atk A =
      (experiment p I atk A).map (fun x => (x.1,x.2.1)) := by
  rw [MACChallengeIDTrace.experiment,experiment,PMF.map_bind]
  congr 1;funext k
  apply Relay.runWith_stateMap (oracle p I atk k.1 k.2) _ Prod.fst _ _ (({} : Trace),none)
  intro q s
  simp [oracle,PMF.map_comp,Function.comp_def]
  exact (PMF.map_id _).symm

theorem first_win (p : ID.Params) (I : Impl ID.sig) (atk : ID.Attack)
    (vk sk req : W) (op : Fin 6) (s : ID.GameState) (x : W × ID.GameState)
    (hx : x ∈ (ID.oracle p I atk vk sk (op,req) s).support)
    (old : s.won=false) (new : x.2.won=true) :
    ∃ c z, pending req s=some (c,z) ∧ encBit true ∈ (ID.verify2 p I vk c z).support := by
  fin_cases op <;> simp (config:={decide:=true}) only [ID.oracle,Prod.fst,Prod.snd,ite_true,ite_false] at hx
  all_goals unfold pending
  all_goals repeat' split at hx
  all_goals first
    | obtain ⟨r,hr,rfl⟩ := (PMF.mem_support_map_iff ..).1 hx
    | obtain rfl := (PMF.mem_support_pure_iff ..).1 hx
  all_goals try exact False.elim (Bool.noConfusion (old.symm.trans new))
  all_goals simp_all
  all_goals first | assumption | aesop

def Good (p : ID.Params) (I : Impl ID.sig) (vk : W) (s : State) : Prop :=
  s.1.game.won=true → ∃ c z, s.2=some (c,z) ∧ encBit true ∈ (ID.verify2 p I vk c z).support

theorem supported (p : ID.Params) (I : Impl ID.sig) (atk : ID.Attack) (vk sk input : W)
    (A : Machine atk.channels.length) : ∀ x ∈ (A.runWith (oracle p I atk vk sk)
      input (({} : Trace),none)).support, Good p I vk x.2 := by
  apply Split.support_runWith_inv _ (Good p I vk) _ _ _ (by simp [Good,ID.GameState.won])
  intro q s hs x hx
  obtain ⟨z,hz,rfl⟩ := (PMF.mem_support_map_iff ..).1 hx
  obtain ⟨r,hr,rfl⟩ := (PMF.mem_support_map_iff ..).1 hz
  intro win
  change r.2.won=true at win
  by_cases old : s.1.game.won=true
  · obtain ⟨c,z,eq,acc⟩ := hs old
    exact ⟨c,z,by simpa [capture,old] using eq,acc⟩
  · have hh := Bool.eq_false_iff.mpr old
    obtain ⟨c,z,eq,acc⟩ := first_win p I atk vk sk q.2 _ s.1.game r hr hh win
    exact ⟨c,z,by simpa [capture,hh,record,win] using eq,acc⟩

end Foundations.SigChallengeIDExtraction
