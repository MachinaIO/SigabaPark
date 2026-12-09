import Definitions.Def_Foundations_IDRepeatedHost
import Definitions.Def_Foundations_SchnorrIDC_SimOracle
/-! # Coupling the selected native verifier across the entire adversary run
The selected slot uses the ordinary eavesdropping ID oracle for transcripts,
begin, open and finish. All other slots are played locally. The equality
includes the adversary output, every live local verifier and the external
verifier's win flag, for arbitrary adaptively interleaved or malformed queries. -/
namespace Foundations.IDRepeatedHost
open SigabaNeo Cslib
private theorem erase_upd {r : ℕ} (f : Store r) (i j : Fin r) (x : ID.GameState) (ne : i≠j) :
    Function.update (Function.update f i x) j {}=Function.update (Function.update f j {}) i x := by
  funext k
  by_cases a : k=i <;> by_cases b : k=j <;> simp_all [Function.update_apply]
private theorem begin_upd {r : ℕ} (f : Store r) (j : Fin r) :
    Function.update (fun i => beginSlot (Function.update f j {} i)) j {}=
    Function.update (fun i => beginSlot (f i)) j {} := by
  funext i;by_cases e : i=j <;> simp_all [Function.update_apply]

theorem step {r : ℕ} (j : Fin r) (p : ID.Params) (I : Impl ID.sig) (vk sk : W) (q : Fin 4 × W)
    (s : State r) (hs : Sync s) :
    embedded j p I vk sk q (mark j s)=(host p I vk sk q s).map fun a => (a.1,mark j a.2) := by
  rcases s with ⟨b,ss⟩
  unfold embedded host
  dsimp only [mark]
  by_cases h0 : q.1=0
  · simp only [h0,if_true]
    cases b
    · have pre := hs j
      simp only at pre
      simp [single,ID.oracle,ID.Attack.eavesdropping,pre,IDTranscript.transcript,PMF.map_comp,Function.comp_def,mark]
    · simp [mark]
  · simp only [h0,if_false]
    by_cases h1 : q.1=1
    · simp [h1,single,ID.oracle,PMF.pure_map,mark,begin_upd];rfl
    · simp only [h1,if_false]
      cases b
      · simp [mark]
      · simp only [ite_true,Bool.true_eq,if_true]
        cases e : readSlot (r:=r) q.2 with
        | none => simp [mark]
        | some a =>
          rcases a with ⟨i,msg⟩
          by_cases eq : i=j
          · subst i;simp [mark,PMF.map_comp,Function.comp_def,Function.update_idem]
          · simp [eq,mark,PMF.map_comp,Function.comp_def,erase_upd _ _ _ _ eq,Function.update_of_ne eq,
               Function.update_of_ne (Ne.symm eq)]

theorem coupling {r : ℕ} (j : Fin r) (p : ID.Params) (I : Impl ID.sig) (vk sk : W)
    (A : Machine 4) (input : W) :
    A.runWith (embedded j p I vk sk) input (mark j (initial r))=
      (A.runWith (host p I vk sk) input (initial r)).map (fun a => (a.1,mark j a.2)) :=
  SchnorrID.runWith_stateMap_inv _ _ (mark j) Sync (step j p I vk sk) (invariant p I vk sk)
    (A.machine.runOracle A.time input) _ (fun _ => rfl)
end Foundations.IDRepeatedHost
