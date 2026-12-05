import Definitions.Def_Foundations_FSConversationInstall
import Definitions.Def_Foundations_SigmaVariableRelay

/-! Complete statement-only proof simulation for fixed-width statement
encodings, with a serialized shared programmable ROM. There is no witness
input to the machine. -/
namespace Foundations.FSStatementSimulator
open SigabaNeo SigabaNeo.Tape.Prog Cslib ROM SigmaProtocol ShamirRoot
open FSProgrammedOutputTape FSConversationInstall FiatShamirROMProgramming
noncomputable def sample (I : SigabaNeo.Impl SigmaProtocol.sig) (pw : Word) (Y h : ℕ) :=
  IDFixedChallengeRelay.publicSampler 0 Y h (SigmaVariableRelay.adapter I pw 0 Y h)

theorem transcript {R : Relation} (p : SigmaProtocol.Params) (I : SigabaNeo.Impl SigmaProtocol.sig) (y : R.Y) :
    (sample I (SigmaProtocol.paramsWord R p) (R.encY y).length p.chalLen).run (encodeTuple [[],R.encY y])=
      (uniformWord p.chalLen).bind fun c => (simulate p I y c).map (fun v => encodeTuple [v.1,c,v.2]) := by
  let Y := (R.encY y).length
  have a := GQTape.save_law [0,Y] (.literal []) (SigmaORView.coins p.chalLen) [[],R.encY y] rfl
  change _=((SigmaORView.coins p.chalLen).M.run []).map _ at a
  rw [SigmaORView.coins_run] at a
  rw [sample,IDFixedChallengeRelay.publicSampler,Machine.run_andThenLin,a,PMF.bind_map]
  apply Probability.PMF.bind_congr_on_support
  intro c hc
  have h := SigmaVariableRelay.run R p I [] c y
  simpa [BitString.length_of_mem_support_uniformList hc] using h

def input (y : Word) (s : ROM.State) := encodeTuple (encodeTuple [[],y]::tail y s)
def limit (N time : ℕ) := N+2*time+1
noncomputable def host (M : Machine) (N : ℕ) :=
  (Carry.onFirst M N).andThenLin (FSConversationInstall.machine (limit N M.time)).M

theorem law {R : Relation} (p : SigmaProtocol.Params) (I : SigabaNeo.Impl SigmaProtocol.sig) (Y N : ℕ) (y : R.Y)
    (hy : (R.encY y).length=Y) (s : ROM.State) (hi : (input (R.encY y) s).length≤N) :
    (host (sample I (SigmaProtocol.paramsWord R p) Y p.chalLen) N).run (input (R.encY y) s) =
      (simulated p I y s (R.encY y)).map packed := by
  subst Y
  let Y := (R.encY y).length
  let M := sample I (SigmaProtocol.paramsWord R p) Y p.chalLen
  let S := FSConversationInstall.machine (limit N M.time)
  let target (tr : Word) := S.M.run (encodeTuple (tr::tail (R.encY y) s))
  let w := encodeTuple [[],R.encY y]
  have hr : (host M N).run (input (R.encY y) s)=(M.run w).bind target := by
    rw [host,Machine.run_andThenLin,input,encodeTuple_cons,Carry.run_onFirst M N w (encodeTuple (tail (R.encY y) s)) hi,PMF.bind_map]
    apply congrArg (PMF.bind (M.run w))
    funext tr
    simp only [target,encodeTuple_cons,Function.comp_apply,S]
  rw [hr,show M.run w=_ from transcript p I y,PMF.bind_bind,simulated,PMF.map_bind]
  apply Probability.PMF.bind_congr_on_support
  intro c hc
  rw [PMF.bind_map,PMF.map_comp,←PMF.bind_pure_comp]
  apply Probability.PMF.bind_congr_on_support
  intro tz ht
  apply FSConversationInstall.run
  have mem : encodeTuple [tz.1,c,tz.2] ∈ (M.run w).support := by
    rw [show M.run w=_ from transcript p I y]
    exact (PMF.mem_support_bind_iff ..).mpr ⟨c,hc,(PMF.mem_support_map_iff ..).mpr ⟨tz,ht,rfl⟩⟩
  have htr := MLoop.length_le_time_of_mem_run M w _ mem
  simp only [input,encodeTuple_cons,Turing.MultiTapeTM.length_frame,List.length_append] at hi htr ⊢
  dsimp only [limit];omega

theorem host_cost (M : Machine) (N : ℕ) :
    (host M N).cost ≤ 500000*(Carry.onFirstFactor N*M.cost)*
      (500000^2*(GGMHM.KM*(10000*(limit N M.time+1))^2)^3) := by
  apply (Machine.cost_andThenLin_le_mul ..).trans
  gcongr
  · exact Carry.cost_onFirst_le ..
  · exact FSConversationInstall.cost ..

end Foundations.FSStatementSimulator
