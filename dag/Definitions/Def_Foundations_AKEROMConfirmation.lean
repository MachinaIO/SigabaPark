import Definitions.Def_Foundations_AKEConfirmation
import CslibFrontier.Probability.PMF.Bind

/-! # Splitting the AKE5 random-oracle key and both confirmation words
At a fresh hash point the shared ROM samples the session key and both
confirmation words independently. The adaptive bound holds for either hidden
confirmation word even when the session key and the opposite word are given
to the client before it starts. Reusing a programmed coordinate returns the
same triple.
-/
namespace Foundations.AKEROMConfirmation
open SigabaNeo Cslib AKEPartner AKEConfirmation

structure Blocks where
  session : W
  first : W
  second : W

def splitWord (m n : ℕ) (w : W) : Blocks :=
  ⟨w.take m,(w.drop m).take n,((w.drop m).drop n)⟩

theorem split {α : Type} (m n : ℕ) (p : ROM.Params) (s : ROM.State) (x : W)
    (fits : x.length≤p.maxInput) (fresh : s.table.lookup x=none) (width : p.outLen=m+(n+n))
    (K : Blocks → PMF α) :
    (ROM.hash p false x s).bind (fun r => K (splitWord m n r.1))=
    (uniformWord m).bind (fun k => (uniformWord n).bind (fun a => (uniformWord n).bind
      (fun b => K ⟨k,a,b⟩))) := by
  rw [ROM.hash_fresh _ _ _ _ fits fresh,PMF.bind_map,width]
  change ((uniformWord (m+(n+n))).bind fun w => K ⟨w.take m,(w.drop m).take n,(w.drop m).drop n⟩)=_
  rw [BitString.uniformList_bind_split m (n+n) (fun k rest => K ⟨k,rest.take n,rest.drop n⟩)]
  congr 1;funext k
  exact BitString.uniformList_bind_split n n (fun a b => K ⟨k,a,b⟩)

noncomputable def tryTag {ports : ℕ} {S : Type} (O : Q ports → StateT S PMF W)
    (action : Q ports → S → Action) (A : Machine ports) (s : S)
    (input : W → W → W) (second : Bool) (v : Blocks) :=
  if second then score O action A (input v.session v.first) v.second s
  else score O action A (input v.session v.second) v.first s

theorem fresh_bound {ports : ℕ} {S : Type} (O : Q ports → StateT S PMF W)
    (action : Q ports → S → Action) (A : Machine ports) (s : S) (input : W → W → W)
    (p : ROM.Params) (table : ROM.State) (x : W) (m n : ℕ) (second : Bool)
    (fits : x.length≤p.maxInput) (fresh : table.table.lookup x=none) (width : p.outLen=m+(n+n)) :
    ((ROM.hash p false x table).bind (fun r => tryTag O action A s input second (splitWord m n r.1))) true ≤
      (A.time : ENNReal)*((1:ENNReal)/2^n) := by
  rw [split m n p table x fits fresh width]
  apply Probability.PMF.bind_apply_le_on_support
  intro k _
  cases second
  · simp only [tryTag,Bool.false_eq_true,ite_false]
    rw [PMF.bind_comm]
    exact Probability.PMF.bind_apply_le_on_support _ (fun i _ => blind_bound O action A (input k i) s n)
  · simp only [tryTag,ite_true]
    exact Probability.PMF.bind_apply_le_on_support _ (fun i _ => blind_bound O action A (input k i) s n)

end Foundations.AKEROMConfirmation
