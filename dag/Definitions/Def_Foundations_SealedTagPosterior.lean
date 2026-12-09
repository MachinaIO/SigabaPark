import Definitions.Def_Foundations_SealedTagTableTrials
import CslibFrontier.Languages.Probabilistic.RandomOracle

/-! Theorem 9.3. Complete the pad table conditional on the actual admitted
queries. Halting early and malformed requests expose no unused table entry.
A final lookup at an unexposed IV is therefore conditionally uniform. -/
namespace Foundations.SealedTagPosterior
open Cslib SigabaNeo Probability.PMF SealedTagOneSignature SealedTagTrials
open SealedTagTableTrials

abbrev F (v n : ℕ) := BitString v → BitString n
abbrev Cache (v n : ℕ) := BitString v → Option (BitString n)
def cache (v n : ℕ) : List Full → Cache v n
  | [] => fun _ => none
  | r::s => Function.update (cache v n s) (PRF.wordFun v r.iv) (some (PRF.wordFun n r.pad))

noncomputable def dist (v n : ℕ) (_ : BitString v) := uniformOfFintype (BitString n)
noncomputable def completion (v n : ℕ) (s : List Full) :=
  RandomOracle.complete (dist v n) (cache v n s)
noncomputable def relate (v n : ℕ) (s : List Full) :=
  (completion v n s).map (fun f => (f,s))

def entry {v n : ℕ} (s : List Full) (m tag : W) (x : BitString v) (y : BitString n) : Full :=
  ⟨s.length,m,tag,PRF.funWord x,PRF.funWord y⟩
theorem update {v n : ℕ} (s : List Full) (m tag : W) (x : BitString v) (y : BitString n) :
    cache v n (entry s m tag x y::s) = Function.update (cache v n s) x (some y) := by
  simp only [cache,entry,PRF.wordFun_funWord]

noncomputable def atIV {v n : ℕ} (s : List Full) (x : BitString v) :=
  ((cache v n s x).elim (dist v n x) PMF.pure)
noncomputable def lazyOracle (p : MAC.Params) (I : Impl MAC.sig) (km : W) (v n : ℕ)
    (q : Fin 1 × W) (s : List Full) : PMF (W × List Full) :=
  if MAC.IsMsg p q.2 then
    (uniformOfFintype (BitString v)).bind fun x => (MAC.sign p I km q.2).bind fun tag =>
      (atIV (n:=n) s x).map fun y => let r := entry s q.2 tag x y; (packet r,r::s)
  else PMF.pure ([],s)

noncomputable def fixed {v n : ℕ} (p : MAC.Params) (I : Impl MAC.sig) (km : W) (f : F v n)
    (q : Fin 1 × W) (s : List Full) : PMF (W × List Full) :=
  ((uniformOfFintype (BitString v)).map fun x => (x,f x)).bind (fun z => read p I km v n z q s)

noncomputable def eager {v n : ℕ} (p : MAC.Params) (I : Impl MAC.sig) (km : W)
    (q : Fin 1 × W) (z : F v n × List Full) :=
  (fixed p I km z.1 q z.2).map (fun a => (a.1,z.1,a.2))

theorem coordinate {v n : ℕ} (s : List Full) (x : BitString v) (m tag : W) :
    (atIV s x).bind (fun y => (completion v n (entry s m tag x y::s)).map (y,·)) =
      (completion v n s).map (fun f => (f x,f)) := by
  have H := RandomOracle.answer_complete (dist v n) (cache v n s) x
  cases h : cache v n s x with
  | none => simpa only [completion,update,atIV,h,Option.elim_none,RandomOracle.answer_of_none _ _ _ h,
      monad_bind_eq_bind,PMF.bind_map,Function.comp_def] using H
  | some y =>
    have same : Function.update (cache v n s) x (some y)=cache v n s := by
      funext j; by_cases e : j=x <;> simp_all [Function.update_of_ne]
    simpa only [completion,update,atIV,h,Option.elim_some,RandomOracle.answer_of_some _ _ _ _ h,
      monad_bind_eq_bind,PMF.pure_bind,same] using H

theorem step (p : MAC.Params) (I : Impl MAC.sig) (km : W) (v n : ℕ) (q : Fin 1 × W) (s : List Full) :
    (lazyOracle p I km v n q s).bind (fun z => (relate v n z.2).map (z.1,·)) =
      (relate v n s).bind (eager p I km q) := by
  unfold lazyOracle eager fixed
  simp only [relate,PMF.bind_map,PMF.map_bind,Function.comp_def,SealedTagTableTrials.read]
  by_cases hm : MAC.IsMsg p q.2
  · simp only [hm,ite_true,PMF.bind_bind,PMF.bind_map,PMF.map_bind,PMF.map_comp,Function.comp_def]
    conv_rhs => rw [PMF.bind_comm]
    apply congrArg (PMF.bind _)
    funext x
    conv_rhs => simp only [← PMF.bind_pure_comp,Function.comp_def]; rw [PMF.bind_comm]
    apply congrArg (PMF.bind _)
    funext tag
    have H := congrArg (PMF.map (fun z : BitString n × F v n =>
      let r := entry s q.2 tag x z.1; (packet r,z.2,r::s))) (coordinate s x q.2 tag)
    simpa only [PMF.map_bind,PMF.map_comp,Function.comp_def,← PMF.bind_pure_comp,PMF.bind_bind,PMF.pure_bind,entry] using H
  · simp only [hm,ite_false,PMF.bind_const,PMF.pure_bind,PMF.pure_map,PMF.map_comp,Function.comp_def,
      ← PMF.bind_pure_comp,PMF.bind_bind,PMF.pure_bind]

theorem posterior (p : MAC.Params) (I : Impl MAC.sig) (km : W) (v n : ℕ) (A : Machine 1) (w : W) :
    (uniformOfFintype (F v n)).bind (fun f =>
      (A.runWith (fixed p I km f) w []).map (fun z => (z.1,f,z.2))) =
    (A.runWith (lazyOracle p I km v n) w []).bind (fun z => (relate v n z.2).map (z.1,·)) := by
  have H := ProbOracleComp.runWith_simulation _ _ _ (step p I km v n) (A.machine.runOracle A.time w) []
  apply Eq.trans _ H.symm
  simp only [relate,completion,cache,RandomOracle.complete_empty,dist,pi_uniformOfFintype,PMF.bind_map]
  rw [show pi (dist v n)=uniformOfFintype (F v n) from pi_uniformOfFintype]
  apply congrArg (PMF.bind _)
  funext f
  exact ProbOracleComp.runWith_map_state _ _ (fun rows => (f,rows)) (fun _ _ => rfl) _ []

theorem final_read (p : MAC.Params) (I : Impl MAC.sig) (km : W) (v n : ℕ) (A : Machine 1) (w : W)
    (iv : W × List Full → BitString v) (test : W × List Full → BitString n → PMF Bool) :
    (uniformOfFintype (F v n)).bind (fun f =>
      (A.runWith (fixed p I km f) w []).bind (fun z => test z (f (iv z)))) =
    (A.runWith (lazyOracle p I km v n) w []).bind (fun z => (atIV z.2 (iv z)).bind (test z)) := by
  have H := congrArg (fun μ : PMF (W × F v n × List Full) =>
    μ.bind (fun y => test (y.1,y.2.2) (y.2.1 (iv (y.1,y.2.2))))) (posterior p I km v n A w)
  simp only [relate,PMF.bind_bind,PMF.bind_map,Function.comp_def] at H
  rw [H]
  apply congrArg (PMF.bind _)
  funext z
  rw [← show (completion v n z.2).map (fun f => f (iv z))=atIV z.2 (iv z) from pi_map_eval _ _,PMF.bind_map]
  rfl

end Foundations.SealedTagPosterior
