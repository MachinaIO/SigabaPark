import Definitions.Def_Foundations_SigmaSessionFiberQueue
import Definitions.Def_Foundations_SigmaReplayFixedWidth
import CslibFrontier.Probability.PMF.Expect

/-! Discharge the stochastic replay condition from deterministic executions
of the frozen-coin recorder on the original and updated challenge tapes. -/
set_option maxHeartbeats 1200000
namespace Foundations.SigmaReplaySelectedKernel
open SigabaNeo Cslib SigmaReplayClosedQueue SigmaReplayClosedSplice SigmaReplayRecord SigmaSessionFiber SigmaSchedule
abbrev Word := List Bool
abbrev Chal (n : ℕ) := Fin n → Bool
structure Config where
  B : ℕ
  h : ℕ
  g : ℕ
  n : ℕ
  u : ℕ
  r : ℕ
  w : ℕ
  clock : ℕ
  j : ℕ
  cap : ℕ
  Q : Machine
  E : Machine
noncomputable def solver (x : Config) := (SigmaReplayFrozen.stage x.g x.n x.u x.h x.r x.w x.Q x.E).M
noncomputable def machine (x : Config) := SigmaReplayFixedWidth.backend (x.w+1) (solver x)
noncomputable def params (x : Config) : Params :=
  ⟨⟨x.h,x.j,x.cap,machine x⟩,x.B,x.w,x.clock⟩
abbrev TapeOf (x : Config) := Tape (Chal x.h) x.B
structure Layout (x : Config) where
  coins : Fin x.B → Word
  full : TapeOf x → Word
  pre : TapeOf x → Fin x.B → Word
  post : TapeOf x → Fin x.B → Word
  coinsLen : ∀ j,(coins j).length=x.g
  fullLen : ∀ t,(full t).length=x.n
  old : ∀ t j,pre t j++List.ofFn (t j)++post t j=full t
  fresh : ∀ t j c,pre t j++List.ofFn c++post t j=full (Function.update t j c)
  cap : x.g≤x.cap ∧ x.n≤x.cap ∧ x.h≤x.cap
  jobLen : ∀ t j,(job (coins j) (pre t j) (List.ofFn (t j)) (post t j)).length=x.j
  injective : Function.Injective (fun k : TapeOf x × Fin x.B => job (coins k.2) (pre k.1 k.2) (List.ofFn (k.1 k.2)) (post k.1 k.2))
def enc {x} (l : Layout x) : TapeOf x × Fin x.B ↪ Word := ⟨_,l.injective⟩
structure Recorder (x : Config) (l : Layout x) where
  selected : TapeOf x → Fin x.B → Bool
  key : TapeOf x → Fin x.B → Word
  reply : TapeOf x → Fin x.B → Word
  common : ∀ t j c,key (Function.update t j c) j=key t j
  keyLen : ∀ t j,(key t j).length=x.u
  repLen : ∀ t j,(reply t j).length=x.r
  record : ∀ t j,x.Q.run (encodeTuple [l.coins j,l.full t])=
    PMF.pure (encodeTuple (fields (selected t j) (key t j) (List.ofFn (t j)) (reply t j)))
  extractWidth : ∀ t j c,∀ y∈(x.E.run (req (key t j) (List.ofFn (t j)) (reply t j) (List.ofFn c)
    (reply (Function.update t j c) j))).support,y.length=x.w
theorem hit (b : Bool) (w : ℕ) (D : PMF Word) :
    ((((if b then D.map (true::·) else PMF.pure (false::List.replicate w false)).map SigmaReplayClosedQueue.read).map Prod.fst) true).toReal =
      if b then 1 else 0 := by
  cases b
  · simp only [Bool.false_eq_true,ite_false,PMF.pure_map]
    change ((PMF.pure false : PMF Bool) true).toReal=0
    simp
  · simp only [ite_true,PMF.map_comp]
    change ((D.map (Function.const Word true)) true).toReal=1
    rw [PMF.map_const];simp
theorem indicator {h : ℕ} (b d : Bool) (k l : Word) (old fresh : Chal h)
    (yes : b=true) (sameKey : l=k) :
    (if ok b d k l (List.ofFn old) (List.ofFn fresh) then (1:ℝ) else 0)=
      if fresh≠old ∧ d then 1 else 0 := by
  subst b;subst l
  cases d <;> by_cases eq : fresh=old <;> simp_all [SigmaReplayRecord.ok,eq_comm]
def wire {x} (l : Layout x) (t : TapeOf x) (i : Fin x.B) (c : Chal x.h) :=
  args (l.coins i) (l.pre t i) (List.ofFn (t i)) (l.post t i) (List.ofFn c)
noncomputable def dist (D : PMF Word) := (((D.map SigmaReplayClosedQueue.read).map Prod.fst) true).toReal
theorem normal {w : ℕ} {F : Machine} (x : Word) (b : Bool) (D : PMF Word)
    (length : ∀ z∈D.support,z.length=w)
    (run : F.run x=if b then D.map (true::·) else PMF.pure (false::List.replicate w false)) :
    dist ((SigmaReplayFixedWidth.backend (w+1) F).run x)=if b then 1 else 0 := by
  have cut := SigmaReplayFixedWidth.idem (w+1) F x (by
    intro y hy
    rw [run] at hy
    split at hy
    · obtain ⟨z,hz,rfl⟩ := (PMF.mem_support_map_iff ..).mp hy;exact congrArg (·+1) (length z hz)
    · obtain rfl := (PMF.mem_support_pure_iff ..).mp hy;simp)
  exact (congrArg dist (cut.trans run)).trans (hit b w D)
theorem single (x : Config) (l : Layout x) (R : Recorder x l) (t : TapeOf x) (i : Fin x.B)
    (c : Chal x.h) (yes : R.selected t i=true) :
    dist ((machine x).run (wire l t i c))=if c≠t i ∧ R.selected (Function.update t i c) i then 1 else 0 := by
  let t' := Function.update t i c
  let old := List.ofFn (t i)
  have new := R.record t' i
  have atI : t' i=c := Function.update_self ..
  rw [atI] at new
  have run := SigmaReplayFrozen.run x.g x.n x.u x.h x.r x.w x.Q x.E (l.coins i) (l.full t) (l.full t') old (List.ofFn c)
    (R.key t i) (R.key t' i) old (List.ofFn c) (R.reply t i) (R.reply t' i)
    (R.selected t i) (R.selected t' i) (l.coinsLen i) (l.fullLen _) (l.fullLen _) List.length_ofFn List.length_ofFn
    (R.keyLen ..) (R.keyLen ..) List.length_ofFn List.length_ofFn (R.repLen ..) (R.repLen ..) (R.record t i) new (R.extractWidth t i c)
  have arg : wire l t i c=encodeTuple [l.coins i,l.full t,l.full t',old,List.ofFn c] := by
    simp only [wire,args,old,l.old,l.fresh,t']
  let D := x.E.run (req (R.key t i) old (R.reply t i) (List.ofFn c) (R.reply t' i))
  let b := ok (R.selected t i) (R.selected t' i) (R.key t i) (R.key t' i) old (List.ofFn c)
  have canonical : (solver x).run (wire l t i c)=if b then D.map (true::·) else PMF.pure (false::List.replicate x.w false) :=
    (congrArg (solver x).run arg).trans run
  exact (normal (wire l t i c) b D (R.extractWidth t i c) canonical).trans
    (indicator (R.selected t i) (R.selected t' i) (R.key t i) (R.key t' i) (t i) c yes (R.common t i c))

theorem average (h j n : ℕ) (F : Machine) (coins pre old post : Word) (hj : (job coins pre old post).length=j)
    (hc : coins.length≤n) (hp : pre.length≤n) (ho : old.length≤n) (ht : post.length≤n) (hh : h≤n) :
    dist ((SigmaReplayClosedSplice.trial h j n F).run (job coins pre old post)) =
      avg (fun c : Chal h => dist (F.run (args coins pre old post (List.ofFn c)))) := by
  apply (congrArg dist (SigmaReplayClosedSplice.run h j n F coins pre old post hj hc hp ho ht hh)).trans
  simp only [dist,PMF.map_bind]
  change ((((Probability.PMF.uniformOfFintype (Chal h)).map List.ofFn).bind _) true).toReal=_
  rw [PMF.bind_map,Probability.PMF.toReal_uniformOfFintype_bind_apply]
  rfl

private theorem asKernel (p : Params) (word : Word) : (((kernel p word).map Prod.fst) true).toReal=
    dist ((SigmaReplayClosedSplice.trial p.base.h p.base.j p.base.n p.base.R).run word) := rfl
theorem density (x : Config) (l : Layout x) (R : Recorder x l) :
    SigmaSessionFiberQueue.retryLaw (params x) R.selected (enc l) := by
  intro t i yes
  rw [asKernel]
  simp only [params,enc,Function.Embedding.coeFn_mk]
  have n := congrArg List.length (l.old t i)
  simp only [List.length_append,List.length_ofFn,l.fullLen] at n
  have whole : (l.full t).length=x.n := l.fullLen t
  have a := average x.h x.j x.cap (machine x) (l.coins i) (l.pre t i) (List.ofFn (t i)) (l.post t i) (l.jobLen t i)
    ((l.coinsLen i).le.trans l.cap.1) (by have := l.cap.2.1;omega) (by simpa using l.cap.2.2)
    (by have := l.cap.2.1;omega) l.cap.2.2
  have paid := avg_congr (fun c => single x l R t i c yes)
  simp only [wire] at paid
  exact a.trans paid
end Foundations.SigmaReplaySelectedKernel
