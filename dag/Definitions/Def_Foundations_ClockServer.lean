import Definitions.Def_Foundations_ClockDecision
import Definitions.Def_Foundations_ClockRouting
import Definitions.Def_Foundations_CounterOnline
/-! Boneh–Shoup §18.5.1. The sole inputs are the framed timestamp and key followed by the submitted token and the previous serialized cache. A reachable cache after any ordered history fits 4c+1 entries. The concrete tape cost includes all parsing, evaluation, state propagation, and comparisons. -/
namespace Foundations.ClockServer
open SigabaNeo SigabaNeo.Tape.Prog SigabaNeo.Lattices.Algo Cslib Turing MultiTapeTM GlueP GGMHM ElGamalM
open RevocationTree.SenderPrep (arg)
abbrev Word := List Bool
def slots (t c : ℕ) := SlotEnumeration.slots (ClockOTP.slot t+c) (ClockBatch.count c)
noncomputable def tokens (p : PRF.Params) (I : Impl PRF.sig) (k : Word) (t c : ℕ) :=
  (slots t c).map (CounterOnline.value p I k)
noncomputable def sub (p : PRF.Params) (I : Impl PRF.sig) (c : ℕ) (Q : Machine) :=
  (Carry.onFirst (SlotEnumeration.machine p.inLen c) (ClockBatch.slotCap p)).andThenLin
    ((ClockBatch.prep (PRF.paramsWord p) p.inLen p.keyLen (ClockBatch.count c)).andThenLin
      (ClockBatch.responders p I c Q))
noncomputable def values (p : PRF.Params) (I : Impl PRF.sig) (c : ℕ) :=
  sub p I c (PRFOutputBlocks.Tape.finish p.outLen (ClockBatch.count c))

theorem calls (p : PRF.Params) (I : Impl PRF.sig) (k : Word) (js : List ℕ) :
    RevocationTree.Batch.allCalls (PRFOutputBlocks.Generator.evaluator I)
      ((js.map (toBits p.inLen)).map (arg (PRF.paramsWord p) k)) = PMF.pure (js.map (CounterOnline.value p I k)) := by
  induction js with
  | nil => rfl
  | cons j js ih =>
    simp only [List.map_cons,RevocationTree.Batch.allCalls,PRFOutputBlocks.Generator.evaluator_run,ih,PMF.pure_map]
    rw [(CarterWegmanPoly.eval_pure p I k (toBits p.inLen j)).choose_spec,PMF.pure_bind]
    rfl

theorem token_width (p : PRF.Params) (I : Impl PRF.sig) (k : Word) (t c : ℕ)
    (wf : PRF.WellFormed p I) (hk : k.length=p.keyLen) : ∀ y∈tokens p I k t c,y.length=p.outLen := by
  intro y hy
  obtain ⟨j,_,rfl⟩ := List.mem_map.mp hy
  apply wf k (toBits p.inLen j) hk (length_toBits ..)
  rw [(CarterWegmanPoly.eval_pure p I k (toBits p.inLen j)).choose_spec]
  exact (PMF.mem_support_pure_iff ..).mpr rfl

theorem values_run (w : ℕ) (p : PRF.Params) (I : Impl PRF.sig) (c t : ℕ) (k : Word)
    (wf : PRF.WellFormed p I) (hk : k.length=p.keyLen) (d : ShamirQuotient.K w=p.inLen)
    (clock : t<2^w) (period : 30<2^w) (nowrap : ClockOTP.slot t+c<2^p.inLen) :
    (values p I c).run (frame (toBits p.inLen (ClockOTP.slot t)) ++ frame k) =
      PMF.pure (frame (tokens p I k t c).flatten) := by
  let Q := PRFOutputBlocks.Tape.finish p.outLen (ClockBatch.count c)
  have h := ClockBatch.law w p I c Q t k hk d clock period nowrap
  change ((ClockToken.slotM w p.keyLen).andThenLin (sub p I c Q)).run _ = _ at h
  rw [Machine.run_andThenLin,ClockToken.slot_run w _ t k hk clock period,PMF.pure_bind,d] at h
  rw [show ClockBatch.points p.inLen (ClockOTP.slot t) c=(slots t c).map (toBits p.inLen) from rfl,calls,PMF.pure_bind] at h
  have len : (tokens p I k t c).length=ClockBatch.count c := by simp [tokens,slots,ClockBatch.slots_len]
  have out := PRFOutputBlocks.Tape.finish_run p.outLen (tokens p I k t c) (fun y hy => (token_width p I k t c wf hk y hy).le)
  rw [len] at out
  exact h.trans (by simpa [Q,tokens,encodeTuple_cons,encodeTuple_nil] using out)

def space (p : PRF.Params) (r : ℕ) := r*(1+p.inLen+p.outLen)
def sizeY (p : PRF.Params) (c : ℕ) := ClockBatch.count c*p.outLen
def capTime (w : ℕ) (p : PRF.Params) (r : ℕ) := 2*(w+p.keyLen)+1+p.outLen+space p r
def capValues (p : PRF.Params) (r : ℕ) := 2*ClockRouting.segment p.inLen p.keyLen+1+p.inLen+p.outLen+space p r
def capPrune (p : PRF.Params) (c r : ℕ) := 2*(1+p.inLen+p.outLen+space p r)+1+sizeY p c+p.inLen+p.outLen

noncomputable def verifier (w : ℕ) (p : PRF.Params) (I : Impl PRF.sig) (c r : ℕ) :=
  (Carry.onFirst (ClockToken.slotM w p.keyLen) (capTime w p r)).andThenLin
   ((ClockRouting.fork p.inLen p.keyLen (p.outLen+space p r)).andThenLin
    ((Carry.onFirst (values p I c) (capValues p r)).andThenLin
     ((ClockRouting.splitM p.inLen p.outLen (sizeY p c) (space p r)).andThenLin
      ((Carry.onFirst (CacheTransition.machine p.inLen p.outLen c r) (capPrune p c r)).andThenLin
        (ClockDecision.machine p.inLen p.outLen (ClockBatch.count c) r)))))

theorem update_eq (F : ℕ → Word) (t c : ℕ) (v : Word) (h : ClockOTP.History Word) :
    ClockDecision.update (ClockOTP.slot t) v (ClockOTP.prune (ClockOTP.slot t) c h) ((slots t c).map F) =
      ClockOTP.check F t c h v := by
  let h' := ClockOTP.prune (ClockOTP.slot t) c h
  have hit : v ∈ (slots t c).map F ↔ ∃ j∈ClockOTP.window (ClockOTP.slot t) c,F j=v := by
    simp [slots,ClockBatch.count,List.mem_map,SlotEnumeration.window]
  have fresh : ClockOTP.fresh (ClockOTP.slot t) c h v=true ↔ v∉h'.map Prod.snd := by
    simp [ClockOTP.fresh,h',List.any_eq_false,List.mem_map];aesop
  unfold ClockDecision.update ClockOTP.check
  simp only [Bool.and_eq_true,decide_eq_true_eq,fresh,←hit,h']

theorem law (w : ℕ) (p : PRF.Params) (I : Impl PRF.sig) (c r t : ℕ) (k v : Word) (h : ClockOTP.History Word)
    (wf : PRF.WellFormed p I) (hk : k.length=p.keyLen) (hv : v.length=p.outLen) (d : ShamirQuotient.K w=p.inLen)
    (clock : t<2^w) (period : 30<2^w) (nowrap : ClockOTP.slot t+c<2^p.inLen)
    (cap : h.length≤r) (hw : ∀ e∈h,e.2.length=p.outLen) (past : ∀ e∈h,e.1 ≤ ClockOTP.slot t) :
    let result := ClockOTP.check (CounterOnline.value p I k) t c h v
    (verifier w p I c r).run (frame (toBits w t ++ k) ++ (v ++ CacheTransition.records p.inLen h)) =
      PMF.pure (result.1 :: CacheTransition.records p.inLen result.2) := by
  let i := ClockOTP.slot t
  let slot := toBits p.inLen i
  let body := frame slot ++ frame k
  let hist := CacheTransition.records p.inLen h
  let ys := tokens p I k t c
  let kept := ClockOTP.prune i c h
  have slotL : slot.length=p.inLen := length_toBits ..
  have hL : hist.length≤space p r := by
    rw [show hist.length=_ from CacheTransition.records_len p.inLen p.outLen h hw]
    exact Nat.mul_le_mul_right _ cap
  have tailL : (v++hist).length≤p.outLen+space p r := by simp [hv];omega
  have bodyL : body.length=ClockRouting.segment p.inLen p.keyLen := by simp [body,ClockRouting.segment,slotL,hk];omega
  have count : ys.length=ClockBatch.count c := by simp [ys,tokens,slots,ClockBatch.slots_len]
  have yw := token_width p I k t c wf hk
  have yL : ys.flatten.length=sizeY p c := by
    have sum (xs : List Word) (wd : ∀ y∈xs,y.length=p.outLen) : xs.flatten.length=xs.length*p.outLen := by
      induction xs with
      | nil => simp
      | cons y xs ih => simp [ih (fun z hz => wd z (.tail _ hz)),wd y (.head _),Nat.succ_mul];omega
    rw [sum ys yw,count];rfl
  have hsub : kept.Sublist h := List.filter_sublist
  have kc : kept.length≤r := hsub.length_le.trans cap
  have kw : ∀ e∈kept,e.2.length=p.outLen := fun e he => hw e (hsub.subset he)
  have prune := CacheTransition.law p.inLen p.outLen c r i false v h
    (by dsimp [i];omega) hv cap hw past
  simp only [Bool.false_eq_true,ite_false] at prune
  have finish := ClockDecision.run_machine p.inLen p.outLen (ClockBatch.count c) r i v kept ys kc count hv kw yw
  rw [show ClockDecision.update i v kept ys = _ from update_eq (CounterOnline.value p I k) t c v h] at finish
  change (verifier w p I c r).run (frame (toBits w t ++ k) ++ (v++hist))=_
  rw [verifier,Machine.run_andThenLin,Carry.run_onFirst _ _ _ _ (by simp [capTime,hk,hv];omega),
    ClockToken.slot_run w p.keyLen t k hk clock period,d,PMF.pure_map,PMF.pure_bind,Machine.run_andThenLin]
  change ((ClockRouting.fork _ _ _).run (frame body++(v++hist))).bind _ = _
  rw [ClockRouting.fork_run slot k (v++hist) _ _ _ slotL hk tailL,PMF.pure_bind,Machine.run_andThenLin]
  rw [Carry.run_onFirst _ _ _ _ (by simp [capValues,ClockRouting.segment,slotL,hk,hv];omega),
    values_run w p I c t k wf hk d clock period nowrap,PMF.pure_map,PMF.pure_bind,Machine.run_andThenLin]
  change ((ClockRouting.splitM _ _ _ _).run (frame (frame ys.flatten) ++ (slot++(v++hist)))).bind _ = _
  rw [ClockRouting.split_run slot ys.flatten v hist _ _ _ _ slotL hv yL hL,PMF.pure_bind,Machine.run_andThenLin]
  rw [Carry.run_onFirst _ _ _ _ (by simp [capPrune,slotL,hv,yL];omega)]
  have eqPrune : (CacheTransition.machine p.inLen p.outLen c r).run (false::(slot++(v++hist))) = PMF.pure (CacheTransition.records p.inLen kept) := by simpa only [List.append_assoc] using prune
  rw [eqPrune,PMF.pure_map,PMF.pure_bind]
  simpa [List.append_assoc] using finish

noncomputable def valuesBound (p : PRF.Params) (I : Impl PRF.sig) (c : ℕ) :=
  let n := ClockBatch.count c
  let f := ClockBatch.F p I c
  let aux := RevocationTree.Batch.capacity f (n+0)
  let Q := PRFOutputBlocks.Tape.finish p.outLen n
  let batch := MLoop.loopC (RevocationTree.Batch.rotate aux) Q aux n * (PRFOutputBlocks.Generator.evaluator I).cost^6
  500000*(Carry.onFirstFactor (ClockBatch.slotCap p)*SlotEnumeration.bound p.inLen c)*
    (500000*ClockBatch.prepCost (PRF.paramsWord p) p.inLen p.keyLen n*batch)
theorem values_cost (p : PRF.Params) (I : Impl PRF.sig) (c : ℕ) : (values p I c).cost ≤ valuesBound p I c := by
  apply (Machine.cost_andThenLin_le_mul ..).trans
  apply Nat.mul_le_mul (Nat.mul_le_mul_left _ ((Carry.cost_onFirst_le ..).trans (Nat.mul_le_mul_left _ (SlotEnumeration.cost ..))))
  apply (Machine.cost_andThenLin_le_mul ..).trans
  apply Nat.mul_le_mul _ (RevocationTree.Batch.machine_cost ..)
  apply Nat.mul_le_mul_left
  apply GGMHM.cost_pM_le
  apply lf_parseP
  exact ⟨trivial,(ClockBatch.shape ..).1⟩

noncomputable def bound (w : ℕ) (p : PRF.Params) (I : Impl PRF.sig) (c r : ℕ) :=
  let d := p.inLen
  let m := p.outLen
  let H := space p r
  let Y := sizeY p c
  let step1 := Carry.onFirstFactor (capTime w p r)*ClockToken.slotBound w p.keyLen
  let step2 := ClockRouting.forkBound d p.keyLen (m+H)
  let step3 := Carry.onFirstFactor (capValues p r)*valuesBound p I c
  let step4 := ClockRouting.splitBound d m Y H
  let step5 := Carry.onFirstFactor (capPrune p c r)*CacheTransition.bound d m c r
  500000*step1*(500000*step2*(500000*step3*(500000*step4*(500000*step5*ClockDecision.bound d m (ClockBatch.count c) r))))

theorem cost (w : ℕ) (p : PRF.Params) (I : Impl PRF.sig) (c r : ℕ) :
    (verifier w p I c r).cost ≤ bound w p I c r := by
  apply (Machine.cost_andThenLin_le_mul ..).trans
  apply Nat.mul_le_mul (Nat.mul_le_mul_left _ ((Carry.cost_onFirst_le ..).trans (Nat.mul_le_mul_left _ (ClockToken.slot_cost ..))))
  apply (Machine.cost_andThenLin_le_mul ..).trans
  apply Nat.mul_le_mul (Nat.mul_le_mul_left _ (ClockRouting.fork_cost ..))
  apply (Machine.cost_andThenLin_le_mul ..).trans
  apply Nat.mul_le_mul (Nat.mul_le_mul_left _ ((Carry.cost_onFirst_le ..).trans (Nat.mul_le_mul_left _ (values_cost ..))))
  apply (Machine.cost_andThenLin_le_mul ..).trans
  apply Nat.mul_le_mul (Nat.mul_le_mul_left _ (ClockRouting.split_cost ..))
  apply (Machine.cost_andThenLin_le_mul ..).trans
  exact Nat.mul_le_mul (Nat.mul_le_mul_left _ ((Carry.cost_onFirst_le ..).trans (Nat.mul_le_mul_left _ (CacheTransition.cost ..)))) (ClockDecision.cost ..)

theorem reachable (w : ℕ) (p : PRF.Params) (I : Impl PRF.sig) (c t : ℕ) (k v : Word) (past : List (ℕ × Word))
    (wf : PRF.WellFormed p I) (hk : k.length=p.keyLen) (hv : v.length=p.outLen) (d : ShamirQuotient.K w=p.inLen)
    (clock : t<2^w) (period : 30<2^w) (nowrap : ClockOTP.slot t+c<2^p.inLen) (ordered : ClockCache.Ordered 0 past (ClockOTP.slot t)) :
    let F := CounterOnline.value p I k
    let h := ClockCache.run F c [] past
    let result := ClockOTP.check F t c h v
    (verifier w p I c (4*c+1)).run (frame (toBits w t ++ k) ++ (v ++ CacheTransition.records p.inLen h)) =
      PMF.pure (result.1 :: CacheTransition.records p.inLen result.2) := by
  let F := CounterOnline.value p I k
  have ok := ClockCache.run_valid F c past 0 (ClockOTP.slot t) [] (ClockCache.start ..) ordered
  have cap := LiveCache.reachable_size F c 0 (ClockOTP.slot t) past [] (ClockCache.start ..) (by simp) ordered
  apply law w p I c (4*c+1) t k v _ wf hk hv d clock period nowrap cap _ (fun e he => (ok.2 e he).1)
  intro e he
  obtain ⟨j,_,eq⟩ := (ok.2 e he).2
  rw [←eq]
  apply wf k (toBits p.inLen j) hk (length_toBits ..)
  rw [(CarterWegmanPoly.eval_pure p I k (toBits p.inLen j)).choose_spec]
  exact (PMF.mem_support_pure_iff ..).mpr rfl
end Foundations.ClockServer
