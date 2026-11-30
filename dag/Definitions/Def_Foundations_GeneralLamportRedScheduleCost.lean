import Definitions.Def_Foundations_GeneralLamportRedPorts

/-! Polynomial time and finite-control size for the complete PRF query schedule,
including the cost of the machine invoked on its concatenated replies. -/
namespace Foundations.GeneralLamport.Native.Ports
open SigabaNeo SigabaNeo.Tape.Prog Cslib Turing MRoutine ElGamalM ElGamalM.ElG
open EtMM EtMR CTRR GlueP PRFOutputBlocks.Schedule

def unitBound (B i w : ℕ) :=
  let u := 2*i+2*w+6
  120*u + 2*(u*(2*(B+u)+5)) + queryTime i w + 20

theorem schedule (B i w : ℕ) (xs : List W) (hi : ∀ x∈xs,x.length≤ i) :
    let R := handler B w xs
    Fintype.card R.State ≤ (xs.length+1)*unitBound B i w ∧
    R.time ≤ (xs.length+1)*unitBound B i w := by
  let u := 2*i+2*w+6
  let t := u*(2*(B+u)+5)
  have tape (P : SigabaNeo.Tape.Prog 42) (h : P.LoopFree) (hc : pcount P≤ u) :
      Fintype.card (tapeH P B).State ≤ 60*u ∧ (tapeH P B).time≤t := by
    constructor
    · rw [tapeH,states_fwdF,Nat.card_eq_fintype_card,card_state]
      exact (DHM.size_le_of_loopFree h).trans (Nat.mul_le_mul_left _ hc)
    · exact (timeBoundT_le_pcount P h _ (M:=B) (fun _ => le_refl _)).trans (Nat.mul_le_mul hc (by omega))
  have seqCard (a b : H) : Fintype.card (seqH a b).State=Fintype.card a.State+Fintype.card b.State := by
    rw [seqH,states_fwdF,Nat.card_sum,Nat.card_eq_fintype_card,Nat.card_eq_fintype_card]
  dsimp only
  induction xs with
  | nil =>
    have ⟨hc,ht⟩ := tape (nop 1) (by trivial) (by simp [nop,pcount,u])
    change Fintype.card (tapeH (nop 1) B).State ≤ 1*_ ∧ (tapeH (nop 1) B).time≤1*_
    rw [one_mul]
    exact ⟨hc.trans (by dsimp [unitBound,u];omega),ht.trans (by dsimp [unitBound,t,u];omega)⟩
  | cons x xs ih =>
    obtain ⟨sc,st⟩ := ih (fun z hz => hi _ (.tail _ hz))
    have hx := hi x (.head ..)
    have ⟨a,b⟩ := tape (install x w) (loopFree_putW ..) (by
      simp [install,question,pcount_putW,MultiTapeTM.length_frame,u];omega)
    have ⟨c,d⟩ := tape (appendReply w) (append_flags w).1 (by simp [appendReply,pcount,pcount_mvL,u];omega)
    have e : Fintype.card (queryH x w).State=12 := by rw [queryH,states_fwdF]; exact natCard_queryPhase
    have f : (queryH x w).time ≤ queryTime i w := by change queryTime x.length w ≤ _; unfold queryTime; omega
    let rem := handler B w xs
    have card : Fintype.card (handler B w (x::xs)).State =
        Fintype.card (tapeH (install x w) B).State + (12+(Fintype.card (tapeH (appendReply w) B).State+Fintype.card rem.State)) := by
      rw [handler,seqCard,seqCard,seqCard,e]
    have time : (handler B w (x::xs)).time=(tapeH (install x w) B).time+
        ((queryH x w).time+((tapeH (appendReply w) B).time+rem.time)) := rfl
    change Fintype.card (handler B w (x::xs)).State ≤ _ ∧ (handler B w (x::xs)).time ≤ _
    rw [card,time]
    change Fintype.card rem.State ≤ _ at sc
    change rem.time ≤ _ at st
    simp only [List.length_cons,Nat.succ_mul]
    have eq : unitBound B i w=120*u+2*t+queryTime i w+20 := rfl
    simp only [Nat.succ_mul] at sc st
    constructor <;> omega

def capR (a : Resources) := a.n*a.p.outLen+2*a.p.inLen+a.p.outLen+2

theorem cap_le (a : Config) : FixedScheduleMachine.capacity a.ids a.p.outLen ≤ capR a.resources := by
  have h : (a.ids.map List.length).max?.getD 0≤a.p.inLen := by
    cases e : (a.ids.map List.length).max? with
    | none => simp
    | some v =>
      obtain ⟨x,hx,rfl⟩ := List.mem_map.mp (List.max?_eq_some_iff.mp e).1
      simp [a.inputs x hx]
  change _ ≤ a.ids.length*a.p.outLen+2*a.p.inLen+a.p.outLen+2
  unfold FixedScheduleMachine.capacity;omega

def schedBound (a : Resources) := (a.n+1)*unitBound (capR a) a.p.inLen a.p.outLen
noncomputable def tapes : ℕ := 2*1+2+(42+mTapes Mc0)
noncomputable def prfFactor (a : Resources) :=
  let Z := 11+schedBound a
  let L := a.n*a.p.outLen
  (24*(360*3^tapes*(Z+4)*(4*tapes+14+Z)+(schedBound a+2*L+26))+1)*6*
    QFetchU.factor 0 0 L

theorem prf_cost (a : Config) (C : Machine) : (prf a C).cost≤prfFactor a.resources*C.cost := by
  let B := FixedScheduleMachine.capacity a.ids a.p.outLen
  let R := handler B a.p.outLen a.ids
  let L := a.ids.length*a.p.outLen
  let Hf := fun _ : Fin 1 => R
  let S := schedBound a.resources
  let Z := 11+S
  have h := schedule B a.p.inLen a.p.outLen a.ids (fun x hx => (a.inputs x hx).le)
  have hb : (a.ids.length+1)*unitBound B a.p.inLen a.p.outLen ≤ S := by
    unfold S schedBound unitBound
    dsimp only [Config.resources,Resources.n,Resources.p]
    have := cap_le a
    dsimp only [B]
    gcongr <;> exact cap_le a
  have hc : Fintype.card R.State ≤ S := h.1.trans hb
  have ht : R.time ≤ S := h.2.trans hb
  let z := 1+∑ o,(9+(InlineFwd.H₀ Hf o).states)
  have hz : z ≤ Z := by
    have he (o : Fin 1) : (InlineFwd.H₀ Hf o).states=Fintype.card R.State+1 := Fintype.card_option
    simp [z,Fin.sum_univ_one,he,Z];omega
  have hsz : Nat.size z ≤ Z := (Nat.size_le.mpr Nat.lt_two_pow_self).trans hz
  have hdesc : linDescFactor (InlineFwd.H₀ Hf) ≤ 360*3^tapes*(Z+4)*(4*tapes+14+Z) := by
    change 360*3^tapes*(z+4)*(4*tapes+14+Nat.size z)≤_
    gcongr
  have hfactor : InlineFwd.fwdFactor0 Hf R.time L 0 * InlineFwd.wsFactor 0 ≤
      (24*(360*3^tapes*(Z+4)*(4*tapes+14+Z)+(S+2*L+26))+1)*6 := by
    change (InlineFwd.chanFactor 1*(linDescFactor (InlineFwd.H₀ Hf)+(R.time+2*L+26))+1)*6 ≤ _
    gcongr
    decide
  let J := (24*(360*3^tapes*(Z+4)*(4*tapes+14+Z)+(S+2*L+26))+1)*6
  let V := QFetchU.factor 0 0 L
  have raw := FixedScheduleMachine.scan_cost a.ids a.p.outLen C
  change (prf a C).cost ≤ (InlineFwd.fwdFactor0 Hf R.time L 0*InlineFwd.wsFactor 0)*(V*C.cost) at raw
  change (prf a C).cost≤(J*V)*C.cost
  rw [Nat.mul_assoc]
  exact raw.trans (Nat.mul_le_mul_right _ hfactor)

theorem port_bounds : ∃ K d : ℕ, ∀ (a : Config) (C : Machine),
    (prf a C).cost ≤ K*(a.resources.size+1)^d*C.cost ∧
    (ow a C).cost ≤ K*(a.resources.size+1)^d*C.cost := by
  have hn := Resources.b_slots
  have hi := Resources.b_input
  have hw := Resources.b_width
  let G := fun a : Resources => 3+3*(a.p.outLen+4)*(7+(a.p.outLen+4))
  have hc : MerkleBounds.Poly Resources.size capR := by
    unfold capR
    repeat' (first | with_reducible assumption | with_reducible exact MerkleBounds.const _ |
      with_reducible apply MerkleBounds.Poly.mul | with_reducible apply MerkleBounds.Poly.add)
  have hs : MerkleBounds.Poly Resources.size schedBound := by
    unfold schedBound unitBound queryTime
    repeat' (first | with_reducible assumption | with_reducible exact MerkleBounds.const _ |
      with_reducible apply MerkleBounds.Poly.mul | with_reducible apply MerkleBounds.Poly.add)
  have hf : MerkleBounds.Poly Resources.size prfFactor := by
    unfold prfFactor QFetchU.factor
    repeat' (first | with_reducible assumption | with_reducible exact MerkleBounds.const _ |
      with_reducible apply MerkleBounds.Poly.mul | with_reducible apply MerkleBounds.Poly.add)
  have hg : MerkleBounds.Poly Resources.size G := by
    unfold G
    repeat' (first | with_reducible assumption | with_reducible exact MerkleBounds.const _ |
      with_reducible apply MerkleBounds.Poly.mul | with_reducible apply MerkleBounds.Poly.add)
  obtain ⟨K,d,h⟩ := hf.add hg
  refine ⟨K,d,fun a C => ?_⟩
  have ha := h a.resources
  exact ⟨(prf_cost a C).trans (Nat.mul_le_mul_right _ ((Nat.le_add_right ..).trans ha)),
    (ow_cost a C).trans (Nat.mul_le_mul_right _ ((Nat.le_add_left ..).trans ha))⟩

end Foundations.GeneralLamport.Native.Ports
