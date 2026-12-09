import Definitions.Def_Foundations_PRFMAC_TapeRed
import Definitions.Def_Foundations_OAEPImageJournal
import Definitions.Def_Foundations_Cascade_PacketRoute

/-! The native accepted-challenge port uses the supplied image exactly when
the countdown reaches zero. It writes the actual reply into the replay
journal, keeps the external target, and advances the counter on tape. -/
namespace Foundations.OAEPSelectedImageTape
open SigabaNeo SigabaNeo.Tape Cslib Turing ROM OAEPGuardedGame OAEPImageSampler
open Yao.PrepWriter Cascade.PacketRoute ShamirRoot GlueP MerkleBounds
def counter : Option ℕ → ROM.Word
  | none => []
  | some j => List.replicate j false++[true]
def next := OAEPChallengeEmbedding.next
theorem selected (j : Option ℕ) : (counter j).headD false=decide (j=some 0) := by
  cases j with
  | none => rfl
  | some j => cases j <;> rfl
theorem advanced (j : Option ℕ) : (counter j).drop 1=counter (next j) := by
  cases j with
  | none => rfl
  | some j => cases j <;> rfl

def writer (N : ℕ) :=
  let y := test 2 0 (field N 3) (field N 1)
  tuple [y,slice 2 1 N,field N 3,cat (framed y) (field N 4)]

noncomputable def routeImage (N : ℕ) := route N [1,2,3,4] (writer N)

theorem routed (N : ℕ) (a : ROM.Word) (j : Option ℕ) (target hist : ROM.Word)
    (cap : (encodeTuple [a,counter j,target,hist]).length≤N) :
    let y := if j=some 0 then target else a
    (routeImage N).M.run (encodeTuple [a,counter j,target,hist])=
      PMF.pure (encodeTuple [y,counter (next j),target,MultiTapeTM.frame y++hist]) := by
  intro y
  rw [routeImage,route_run _ _ _ _ (by unfold Reserved;decide) (by decide) (by decide) rfl cap]
  have l (v) (hv : v∈[a,counter j,target,hist]) := (field_len _ _ hv).trans cap
  have tail : ((counter j).drop 1).length≤N := by have := l (counter j) (by simp);simp;omega
  have htest : (counter j).head?.getD false=decide (j=some 0) := by cases j with
    | none => rfl
    | some j => cases j <;> rfl
  have htail : (counter j).tail.take N=counter (next j) := by simpa only [List.drop_one] using (List.take_of_length_le tail).trans (advanced j)
  simp (config:={decide:=true}) [htest,htail,writer,value_tuple,test,field,slice,framed,cat,env,port,ld,updApp,
    Function.update_apply,hd,List.take_of_length_le (l a (by simp)),List.take_of_length_le (l target (by simp)),
    List.take_of_length_le (l hist (by simp)),List.take_of_length_le tail,advanced,selected,y]

noncomputable def machine (D : Trapdoor) (N : ℕ) :=
  (Carry.onFirst (OAEPImageSampler.machine D) N).andThenLin (routeImage (OAEPImageJournal.room D N)).M

theorem law (D : Trapdoor) (N : ℕ) (pk sk : ROM.Word) (hk : (pk,sk)∈(TDF.keyGen D.t D.impl).support)
    (j : Option ℕ) (target : ROM.Word) (seen : List ROM.Word)
    (cap : (encodeTuple [packet pk,counter j,target,encodeTuple seen]).length≤N) :
    (machine D N).run (encodeTuple [packet pk,counter j,target,encodeTuple seen])=
      (if j=some 0 then PMF.pure target else (TDF.samp D.t D.impl pk).bind (TDF.eval D.t D.impl pk)).map
        (fun y => encodeTuple [y,counter (next j),target,encodeTuple (y::seen)]) := by
  let M := OAEPImageSampler.machine D
  let rest := encodeTuple [counter j,target,encodeTuple seen]
  rw [machine,Machine.run_andThenLin]
  change ((Carry.onFirst M N).run (MultiTapeTM.frame (packet pk)++rest)).bind _=_
  rw [Carry.run_onFirst M N (packet pk) rest (show (MultiTapeTM.frame (packet pk)++rest).length≤N from cap),PMF.bind_map]
  have h : ∀ a∈(M.run (packet pk)).support,(encodeTuple [a,counter j,target,encodeTuple seen]).length≤OAEPImageJournal.room D N := by
    intro a ha
    have ht := ElGamalM.length_le_time_of_mem M _ _ ha
    change (MultiTapeTM.frame (packet pk)++rest).length≤N at cap
    change (MultiTapeTM.frame a++rest).length≤_
    simp only [List.length_append,PRFMAC.TapeRed.length_frame] at cap ⊢
    unfold OAEPImageJournal.room;dsimp [M] at *;omega
  calc _ = (M.run (packet pk)).map (fun a => let y := if j=some 0 then target else a
        encodeTuple [y,counter (next j),target,encodeTuple (y::seen)]) := by
          rw [PMF.map];apply Probability.PMF.bind_congr_on_support;intro a ha
          exact routed _ a j target _ (h a ha)
       _ = _ := by rw [show M.run (packet pk)=_ from OAEPImageSampler.law D pk sk hk]
                   by_cases eq : j=some 0 <;> simp [eq,PMF.map,Function.comp_def,PMF.bind_const]

theorem uniform : ∃ C e : ℕ,∀ D N,(machine D N).cost≤C*(1+D.t.secBits+TDF.cost D.impl+N)^e := by
  let z := fun p : Trapdoor × ℕ => 1+p.1.t.secBits+TDF.cost p.1.impl+p.2
  have n : Poly z Prod.snd := linear (by intro i;dsimp [z];omega)
  obtain ⟨K,d,b⟩ := OAEPImageSampler.uniform
  have ds : Poly z (fun i => 1+i.1.t.secBits+TDF.cost i.1.impl) := linear (by intro i;dsimp [z];omega)
  have im := ((MerkleBounds.const K).mul (ds.pow d)).of_le (fun i => b i.1)
  have it := im.of_le (fun i => Machine.time_le_cost (OAEPImageSampler.machine i.1))
  have rm : Poly z (fun i => OAEPImageJournal.room i.1 i.2) := ((MerkleBounds.const 2).mul (it.add n)).add (MerkleBounds.const 2)
  have rb : Poly z (fun i => (routeImage (OAEPImageJournal.room i.1 i.2)).bound) := by
    dsimp only [routeImage,route,writer,tuple,cat,framed,test,field,slice,lit,List.length_cons,List.length_nil]
    with_reducible repeat' first | exact rm | apply MerkleBounds.const | apply Poly.add | apply Poly.mul | apply Poly.pow
  have c := ((((MerkleBounds.const 4).mul n).add (MerkleBounds.const 15921400)).mul im).of_le
    (fun i => Carry.cost_onFirst_le (OAEPImageSampler.machine i.1) i.2)
  have total : Poly z (fun i => (machine i.1 i.2).cost) :=
    (((MerkleBounds.const 500000).mul c).mul (rb.of_le (fun i => (routeImage (OAEPImageJournal.room i.1 i.2)).cost))).of_le
      (fun i => Machine.cost_andThenLin_le_mul ..)
  obtain ⟨C,e,ineq⟩ := total
  refine ⟨C*2^e,e,fun D N => ?_⟩
  have bound := ineq (D,N)
  apply bound.trans
  rw [mul_assoc,←mul_pow];apply Nat.mul_le_mul_left;apply Nat.pow_le_pow_left
  dsimp [z];omega
end Foundations.OAEPSelectedImageTape
