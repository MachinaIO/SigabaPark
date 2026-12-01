import Definitions.Def_Foundations_FSHVZKPackets
import Definitions.Def_Foundations_ThresholdHostedBatch
import Definitions.Def_Foundations_NonceRouteWorkspace

/-! # One-port tape assembly for the adaptive ROM hybrid
The two tagged guest channels are inlined into a single real transcript channel.
The local stage interface concerns individual serialized prepare and resume packets.
Given implementations of these stages, the same tape works in both challenger worlds. -/
namespace Foundations.FSOnePortClient
open SigabaNeo Cslib Turing ROM SigmaProtocol FSAdaptiveHybrid FSOneShotTest FSHVZKPackets
open CSM MRoutine EtMR ElGamalM NonceRouteWorkspace
structure Parts where
  head : Fin 2 → Machine
  tail : Machine
  room : ℕ
  enc : ROM.State → Word
  save : Job → Word
  Good : ROM.State → Prop

noncomputable def dummy (K : Parts) := HashSignS.padM (max (max (K.head 0).tapes (K.head 1).tapes) K.tail.tapes)
private theorem headFit (K : Parts) (o : Fin 2) : (K.head o).tapes≤(dummy K).tapes := by
  fin_cases o <;> exact le_trans (by first | exact Nat.le_max_left .. | exact Nat.le_max_right ..) (Nat.le_max_left ..)
private theorem tailFit (K : Parts) : K.tail.tapes≤(dummy K).tapes := Nat.le_max_right ..
def W (K : Parts) (T : ℕ) := T+K.room+1
noncomputable def budget (K : Parts) (T : ℕ) (o : Fin 2) :=
  4*nn (carrier (W K T))+4+(K.head o).time+K.tail.time
noncomputable def port (K : Parts) (T : ℕ) (o : Fin 2) :=
  ExchangeRoutine.routine (carrier (W K T)) (0 : Fin 1) (dummy K) (K.head o) K.tail
    (headFit K o) (tailFit K) T K.room (budget K T o) false
noncomputable def clock (K : Parts) (T : ℕ) := ∑ o,(port K T o).time
noncomputable def machine (K : Parts) (A : Machine 2) : Machine 1 :=
  InlineFwd.fwdMachine (m:=42+mTapes (dummy K)) (port K A.time) A []
    (clock K A.time) K.room

variable (R : Relation) (p : SigmaProtocol.Params) (I : SigabaNeo.Impl SigmaProtocol.sig) (h : ROM.Params)
structure Laws (K : Parts) (T : ℕ) : Prop where
  blank : K.enc empty=[]
  initial : K.Good empty
  state : ∀ s,K.Good s → (K.enc s).length≤K.room
  prep : ∀ (o : Fin 2) (q : Word) (s : ROM.State),q.length≤T → K.Good s →
    (K.head o).run (encodeTuple [K.enc s,q])=(prepare R p I h (o,q) s).map (fun j => encodeTuple [j.1,K.save j])
  packet : ∀ (o : Fin 2) (q : Word) (s : ROM.State),q.length≤T → K.Good s → ∀ j ∈ (prepare R p I h (o,q) s).support,
    j.1.length≤K.room ∧ (K.save j).length≤K.room
  post : ∀ (o : Fin 2) (q : Word) (s : ROM.State),q.length≤T → K.Good s → ∀ j ∈ (prepare R p I h (o,q) s).support, ∀ a : Word,a.length≤K.room →
    K.tail.run (MultiTapeTM.frame a++K.save j)=PMF.pure (encodeTuple [(resume j a).1,K.enc (resume j a).2])
  next : ∀ (o : Fin 2) (q : Word) (s : ROM.State),q.length≤T → K.Good s → ∀ j ∈ (prepare R p I h (o,q) s).support, ∀ a : Word,a.length≤K.room →
    (resume j a).1.length≤K.room ∧ K.Good (resume j a).2
  answer : ∀ (o : Fin 2) (q : Word) (s : ROM.State),q.length≤T → K.Good s → ∀ j ∈ (prepare R p I h (o,q) s).support, ∀ b u a,
    a ∈ (chvzkOracle R p I b (0,j.1) u).support → a.1.length≤K.room

theorem run (K : Parts) (A : Machine 2) (ok : Laws R p I h K A.time) (b : Bool) (x : Word) :
    (machine K A).runWith (chvzkOracle R p I b) x false =
    (A.runWith (FSHVZKDispatch.service R p I h b) x (empty,false)).map (fun r => (r.1,r.2.2)) := by
  apply InlineFwd.runWith_fwdMachine (m:=42+mTapes (dummy K)) (port K A.time) A [] (clock K A.time)
    K.room (chvzkOracle R p I b) K.enc K.Good _ _ _ _ empty ok.initial ok.blank x false
  · intro o;exact Finset.single_le_sum (f:=fun i => (port K A.time i).time) (fun _ _ => Nat.zero_le _) (Finset.mem_univ o)
  · intro o q s hq hs
    let C := carrier (W K A.time)
    have wide : K.room+A.time+1<nn C := by rw [show nn C=_ from width_eq (W K A.time)];unfold W;omega
    have sz := ok.state s hs
    have take : q.take (A.time+1)=q := List.take_of_length_le (by omega)
    have cap : CommitQuery.limit C K.room=K.room := Nat.min_eq_left (by omega)
    let out := fun (j : Job) (a : Word) => PMF.pure ((resume j (a.take K.room)).1,K.enc (resume j (a.take K.room)).2)
    have H := ThresholdHostedBatch.transaction C (chvzkOracle R p I b) 0 (dummy K) (K.head o) K.tail
      (headFit K o) (tailFit K) A.time K.room (budget K A.time o) q (K.enc s) (by omega) (by omega)
      (by unfold budget;dsimp [C];omega) (by unfold budget;omega) (by unfold budget;omega)
      (by simp [LocalRoutine.input,take,GGM.length_encodeTuple'];unfold budget;dsimp [C] at wide;omega)
      (prepare R p I h (o,q) s) Prod.fst K.save out
      (by simpa [LocalRoutine.input,take] using ok.prep o q s hq hs)
      (by intro j hj;obtain ⟨a,c⟩ := ok.packet o q s hq hs j hj;constructor <;> omega)
      (by intro j hj a;simpa [cap,out] using ok.post o q s hq hs j hj (a.take K.room) (List.length_take_le ..))
      (by intro j hj a r hr;obtain rfl := (PMF.mem_support_pure_iff ..).mp hr
          obtain ⟨a1,a2⟩ := ok.next o q s hq hs j hj (a.take K.room) (List.length_take_le ..)
          have := ok.state _ a2;constructor <;> dsimp <;> omega)
    convert H using 2 <;> try rfl
    rename_i u
    rw [←law,PMF.map_bind]
    apply Cslib.Probability.PMF.bind_congr_on_support;intro j hj
    unfold exchange
    rw [PMF.map_comp]
    unfold PMF.map
    apply Cslib.Probability.PMF.bind_congr_on_support;intro a ha
    simp [out,List.take_of_length_le (ok.answer o q s hq hs j hj b u a ha),Function.comp_def]
  · intro o q s u hq hs r hr
    rw [←law] at hr
    obtain ⟨j,hj,hj'⟩ := (PMF.mem_support_bind_iff ..).mp hr
    obtain ⟨a,ha,rfl⟩ := (PMF.mem_support_map_iff ..).mp hj'
    exact (ok.next o q s hq hs j hj a.1 (ok.answer o q s hq hs j hj b u a ha)).symm
end Foundations.FSOnePortClient
