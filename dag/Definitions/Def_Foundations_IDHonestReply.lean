import Definitions.Def_Foundations_IDMarkedCoupling
import Definitions.Def_Foundations_ElGamal_Reduction
/-! # A concrete reply budget on every reachable ordinary-verifier state
The honest transcript budget charges both prover machines and the first
verifier machine. At most one handle is ever allocated by the external slot. -/
namespace Foundations.IDHonestReply
open SigabaNeo Cslib IDHostCircuit
def limit (I : Impl ID.sig) := 2*((I.machine ID.Alg.prove1).time+(I.machine ID.Alg.verify1).time+(I.machine ID.Alg.prove2).time)+5
def Inv (s : ID.GameState) := s.verifiers.length=s.attempts ∧ s.attempts≤1
private theorem first {Alg : Type} {sig : Alg → AlgSig} (I : Impl sig) (a : Alg) (pw : W) (xs : List W)
    (v : W × W) (hv : v∈(out2 I a pw xs).support) : v.1.length≤(I.machine a).time := by
  obtain ⟨out,hm,rfl⟩ := (PMF.mem_support_map_iff ..).mp hv
  exact ElGamalR.length_out1_le I a pw xs _ ((PMF.mem_support_map_iff ..).mpr ⟨out,hm,rfl⟩)
theorem transcript (p : ID.Params) (I : Impl ID.sig) (vk sk w : W) (hw : w∈(IDTranscript.transcript p I vk sk).support) :
    w.length≤limit I := by
  obtain ⟨a,ha,rfl⟩ := (PMF.mem_support_map_iff ..).mp hw
  unfold ID.honestRun at ha
  obtain ⟨tp,ht,cv,hc,z,hz,b,_,rfl⟩ := (show ∃ tp∈(ID.prove1 p I sk).support,∃ cv∈(ID.verify1 p I vk tp.1).support,
      ∃ z∈(ID.prove2 p I sk tp.2 cv.1).support,∃ b∈(ID.verify2 p I vk cv.2 z).support,((tp.1,cv.1,z),b)=a by
    simpa only [PMF.mem_support_bind_iff,PMF.mem_support_map_iff] using ha)
  have a := first I ID.Alg.prove1 _ _ tp ht
  have b := first I ID.Alg.verify1 _ _ cv hc
  have c := ElGamalR.length_out1_le I ID.Alg.prove2 _ _ z hz
  simp only [GGM.length_encodeTuple',List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,List.length_cons,List.length_nil,limit];omega
theorem step (p : ID.Params) (I : Impl ID.sig) (vk sk : W) (q : Fin 4 × W) (s : ID.GameState) (hs : Inv s)
    (a : W × ID.GameState) (ha : a∈(IDRepeatedHost.ordinary p I vk sk q s).support) : Inv a.2 ∧ a.1.length≤limit I := by
  obtain ⟨o,q⟩ := q
  fin_cases o
  · change a∈(if _ then (ID.honestRun p I vk sk).map (fun r : (W × W × W) × W => (encodeTuple [r.1.1,r.1.2.1,r.1.2.2],s)) else PMF.pure ([],s)).support at ha
    split at ha
    · obtain ⟨v,hv,rfl⟩ := (PMF.mem_support_map_iff ..).mp ha
      exact ⟨hs,transcript p I vk sk _ ((PMF.mem_support_map_iff ..).mpr ⟨v,hv,rfl⟩)⟩
    · rw [PMF.mem_support_pure_iff] at ha;subst a;exact ⟨hs,Nat.zero_le _⟩
  · change a∈(PMF.pure ([],{s with impersonating:=true})).support at ha
    rw [PMF.mem_support_pure_iff] at ha;subst a;exact ⟨hs,Nat.zero_le _⟩
  · change a∈(if ID.mayOpenVerifier .eavesdropping s then _ else PMF.pure ([],s)).support at ha
    split at ha
    next yes =>
      have good : s.impersonating=true ∧ s.attempts=0 := by
        cases e : s.impersonating <;> simp [ID.mayOpenVerifier,e,ID.Attack.eavesdropping] at yes ⊢ <;> simp_all
      obtain ⟨v,hv,rfl⟩ := (PMF.mem_support_map_iff ..).mp ha
      have h := first I ID.Alg.verify1 (ID.paramsWord p) [vk,q] v hv
      have e := hs.1.trans good.2
      simp [Inv,good,e,unary,limit,GGMRoutine.len_pair];omega
    next => rw [PMF.mem_support_pure_iff] at ha;subst a;exact ⟨hs,Nat.zero_le _⟩
  · change a∈(ID.oracle p I .eavesdropping vk sk (5,q) s).support at ha
    simp (config:={decide:=true}) only [ID.oracle,ite_false] at ha
    repeat' first | split at ha | (rw [PMF.mem_support_pure_iff] at ha;subst a;exact ⟨hs,Nat.zero_le _⟩)
    all_goals obtain ⟨v,hv,rfl⟩ := (PMF.mem_support_map_iff ..).mp ha
    all_goals exact ⟨⟨by simpa using hs.1,hs.2⟩,by simp [encBit,limit]⟩
end Foundations.IDHonestReply
