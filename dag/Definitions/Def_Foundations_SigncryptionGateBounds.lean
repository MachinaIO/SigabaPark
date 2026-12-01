import Definitions.Def_Foundations_SigncryptionGateIdentity
import Definitions.Def_Foundations_ROMHashImpl
import Definitions.Def_Foundations_SigncryptionXYGame

/-! # Reachable hash and packet bounds for the chosen-identity machine
The gate's reply capacity follows from the three installed native clocks
and hash output width. Its admission law therefore holds on the actual
public ROM, including malformed requests and forward disclosure. -/
namespace Foundations.SigncryptionGateBounds
open SigabaNeo Cslib ROM Signcryption ROMHashImpl SigncryptionAdaptiveSelection
def cap (h : ROM.Params) (i : ROMSigncryption.Implementation) :=
  h.outLen+6*(i.machine Alg.keyGen).time+(i.machine Alg.enc).time+(i.machine Alg.dec).time+4

theorem hashSize (h : ROM.Params) (b : Bool) (q : Word) (s : State) (hs : Sized h s)
    (r : Word × State) (hr : r∈(ROM.hash h b q s).support) : Sized h r.2 ∧ r.1.length≤h.outLen := by
  by_cases valid : q.length≤h.maxInput
  · obtain ⟨eq,ok⟩ := reply_size h b q s valid hs r hr
    exact ⟨ok,eq.le⟩
  · simp [ROM.hash,valid] at hr
    subst r;exact ⟨by cases b <;> simpa [Sized,record] using hs,Nat.zero_le _⟩

theorem primitive (h : ROM.Params) (p : Signcryption.Params) (i : ROMSigncryption.Implementation)
    (a : Alg) (ws : List Word) (s : State) (hs : Sized h s) (r : List Word × State)
    (hr : r∈(i.run h a (paramsWord p) ws s).support) :
    Sized h r.2 ∧ ∀ j,(r.1.getD j []).length≤(i.machine a).time := by
  obtain ⟨⟨out,t⟩,mem,rfl⟩ := (PMF.mem_support_map_iff ..).mp hr
  constructor
  · apply ProbOracleComp.runWith_invariant _ (Sized h) _ ((i.machine a).machine.runOracle (i.machine a).time _) s hs out t mem
    intro q st good w v hv
    exact (hashSize h false q.2 st good (w,v) hv).1
  · intro j
    apply (SchnorrID.length_getD_decodeTuple_le _ _ _).trans
    exact (i.machine a).machine.length_output_runOracle_le _ _ _ _ _ _ mem

theorem keys (h : ROM.Params) (p : Signcryption.Params) (i : ROMSigncryption.Implementation)
    (s : State) (hs : Sized h s) (r : (Word × Word) × State) (hr : r∈(ROMSigncryption.gen h p i s).support) :
    Sized h r.2 ∧ r.1.1.length≤(i.machine Alg.keyGen).time ∧ r.1.2.length≤(i.machine Alg.keyGen).time := by
  change r∈((i.run h Alg.keyGen (paramsWord p) [] s).bind _).support at hr
  obtain ⟨v,hv,eq⟩ := (PMF.mem_support_bind_iff ..).mp hr
  change r∈(PMF.pure _).support at eq
  rw [PMF.mem_support_pure_iff] at eq
  subst r
  have b := primitive h p i Alg.keyGen [] s hs v hv
  exact ⟨b.1,b.2 0,b.2 1⟩

theorem one (h : ROM.Params) (p : Signcryption.Params) (i : ROMSigncryption.Implementation)
    (a : Alg) (ws : List Word) (s : State) (hs : Sized h s) (r : Word × State)
    (hr : r∈(i.out1 h a (paramsWord p) ws s).support) : Sized h r.2 ∧ r.1.length≤(i.machine a).time := by
  change r∈((i.run h a (paramsWord p) ws s).bind _).support at hr
  obtain ⟨v,hv,eq⟩ := (PMF.mem_support_bind_iff ..).mp hr
  change r∈(PMF.pure _).support at eq
  rw [PMF.mem_support_pure_iff] at eq
  subst r
  have b := primitive h p i a ws s hs v hv
  exact ⟨b.1,b.2 0⟩

theorem scheme (h : ROM.Params) (p : Signcryption.Params) (i : ROMSigncryption.Implementation)
    (cca forward bit : Bool) (q : Fin 5 × Word) (s : Joint) (hs : Sized h s.2) (r : Word × Joint)
    (hr : r∈(ROMSigncryption.handler h p i cca forward bit q s).support) :
    Sized h r.2.2 ∧ r.1.length≤cap h i := by
  unfold ROMSigncryption.handler at hr
  dsimp only at hr
  split at hr
  · split at hr
    · split at hr
      · obtain ⟨S,hS,hm⟩ := (PMF.mem_support_bind_iff ..).mp hr
        obtain ⟨R,hR,rfl⟩ := (PMF.mem_support_map_iff ..).mp hm
        obtain ⟨good,pk,sk⟩ := keys h p i _ hs S hS
        obtain ⟨good',pk',_⟩ := keys h p i _ good R hR
        refine ⟨good',?_⟩
        cases forward <;> simp [PRFMAC.length_two,PRFMAC.length_three,cap] <;> omega
      · rw [PMF.mem_support_pure_iff] at hr;simp [hr,hs]
    · rw [PMF.mem_support_pure_iff] at hr;simp [hr,hs]
  · repeat' first
      | split at hr
      | (rw [PMF.mem_support_pure_iff] at hr;simp [hr,hs])
      | (obtain ⟨v,hv,rfl⟩ := (PMF.mem_support_map_iff ..).mp hr
         simp only [ROMSigncryption.encrypt,ROMSigncryption.decrypt] at hv
         obtain ⟨ok,len⟩ := one h p i _ _ _ hs v hv
         refine ⟨ok,?_⟩
         first
         | exact len.trans (by unfold cap;omega)
         | simp only [decAnswer];split <;> simp [cap] <;> omega)

theorem mixed {n : ℕ} (h : ROM.Params) (p : Signcryption.Params) (i : ROMSigncryption.Implementation)
    (channel : Fin n → Fin 5) (cca forward bit : Bool) (q : Fin (n+1) × Word) (s : Joint)
    (hs : Sized h s.2) (r : Word × Joint) (hr : r∈(ordinary h p i channel cca forward bit q s).support) :
    Sized h r.2.2 ∧ r.1.length≤cap h i := by
  obtain ⟨j,w⟩ := q
  induction j using Fin.lastCases with
  | last =>
    simp only [ordinary,Fin.lastCases_last,liftGame] at hr
    obtain ⟨z,hz,rfl⟩ := (PMF.mem_support_map_iff ..).mp hr
    obtain ⟨ok,len⟩ := hashSize h true w s.2 hs z hz
    exact ⟨ok,len.trans (by unfold cap;omega)⟩
  | cast j => exact scheme h p i cca forward bit (channel j,w) s hs r (by simpa [ordinary] using hr)

theorem exactRun {n : ℕ} (h : ROM.Params) (p : Signcryption.Params) (i : ROMSigncryption.Implementation)
    (channel : Fin n → Fin 5) (cca forward bit : Bool) (A : Machine (n+1)) (input : Word) :
    let O := ordinary h p i channel cca forward bit
    (SigncryptionGateMachine.machine (SigncryptionGateIdentity.permit channel) (SigncryptionGateIdentity.select channel)
      (cap h i) A).runWith O input (({} : GameState),empty) = A.runWith O input ({},empty) := by
  intro O
  rw [SigncryptionGateMachine.run]
  have eq := SigncryptionGateIdentity.game h p i channel cca forward bit (cap h i) A input ({},empty)
    (fun s => Sized h s.2) (sized_empty _) (mixed h p i channel cca forward bit)
  rw [←show SigncryptionGateIdentity.lifted (({}:GameState),empty)=(false,({},empty)) from rfl,←eq,PMF.map_comp]
  exact PMF.map_id _
end Foundations.SigncryptionGateBounds
