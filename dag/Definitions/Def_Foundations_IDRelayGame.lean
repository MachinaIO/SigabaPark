import Definitions.Def_Foundations_IDRelayTape
import Definitions.Def_Foundations_IDTranscriptError

/-! # The compiled transcript relay inside the direct ID game
The direct host opens at most one verifier. This bounds the index part of
each reply independently of the adversary and makes the tape reply limit
lossless. The relay returns the original adversary output and verifier state. -/
namespace Foundations.IDRelayGame
open SigabaNeo SigabaNeo.Tape.Prog Cslib IDRelayTape
open scoped ENNReal
def Good (s : ID.GameState) := s.verifiers.length=s.attempts
noncomputable def replyLimit (I : Impl ID.sig) (M : Machine) := M.time+2*(I.machine ID.Alg.verify1).time+4
noncomputable def input (p : ID.Params) (vk : W) := encodeTuple [ID.paramsWord p,vk]

theorem verify_width (p : ID.Params) (I : Impl ID.sig) (vk w : W) (r : W × W)
    (h : r∈(ID.verify1 p I vk w).support) : r.1.length≤(I.machine ID.Alg.verify1).time := by
  rw [ID.verify1,out2,Impl.run,PMF.map_comp,PMF.mem_support_map_iff] at h
  obtain ⟨v,hv,rfl⟩ := h
  exact (SchnorrID.length_getD_decodeTuple_le _ _ _).trans (ElGamalM.length_le_time_of_mem _ _ _ hv)

theorem host (p : ID.Params) (I : Impl ID.sig) (M : Machine) (vk sk : W) (o : Fin 3)
    (w : W) (s : ID.GameState) (hs : Good s) (r : W × ID.GameState)
    (hr : r∈(SchnorrID.odir p I vk sk (o,w) s).support) :
    Good r.2 ∧ r.1.length≤replyLimit I M ∧ r.2.impersonating=(if o=0 then true else s.impersonating) := by
  rcases SchnorrID.fin3_cases o with rfl|rfl|rfl
  · rw [SchnorrID.odir_zero,PMF.mem_support_pure_iff] at hr
    subst r;exact ⟨hs,by simp,rfl⟩
  · rw [SchnorrID.odir_one] at hr
    split at hr
    · rename_i h
      obtain ⟨himp,hzero,_⟩ := SchnorrID.mayOpen_direct s |>.mp h
      rw [PMF.mem_support_map_iff] at hr
      obtain ⟨cv,hcv,rfl⟩ := hr
      have hc := verify_width p I vk w cv hcv
      have hl : s.verifiers.length=0 := hs.trans hzero
      refine ⟨by simp [Good,hl,himp,hzero],?_,rfl⟩
      simp [replyLimit,encodeTuple_cons,encodeTuple_nil,unary,hl];omega
    · rw [PMF.mem_support_pure_iff] at hr;subst r;exact ⟨hs,by simp,rfl⟩
  · rw [SchnorrID.odir_two] at hr
    split at hr <;> (try split at hr) <;> (try split at hr)
    all_goals first
      | rw [PMF.mem_support_pure_iff] at hr;subst r;exact ⟨hs,by simp,rfl⟩
      | rw [PMF.mem_support_map_iff] at hr;obtain ⟨b,_,rfl⟩ := hr
        exact ⟨by simpa [Good] using hs,by simp [encBit,replyLimit],rfl⟩

def stored (x : W) (s : ID.GameState) : S × ID.GameState := ((s.impersonating,x),s)
noncomputable def realO (p : ID.Params) (I : Impl ID.sig) (M : Machine) (vk sk : W) :=
  IDTranscript.relay (fun v => M.run (input p v)) vk (SchnorrID.odir p I vk sk)

theorem forward_state (p : ID.Params) (I : Impl ID.sig) (M : Machine) (vk sk x : W)
    (o : Fin 3) (w : W) (s : ID.GameState) (hs : Good s) :
    forward (SchnorrID.odir p I vk sk) (replyLimit I M) o w (s.impersonating,x) s =
      ((SchnorrID.odir p I vk sk) (o,w) s).map (fun r => (r.1,stored x r.2)) := by
  unfold forward
  apply Probability.PMF.map_congr_on_support
  intro r hr
  obtain ⟨_,hlen,himp⟩ := host p I M vk sk o w s hs r hr
  rw [List.take_of_length_le hlen];simp [stored,himp]

theorem projected (p : ID.Params) (I : Impl ID.sig) (M : Machine) (N : ℕ) (A : Machine 4)
    (vk sk : W) :
    (A.runWith (fun q => joint M N (replyLimit I M) (SchnorrID.odir p I vk sk) (q.1.castSucc,q.2))
      (input p vk) ((false,input p vk),{})).map (fun r => (r.1,r.2.2)) =
      A.runWith (realO p I M vk sk) (input p vk) {} := by
  let x := input p vk
  let orig := realO p I M vk sk
  let O := SchnorrID.odir p I vk sk
  let inner := fun q : Fin 4 × W => joint M N (replyLimit I M) O (q.1.castSucc,q.2)
  have step (q : Fin 4 × W) (s : ID.GameState) (hs : Good s) :
      inner q (stored x s)=(orig q s).map fun r => (r.1,stored x r.2) := by
    rcases q with ⟨o,w⟩
    fin_cases o
    · change askSim M (s.impersonating,x) s = _
      cases h : s.impersonating <;> simp [askSim,orig,realO,IDTranscript.relay,stored,h,PMF.map_comp,Function.comp_def,x]
    · exact forward_state p I M vk sk x 0 w s hs
    · exact forward_state p I M vk sk x 1 w s hs
    · exact forward_state p I M vk sk x 2 w s hs
  have inv (q : Fin 4 × W) (s : ID.GameState) (hs : Good s) (r : W × ID.GameState)
      (hr : r∈(orig q s).support) : Good r.2 := by
    rcases q with ⟨o,w⟩
    fin_cases o
    · simp only [orig,realO,IDTranscript.relay,Fin.isValue,Fin.val_zero,dite_true] at hr
      split at hr
      · rw [PMF.mem_support_pure_iff] at hr;subst r;exact hs
      · rw [PMF.mem_support_map_iff] at hr;obtain ⟨_,_,rfl⟩ := hr;exact hs
    · exact (host p I M vk sk 0 w s hs r hr).1
    · exact (host p I M vk sk 1 w s hs r hr).1
    · exact (host p I M vk sk 2 w s hs r hr).1
  have h := SchnorrID.runWith_stateMap_inv orig inner (stored x) Good step inv
    (A.machine.runOracle A.time x) {} rfl
  change ((ProbOracleComp.runWith inner _ (stored x {})).map _) = _
  rw [h,PMF.map_comp]
  exact PMF.map_id _

theorem fixed_key (p : ID.Params) (I : Impl ID.sig) (M : Machine) (N : ℕ) (A : Machine 4)
    (vk sk : W) (hlen : (input p vk).length=N) :
    (wrapper M N (replyLimit I M) A).runWith (SchnorrID.odir p I vk sk) (input p vk) {} =
      A.runWith (realO p I M vk sk) (input p vk) {} := by
  rw [run_wrapper _ _ _ _ _ _ _ hlen (by unfold replyLimit;omega)]
  exact projected p I M N A vk sk

theorem reduction (p : ID.Params) (I : Impl ID.sig) (M : Machine) (N : ℕ)
    (fixed : ∀ k∈(ID.gen p I).support,(input p k.1).length=N)
    (A : Machine 4) (δ : ℝ≥0∞)
    (close : ∀ k∈(ID.gen p I).support,
      IDTranscriptError.Close (IDTranscript.transcript p I k.1 k.2) (M.run (input p k.1)) δ)
    (event : Set (W × ID.GameState)) :
    (ID.exp p I ID.Attack.eavesdropping A).toOuterMeasure event ≤
      (ID.exp p I ID.Attack.direct (wrapper M N (replyLimit I M) A)).toOuterMeasure event + A.time*δ := by
  have h := IDTranscriptError.experiment p I A (fun vk => M.run (input p vk)) δ close event
  have eq : ID.exp p I ID.Attack.direct (wrapper M N (replyLimit I M) A) =
      IDTranscript.simulated p I (fun vk => M.run (input p vk)) A := by
    unfold ID.exp IDTranscript.simulated
    rw [PMF.bind_map]
    apply Probability.PMF.bind_congr_on_support
    intro k hk
    have f := fixed_key p I M N A k.1 k.2 (fixed k hk)
    have host_eq : SchnorrID.odir p I k.1 k.2=SchnorrID.odir p I k.1 [] := by
      funext q;rcases q with ⟨o,w⟩;fin_cases o <;> rfl
    change (wrapper M N (replyLimit I M) A).runWith (SchnorrID.odir p I k.1 k.2) (input p k.1) {} =
      A.runWith (IDTranscript.relay _ k.1 (SchnorrID.odir p I k.1 [])) (input p k.1) {}
    rw [←host_eq]
    exact f
  rwa [eq]

end Foundations.IDRelayGame
