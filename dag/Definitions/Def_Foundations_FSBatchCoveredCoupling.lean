import Definitions.Def_Foundations_FSBatchTraceExecution

/-! # Full ordered ROM batch coupling from eligible saved-prefix coverage
The secret and public decryptors share the hash trace of the submitted batch.
A pre-existing coordinate requires only its matching eligible saved frame.
Fresh acceptance is charged once per submitted item; identity components and
malformed proofs require no extraction. Supports are those of the actual
retained retries. The coupling includes the complete returned list and state. -/
namespace Foundations.FSBatchCoveredCoupling
open SigabaNeo Cslib ROM SigmaProtocol DLog FSMixedDecrypt FSBatchTraceExecution FSBatchHashTrace FSElGamalResponse
open FSCCAReplayRecords FSElGamalPublicBatch FSCCASaved Probability
open scoped ENNReal
private theorem decoded {T : Type} (e : T ↪ Word) (x : Word) (v : T) (h : decodeBy e x=some v) : e v=x := by
  unfold decodeBy at h
  split at h
  · rename_i ex;obtain rfl := Option.some.inj h;exact Classical.choose_spec ex
  · contradiction
theorem parsed (P : ZpParams) (x : Word) (t : CT P) (hit : parse P x=some t) :
    FSElGamalResponse.packet ((Schnorr.rel P).encY t.v) ((Schnorr.rel P).encY t.e) t.t t.z=x := by
  unfold parse at hit
  cases e : decodeArgs 3 x with
  | none => simp [e] at hit
  | some a =>
    obtain ⟨l,wire⟩ := EtM.decodeArgs_some e
    obtain ⟨v,k,π,rfl⟩ := List.length_eq_three.mp l
    cases f : decodeArgs 2 π with
    | none => simp [e,f] at hit
    | some p =>
      obtain ⟨l',wire'⟩ := EtM.decodeArgs_some f
      obtain ⟨a,b,rfl⟩ := List.length_eq_two.mp l'
      cases u : decodeBy (Schnorr.rel P).encY v with
      | none => simp [e,f,u] at hit
      | some v' =>
        cases z : decodeBy (Schnorr.rel P).encY k with
        | none => simp [e,f,u,z] at hit
        | some e' =>
          simp [e,f,u,z] at hit
          subst t
          simpa [packet,decoded _ _ _ u,decoded _ _ _ z,wire'] using wire
variable (P : ZpParams) (p : SigmaProtocol.Params) (h : ROM.Params) (pp : PKE.Params) (I : ROMPKE.Implementation) (b : Bool)
theorem bound (hv : P.Valid) (n coins secret : ℕ) (cap : 2^p.chalLen≤P.q) (len : h.outLen=p.chalLen)
    (u : Schnorr.Stmt P) (key : (u.val : ZMod P.p)=Schnorr.gen P^secret)
    {m k : ℕ} (x : Fin m → Word) (s : ROM.State) (sz : ROMHashImpl.Sized h s)
    (frames : Fin k → Option Fr) (v : Fin k → Record)
    (src : ∀ i,v i∈(sample h pp I b (FSElGamalResponse.select P) ((Schnorr.rel P).encY u) n (some (List.ofFn x)) (frames i)).support)
    (noMiss : ∀ i,missed (v i)=false)
    (fits : ∀ i t,parse P (x i)=some t → ∀ c,checks P ((Schnorr.rel P).encY t.v) t.t c t.z=true →
      (point P ((Schnorr.rel P).encY u) t).length≤h.maxInput)
    (origin : ∀ i t,parse P (x i)=some t → ∀ c,checks P ((Schnorr.rel P).encY t.v) t.t c t.z=true →
      (t.v.val : ZMod P.p)≠1 → s.table.lookup (point P ((Schnorr.rel P).encY u) t)=some c →
      ∃ j fr,frames j=some fr ∧ fr.1.1.2=point P ((Schnorr.rel P).encY u) t ∧ fr.2=c) :
    CloseTo (FSMixedDecrypt.run P h u (fun t _ => PMF.pure (plain P secret t)) (List.ofFn x) s)
      (FSMixedDecrypt.run P h u (recover P p coins u (List.ofFn v)) (List.ofFn x) s) (m*(1/2^p.chalLen)) := by
  let pk := (Schnorr.rel P).encY u
  let ct := fun i => parse P (x i)
  let μ := scan h (fun i => (ct i).map (point P pk)) s
  let bad : Set ((Fin m → Word) × ROM.State) := {r | ∃ i,freshWin P p h pk s (ct i) (r.1 i)}
  rw [execution,execution]
  apply (Interactive.CloseTo.bind_of_eq_on μ _ _ bad ?_).mono
  · exact FSBatchHashTrace.bound P p h hv coins cap len pk s ct
  · intro r mem good
    unfold evaluate
    apply congrArg (PMF.map _)
    apply congr_answers
    intro i t eq chk
    apply Eq.symm
    apply recover_law P hv p coins secret cap u key
    intro ne
    let q := point P pk t
    have fit := fits i t eq _ chk
    have proj : r.1 i∈(μ.map (fun r => r.1 i)).support := (PMF.mem_support_map_iff ..).mpr ⟨r,mem,rfl⟩
    rw [show μ.map (fun r => r.1 i)=((ct i).map (point P pk)).elim (PMF.pure []) (fun x => read h x s) from marginal ..,show ct i=some t from eq] at proj
    change r.1 i∈(read h q s).support at proj
    rw [read_eq,if_pos fit] at proj
    cases e : s.table.lookup q with
    | none =>
      rw [e] at proj
      have width := (BitString.length_of_mem_support_uniformList proj).trans len
      exact False.elim (good ⟨i,t,eq,fit,e,ne,width,chk⟩)
    | some c =>
      rw [e] at proj
      obtain rfl : r.1 i=c := (PMF.mem_support_pure_iff ..).mp proj
      have stored : (q,r.1 i)∈s.table := by
        obtain ⟨l,rest,join,_⟩ := List.lookup_eq_some_iff.mp e
        rw [join];exact List.mem_append_right _ (List.mem_cons_self ..)
      obtain ⟨j,fr,f,addr,ans⟩ := origin i t eq _ chk ne e
      exact FSBatchRecordAgreement.verified_at P p h pp I b hv n coins cap len u (List.ofFn x) k frames v src t _ ((sz _ stored).trans len) chk
        (List.mem_ofFn.mpr ⟨i,(parsed P (x i) t eq).symm⟩) j fr f addr ans (noMiss j)
end Foundations.FSBatchCoveredCoupling
