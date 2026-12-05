import Definitions.Def_Foundations_FSBatchStopCapacity

/-! # Signed ElGamal decryption substitution in the complete stopped ROM game
The public branch uses the supported retries sampled with each stopped prefix.
Under the key, decryption and saved-coordinate laws of a signed implementation,
the full output distribution incurs the retry loss plus one fresh-challenge
guess per submitted ciphertext. The continuation runs on the shared final ROM. -/
namespace Foundations.FSBatchStoppedDecrypt
open Cslib SigabaNeo ROM DLog SigmaProtocol FiatShamirROMParallelCCA FSCCABatchResume
open FSCCAReplayRecords FSCCAPublicFinish FSBatchTraceExecution FSElGamalPublicBatch FSMixedDecrypt Probability
open FSElGamalResponse
open scoped ENNReal
variable (P : ZpParams) (p : SigmaProtocol.Params) (h : ROM.Params) (pp : PKE.Params) (I : ROMPKE.Implementation) (b : Bool)
def pack (r : List Word × ROM.State) := (encodeTuple r.1,r.2)
noncomputable def publicBatch (coins : ℕ) {a : ℕ} (pk : Word) (rs : Fin a → Record) (_ : Frames Word) : Batch :=
  fun xs s => match decodeBy (Schnorr.rel P).encY pk with
  | none => PMF.pure ([],s)
  | some u => (FSMixedDecrypt.run P h u (recover P p coins u (List.ofFn rs)) xs s).map pack
abbrev SchemeLaw (n : ℕ) (A : Machine 3) := ∀ x ∈ (FSCCAPublicFinish.draw h pp I b (FSElGamalResponse.select P) A n).support,
      ∀ xs s k,x.2.1.1=Sum.inr (xs,s,k) →
      ∃ (u : Schnorr.Stmt P) (secret : ℕ),x.1.1=(Schnorr.rel P).encY u ∧
        (u.val : ZMod P.p)=Schnorr.gen P^secret ∧ ROMHashImpl.Sized h s.oracle ∧
        decrypt h pp I x.1.2 xs s.oracle=(FSMixedDecrypt.run P h u (fun t _ => PMF.pure (plain P secret t)) xs s.oracle).map pack ∧
        (∀ q c fr,fr∈x.2.1.2 → FSBatchCoordinateOrigin.privateAt h pp I b x.1.1 q c fr →
          ∃ t : FSMixedDecrypt.Cipher P,packet ((Schnorr.rel P).encY t.v) ((Schnorr.rel P).encY t.e) t.t t.z∈s.challenges ∧
            point P x.1.1 t=q ∧ checks P ((Schnorr.rel P).encY t.v) t.t c t.z=true) ∧
        ∀ w∈xs,∀ t,parse P w=some t → ∀ c,checks P ((Schnorr.rel P).encY t.v) t.t c t.z=true →
          (point P x.1.1 t).length≤h.maxInput
theorem coupled (hv : P.Valid) (n coins : ℕ) (cap : 2^p.chalLen≤P.q) (len : h.outLen=p.chalLen)
    (A : Machine 3)
    (keygen : ∀ y∈(ROMPKE.keyGen h pp I empty).support,y.2.table=[])
    (laws : SchemeLaw P h pp I b n A) :
    CloseTo (game h pp I b A (fun _ => decrypt h pp I))
      ((FSCCAPublicFinish.draw h pp I b (FSElGamalResponse.select P) A n).bind
        (FSCCAPublicFinish.simulated h pp I b A (publicBatch P p h coins)))
      (A.time*ENNReal.ofReal (1/(2:ℝ)^h.outLen+1/(n+1:ℝ))+A.time*(1/2^p.chalLen)) := by
  apply FSBatchFinishCoupling.continuation
  intro x hx good xs s k stopped
  obtain ⟨u,secret,pk,key,size,dec,privateWrites,checked⟩ := laws x hx xs s k stopped
  obtain ⟨_,small,legal⟩ := FSBatchStopCapacity.stopped h pp I b _ A n x hx xs s k stopped
  have frame (i : Fin A.time) := FSBatchFinishCoupling.source h pp I b (FSElGamalResponse.select P) A n x hx i
  have seen : (logOf x.2.1).1=some xs := by simp [logOf,stopped]
  simp only [seen,pk] at frame
  have orig (i : Fin xs.length) (t : FSMixedDecrypt.Cipher P) (eq : parse P (xs.get i)=some t) (c : Word)
      (chk : checks P ((Schnorr.rel P).encY t.v) t.t c t.z=true) (ne : (t.v.val : ZMod P.p)≠1)
      (hit : s.oracle.table.lookup (point P x.1.1 t)=some c) : ∃ (j : Fin A.time) (fr : Fr), eligible h x.2.1.2[j.val]?=some fr ∧ fr.1.1.2=point P x.1.1 t ∧ fr.2=c := by
    apply FSBatchStopCapacity.public_origin h pp I b _ A n x hx xs s k stopped _ _ hit
    · intro y hy _;simp [keygen y hy]
    · intro fr mem write
      obtain ⟨a,banned,same,accept⟩ := privateWrites _ _ fr mem write
      have wire := FSBatchCoveredCoupling.parsed P _ _ eq
      have distinct : packet ((Schnorr.rel P).encY t.v) ((Schnorr.rel P).encY t.e) t.t t.z ≠
          packet ((Schnorr.rel P).encY a.v) ((Schnorr.rel P).encY a.e) a.t a.z := by
        intro e;exact legal _ (List.get_mem ..) (wire ▸ (e.symm ▸ banned))
      obtain ⟨l,rest,tab,_⟩ := List.lookup_eq_some_iff.mp hit
      have inTab : (point P x.1.1 t,c)∈s.oracle.table := by rw [tab];exact List.mem_append_right _ (List.mem_cons_self ..)
      have hc : IsChal p c := (size _ inTab).trans len
      exact different_point P hv p coins cap x.1.1 t.v a.v _ _ _ _ _ _ c hc
        ((check P hv p coins cap _ _ _ _ hc).mp chk) ((check P hv p coins cap _ _ _ _ hc).mp accept) distinct same.symm
  simp only [pk] at checked orig
  have batch := FSBatchCoveredCoupling.bound P p h pp I b hv n coins secret cap len u key xs.get s.oracle size
    (fun i : Fin A.time => eligible h x.2.1.2[i.val]?) x.2.2 (by simpa using frame) good
    (fun i t eq c chk => checked (xs.get i) (List.get_mem ..) t eq c chk)
    orig
  rw [dec]
  have decoded : decodeBy (Schnorr.rel P).encY ((Schnorr.rel P).encY u)=some u := by
    unfold decodeBy
    have ex : ∃ a,(Schnorr.rel P).encY a=(Schnorr.rel P).encY u := ⟨u,rfl⟩
    rw [dif_pos ex]
    exact congrArg some ((Schnorr.rel P).encY.injective (Classical.choose_spec ex))
  simp only [publicBatch,pk,decoded]
  have cost : (xs.length : ℝ≥0∞)*(1/2^p.chalLen)≤A.time*(1/2^p.chalLen) := by gcongr
  simpa using (batch.map pack).mono cost
end Foundations.FSBatchStoppedDecrypt
