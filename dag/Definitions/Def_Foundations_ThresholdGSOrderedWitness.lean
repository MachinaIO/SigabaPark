import Definitions.Def_Foundations_ThresholdGSWitnessCapacity
import Definitions.Def_Foundations_ThresholdGSProgrammedShares

/-! # Physical proof-game transcript on valid threshold share statements
The client submits the share exponent as witness for (ciphertext base, verification
key, decryption share), and preserves each ordinary prover reply and its state. -/
namespace Foundations.ThresholdGSOrderedWitness
open SigabaNeo Cslib Turing ROM ThresholdGSWitnessSession ThresholdElGamalFull
open ThresholdGSProgrammedShares ThresholdGSPrintedRelation ROMProofQueryGame
variable {G S : Type} [CommGroup G] {q : ℕ} [Fact q.Prime]

def job (exp : ZMod q ↪ Word) (code : G ↪ Word) (g v : G) (a : ZMod q) : Job :=
  (encodeTuple [exp a,statementWord code v (power g a) (power v a)],code (power v a))

noncomputable def oracle (desc : Word) (exp : ZMod q ↪ Word) (code : G ↪ Word) (g : G)
    (proof : Word → Word → StateT S PMF Word) : Host S :=
  fun z => proofPort (cipherRelation desc exp code g) proof z.2

noncomputable def reports (exp : ZMod q ↪ Word) (code : G ↪ Word) (g v : G)
    (proof : Word → Word → StateT S PMF Word) : List (ZMod q) → Word → S → PMF (Word × S)
  | [],a,s => PMF.pure (a,s)
  | k::ks,a,s => (proof (exp k) (statementWord code v (power g k) (power v k)) s).bind
    (fun r => reports exp code g v proof ks
      (a++MultiTapeTM.frame (encodeTuple [code (power v k),r.1])) r.2)

theorem validCalls (desc : Word) (exp : ZMod q ↪ Word) (code : G ↪ Word) (g v : G)
    (proof : Word → Word → StateT S PMF Word) (ks : List (ZMod q)) (a : Word) (s : S) :
    calls (oracle desc exp code g proof) (ks.map (job exp code g v)) a s =
      reports exp code g v proof ks a s := by
  induction ks generalizing a s with
  | nil => rfl
  | cons k ks ih =>
    simp only [List.map_cons,calls,reports,oracle,job]
    rw [show (proofPort (cipherRelation desc exp code g) proof
        (encodeTuple [exp k,statementWord code v (power g k) (power v k)])) =
        proof (exp k) (statementWord code v (power g k) (power v k)) from swapped_valid ..]
    apply congrArg (PMF.bind _)
    funext r
    exact ih _ _

theorem physical (desc : Word) (exp : ZMod q ↪ Word) (code : G ↪ Word) (g v : G)
    (proof : Word → Word → StateT S PMF Word) (ks : List (ZMod q)) (s : S) (n w L : ℕ)
    (width : ∀ a,(exp a).length=n) (grp : ∀ u,(code u).length=w)
    (reply : ∀ x y st r, r∈(proof x y st).support → r.1.length≤L) :
    let Q := 2*n+12*w+8
    let B := ThresholdGSWitnessCapacity.capacity Q w L ks.length
    let js := ks.map (job exp code g v)
    (ThresholdGSWitnessBatch.machine Q w B ks.length (store js []).length L).runWith
      (oracle desc exp code g proof) (store js []) s = reports exp code g v proof ks [] s := by
  intro Q B js
  rw [←validCalls desc exp code g v proof ks [] s]
  have ok (j : Job) (hj : j∈js) : j.1.length=Q ∧ j.2.length=w := by
    obtain ⟨k,_,rfl⟩ := List.mem_map.mp hj
    exact ⟨shareJob_width _ _ _ _ n w (width k) (grp v) (grp _) (grp _),grp _⟩
  have limit (x : Word) (st : S) (r : Word × S) (hr : r∈(oracle desc exp code g proof (0,x) st).support) : r.1.length≤L := by
    have empty (h : r∈(PMF.pure (([] : Word),st)).support) : r.1.length≤L := by
      obtain rfl := (PMF.mem_support_pure_iff ..).mp h;simp
    have unit (h : r∈((pure [] : StateT S PMF Word) st).support) : r.1.length≤L := empty h
    change r∈(proofPort _ proof x st).support at hr
    cases e : decodeArgs 2 x with
    | none => exact unit (by simpa only [proofPort,e] using hr)
    | some ws =>
      rcases ws with _|⟨a,_|⟨b,_|⟨c,cs⟩⟩⟩
      all_goals try exact unit (by simpa only [proofPort,e] using hr)
      classical
      by_cases valid : Valid (cipherRelation desc exp code g) a b
      · exact reply a b st r (by simpa only [proofPort,e,valid,ite_true] using hr)
      · exact unit (by simpa only [proofPort,e,valid,ite_false] using hr)
  have run := ThresholdGSWitnessCapacity.physical Q w L (oracle desc exp code g proof) js s limit ok
  simpa only [js,List.length_map,B] using run

end Foundations.ThresholdGSOrderedWitness
