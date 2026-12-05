import Definitions.Def_Foundations_FiatShamirROMSigning
import CslibFrontier.Crypto.Protocols.SigmaProtocol.ForkingReduction

/-! # Forking a Fiat–Shamir signature candidate over framed word coordinates
The replay uses the same key, private randomness and signing samples twice. Challenges are
vectors of independent bits. The final verifier consumes one additional oracle answer when
its coordinate has not been queried. The result here concerns the typed replay interpreter. -/
namespace Foundations.FSSignatureReplay
open SigabaNeo Cslib ROM SigmaProtocol FiatShamirROMProgramming Probability OracleComp
open Cslib.Crypto.Protocols.ROMSignature Cslib.Crypto.Protocols.SigmaProtocol.ForkingReduction
open scoped ENNReal Real

abbrev Challenge (p : SigmaProtocol.Params) := Fin p.chalLen → Bool
abbrev Sample (p : SigmaProtocol.Params) := Word × Challenge p × Word
abbrev Client (p : SigmaProtocol.Params) := OracleComp (ForgerSpec Word Word Word (Challenge p))
  (Word × Word × Word)

noncomputable def signer (ps : Signature.Params) (p : SigmaProtocol.Params) :
    Signer Word Word Word (Challenge p) Word (Sample p) where
  fallback := ([],fun _ => false,[])
  step s m := if Signature.IsMsg ps m then
    (encodeTuple [s.1,s.2.2], some (coordinate m s.1,s.2.1,m)) else ([],none)

open Classical in
noncomputable def check {R : Relation} (ps : Signature.Params) (p : SigmaProtocol.Params)
    (I : SigabaNeo.Impl SigmaProtocol.sig) (y : R.Y) :
    Check Word Word (Challenge p) Word Word Word where
  point := coordinate
  accepts m t c z := decide (Signature.IsMsg ps m ∧ Accepting p I y t (List.ofFn c) z)
  fresh m _ log := decide (m ∉ log)

theorem rejects {R : Relation} (ps : Signature.Params) (p : SigmaProtocol.Params)
    (I : SigabaNeo.Impl SigmaProtocol.sig) (y : R.Y) :
    RejectsProgrammed (signer ps p) (check ps p I y) := by
  intro s q x c l eq m t log hx hl
  simp only [signer] at eq
  split at eq
  · cases eq
    have coords := encodeTuple_injective hx
    have hm : m=q := (List.cons.inj coords).1
    simp [check,hm,hl]
  · contradiction

variable {R : Relation} (ps : Signature.Params) (p : SigmaProtocol.Params)
    (I : SigabaNeo.Impl SigmaProtocol.sig) (y : R.Y) {Coins : Type} (first : PMF Coins)
    (A : Coins → Client p) (samples : Coins → List (Sample p))

noncomputable def replay (Q : ℕ) := Forking.fork first
    (forkingAlgorithm (Classical.arbitrary (Challenge p)) (Q+1)
      fun s => program (signer ps p) (check ps p I y) (A s) (samples s))

noncomputable def success := first.bind fun s =>
  ((interpret countingUniform (program (signer ps p) (check ps p I y) (A s) (samples s))).run 0).map
    fun ((_,o),_) => o.won

/-- The typed signature replay has the Bellare–Neven square-root loss and the exact
challenge-collision term for a dyadic hash. -/
theorem bound (Q : ℕ) (hs : ∀ s, IsCostBounded hashCost (A s) Q) :
    ((success ps p I y first A samples) true).toReal ≤
    (Q+1 : ℕ)/(2:ℝ)^p.chalLen +
      √((Q+1 : ℕ)*(((replay ps p I y first A samples Q).map Option.isSome) true).toReal) := by
  simpa [success,replay,Fintype.card_fun] using
    toReal_le_add_sqrt_fork_of_le first (signer ps p) (fun _ => check ps p I y)
      (fun _ => rejects ps p I y) A samples hs (ε := 0) (by simp)
      (by simp) le_rfl (PMF.apply_ne_top _ _)

/-- The existing Sigma extractor yields a witness for every successful replay. -/
theorem witness (ss : SpecialSound R p I) (Q : ℕ) {j : Fin (Q+1)}
    {pos pos' : Option ℕ} {o o' : Outcome Word Word (Challenge p) Word} {qs qs' : List Word}
    (mem : some (j,((pos,o),qs),((pos',o'),qs')) ∈ (replay ps p I y first A samples Q).support) :
    ∀ w ∈ (extract p I y o.commitment (List.ofFn o.challenge) o.response
      (List.ofFn o'.challenge) o'.response).support, R.IsWitWord w y := by
  obtain ⟨_,_,eq,ne,ha,hb⟩ := exists_of_mem_support_fork (signer ps p) (fun _ => check ps p I y)
    (fun _ => rejects ps p I y) A samples mem
  have he := encodeTuple_injective eq
  have ht := (List.cons.inj (List.cons.inj he).2).1
  simp only [check,decide_eq_true_eq] at ha hb
  rw [← ht] at hb
  exact ss y _ _ _ _ _ (List.length_ofFn ..) (List.length_ofFn ..)
    (fun e => ne (List.ofFn_inj.mp e)) ha.2 hb.2

/-- Run the concrete extractor on the two successful transcripts. Failure is retained as
an absent output rather than a word that could encode an empty witness. -/
noncomputable def invert (Q : ℕ) : PMF (Option Word) :=
  (replay ps p I y first A samples Q).bind fun r => match r with
    | none => PMF.pure none
    | some (_,((_,o),_),((_,v),_)) =>
      (extract p I y o.commitment (List.ofFn o.challenge) o.response
        (List.ofFn v.challenge) v.response).map some

noncomputable def signatureGame := first.bind fun s =>
  ((interpret (withSampleList (signer ps p).fallback (gameHandler (signer ps p))) (A s)).run
    (([],[]),samples s)).bind fun (cand,st,_) => finishGame (check ps p I y) (cand,st)

theorem success_eq : success ps p I y first A samples = signatureGame ps p I y first A samples := by
  unfold success signatureGame
  exact congrArg _ (funext fun s => map_run_program (signer ps p) (check ps p I y) (A s) (samples s))

open Classical in
theorem inversion (ss : SpecialSound R p I) (Q : ℕ) (hs : ∀ s, IsCostBounded hashCost (A s) Q) :
    ((signatureGame ps p I y first A samples) true).toReal ≤ (Q+1 : ℕ)/(2:ℝ)^p.chalLen +
      √((Q+1 : ℕ)*((invert ps p I y first A samples Q).toOuterMeasure
          {v | ∃ w, v=some w ∧ R.IsWitWord w y}).toReal) := by

  have mass : ((replay ps p I y first A samples Q).map Option.isSome).toOuterMeasure {true} =
      (invert ps p I y first A samples Q).toOuterMeasure {v | ∃ w, v=some w ∧ R.IsWitWord w y} := by
    rw [invert,← PMF.bind_pure_comp,PMF.toOuterMeasure_bind_apply,PMF.toOuterMeasure_bind_apply]
    apply tsum_congr
    intro r
    by_cases mem : r ∈ (replay ps p I y first A samples Q).support
    · congr 1
      rcases r with _ | ⟨j,⟨⟨pos,o⟩,qs⟩,⟨⟨pos',v⟩,qs'⟩⟩
      · simp [PMF.toOuterMeasure_pure_apply]
      · simp only [Function.comp_apply,Option.isSome_some,PMF.toOuterMeasure_map_apply,PMF.toOuterMeasure_pure_apply]
        simp only [Option.isSome_some,Set.mem_singleton_iff,ite_true]
        symm
        apply (PMF.toOuterMeasure_apply_eq_one_iff ..).mpr
        intro w hw
        exact ⟨w,rfl,witness ps p I y first A samples ss Q mem w hw⟩
    · rw [PMF.mem_support_iff,not_not] at mem
      simp [mem]
  rw [← mass,PMF.toOuterMeasure_apply_singleton]
  rw [← success_eq]
  exact bound ps p I y first A samples Q hs

end Foundations.FSSignatureReplay
