import Definitions.Def_Foundations_FSElGamalPublicBatch
import Definitions.Def_Foundations_FSNativeSnapshot

/-! # Signed ElGamal coupling for jointly sampled public keys and ROM states
The secret-key decryption oracle disappears from both passes of the coupling.
Sampling only the public key and initial ROM state gives exactly the vector of
joint retry failures of the actual experiment. The result keeps correlations
between the public key and any hash queries made in key generation. -/
namespace Foundations.FSElGamalPublicKeys
open Cslib SigabaNeo ROM FSCCASaved FSSavedRun FiatShamirROMParallelCCA
open scoped ENNReal
variable (P : DLog.ZpParams) (p : SigmaProtocol.Params) (h : ROM.Params) (pp : PKE.Params)
    (I : ROMPKE.Implementation) (b : Bool)

noncomputable def game (A : Machine 3) (n : ℕ) :=
  ((ROMPKE.keyGen h pp I empty).map (fun k => (k.1.1,k.2))).bind fun k =>
    FSElGamalPublicBatch.publicRun h pp I b k.1 (FSElGamalResponse.select P k.1) A ⟨false,[],k.2⟩ n

theorem same (hlen : h.outLen=p.chalLen) (A : Machine 3) (n : ℕ) :
    FSElGamalSavedFork.experiment P p h pp I b A n=game P h pp I b A n := by
  unfold FSElGamalSavedFork.experiment game
  rw [PMF.bind_map]
  apply congrArg (PMF.bind _)
  funext k
  simp only [Function.comp_apply]
  rw [← FSElGamalPublicBatch.joint h pp I b k.1.1 _ (FiatShamirROMParallelCCA.decrypt h pp I k.1.2)]
  simp only [FSReplayFailure.joint,FSElGamalSavedFork.row_eq P p h pp I b _ hlen]

theorem bound (hlen : h.outLen=p.chalLen) (A : Machine 3) (n : ℕ) :
    (game P h pp I b A n).toOuterMeasure {v | ∃ i, v i=true} ≤
      A.time*ENNReal.ofReal (1/(2:ℝ)^h.outLen+1/(n+1:ℝ)) := by
  rw [← same P p h pp I b hlen]
  exact FSElGamalSavedFork.keyAverage P p h pp I b hlen A n

/-- The prefix sampled for a public retry contains a native multitape snapshot
and remaining fuel, with an independent challenge supplied only after pausing. -/
theorem nativeRow (hlen : h.outLen=p.chalLen) (A : Machine 3) (u : Word) (s : Session) (i : Fin A.time) :
    let O := observed h pp I b u FSCCAPublicReplay.dummy
    let x := PKE.view pp u
    let f := FSElGamalResponse.select P u
    (paths h pp I b u FSCCAPublicReplay.dummy f A s).map (fun v => v i) =
    (FSNativeSnapshot.save A.machine O (pure : Word → Split.Prog Query Word Word)
        A.time (A.machine.initialConfig x) (s,none) i.val).bind fun n =>
      let cut := FSNativeSnapshot.decode A.machine (pure : Word → Split.Prog Query Word Word) n
      (FSMultiReplay.row p.chalLen (FSElGamalSavedFork.resume P p h pp I b u cut)).map (cut,·) := by
  intro O x f
  rw [FSCCASaved.coupling]
  have eq := FSNativeSnapshot.initial A O (pure : Word → Split.Prog Query Word Word) x (s,none) i.val
  simp only [bind_pure] at eq
  rw [← eq,PMF.bind_map]
  apply congrArg (PMF.bind _)
  funext n
  dsimp only [Function.comp_apply]
  rw [← hlen,FSElGamalSavedFork.row_eq P p h pp I b u hlen]
end Foundations.FSElGamalPublicKeys
