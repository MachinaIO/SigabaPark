import Definitions.Def_Foundations_ThresholdVESSBoardProof
import Definitions.Def_Foundations_ThresholdDKGTranscript

/-! Concrete dealer transcript in the distributed encryption hybrid. The
honest proofs use the retained encryption randomness. The simulated proofs
use only the public keys, board and a freshly sampled common challenge.
Substitution has zero statistical cost across the whole dealer population
for honest-verifier interactive transcripts. -/
namespace Foundations.ThresholdVESSDistributed
open Cslib Cslib.Probability.PMF ThresholdDKGDistributedGame ThresholdFeldmanSharing ThresholdElGamalFull
open ThresholdDKGPublicSim (Vec)
variable {q k N h J d : ℕ} [Fact q.Prime] {G S : Type} [AddCommGroup G] [Module (ZMod q) G] [DecidableEq G] [Fintype G]
abbrev Ct (d : ℕ) (G : Type) := Fin d → G × G
abbrev Coins (d q : ℕ) := Fin d → ZMod q
abbrev Proof (G : Type) (q N d : ℕ) := ZMod q × ThresholdVESSSigma.Transcript G q N d
abbrev Rec (q k h J d : ℕ) (S G : Type) := ThresholdDKGTranscript.Record q k h J S (Ct d G) (Coins d q)
variable (g : G) (keys : S → Fin N → G) (x : Fin N → ZMod q) (enum : Fin J ≃ Dealers h × Fin N)

def ciphertext (pk : G) (m : ZMod q) (r : Coins d q) : Ct d G := fun j =>
  (r j • g,r j • pk+ThresholdVESSBitPlan.digit (q:=q) (ThresholdVESSBitPlan.bits d m.val j) • g)

noncomputable def draw (s : S) (i : Fin N) (m : ZMod q) : PMF (Ct d G × Coins d q) :=
  (uniformOfFintype (Coins d q)).map (fun r => (ciphertext g (keys s i) m r,r))

def read (p : ThresholdDealerSharing.Proposal N k (Multiplicative G) (Ct d G)) : ThresholdVESSBitPlan.Board G N k d :=
  ⟨p.ciphertext,fun i => (p.commitment i).toAdd⟩
def coins (z : Rec q k h J d S G) (a : Dealers h) (i : Fin N) := (z.2 (enum.symm (a,i))).2

noncomputable def honest (z : Rec q k h J d S G) (a : Dealers h) : PMF (Proof G q N d) :=
  (uniformOfFintype (ZMod q)).bind fun c => (ThresholdVESSSigma.honest g (keys z.1.1.1) x (coeff z.1 a) (coins enum z a) c).map (c,·)
noncomputable def sim (s : S) (bd : ThresholdDKGTranscript.Board N k h (Multiplicative G) (Ct d G)) (a : Dealers h) : PMF (Proof G q N d) :=
  (uniformOfFintype (ZMod q)).bind fun c => (ThresholdVESSSigma.simulate g (keys s) x (read (bd a)) c).map (c,·)

theorem on_record (setup : PMF S) (hw : q≤2^d) (z : Rec q k h J d S G)
    (hz : z∈(ThresholdDKGTranscript.records x enum (draw (d:=d) g keys) setup).support) (a : Dealers h) :
    sim g keys x z.1.1.1 (ThresholdDKGTranscript.published (Multiplicative.ofAdd g) enum z) a=honest g keys x enum z a := by
  obtain ⟨y,_,hr⟩ := (PMF.mem_support_bind_iff ..).mp hz
  obtain ⟨cs,hcs,rfl⟩ := (PMF.mem_support_map_iff ..).mp hr
  have part (i : Fin N) : (cs (enum.symm (a,i))).1=ciphertext g (keys y.1.1 i) (share (coeff y a) (x i)) (cs (enum.symm (a,i))).2 := by
    have h := (mem_support_pi_iff _ _).mp hcs (enum.symm (a,i))
    obtain ⟨r,_,eq⟩ := (PMF.mem_support_map_iff ..).mp h
    rw [←eq]
    simp [plain]
  have bd : read (ThresholdDKGTranscript.published (Multiplicative.ofAdd g) enum (y,cs) a)=
      ThresholdVESSBitPlan.plan g (keys y.1.1) x (coeff y a) (coins enum (y,cs) a) := by
    unfold read ThresholdVESSBitPlan.plan
    congr 1
    · funext i
      exact part i
    · funext j
      change (coeff y a j).val • g=(coeff y a j) • g
      rw [←Nat.cast_smul_eq_nsmul (R:=ZMod q),ZMod.natCast_zmod_val]
  unfold sim honest
  rw [bd]
  apply congrArg (PMF.bind _)
  funext c
  rw [ThresholdVESSSigma.simulation g (keys y.1.1) x (coeff y a) (coins enum (y,cs) a) c hw]

theorem board (setup : PMF S) (hw : q≤2^d) (L : Finset (Fin N)) (mal : S → Vec q k)
    (order : Fin (h+1) ≃ Dealers h) (env : ThresholdDKGTranscript.Env N k h q S (Multiplicative G) (Ct d G) (Proof G q N d)) :
    ThresholdDKGTranscript.real (Multiplicative.ofAdd g) x enum (draw (d:=d) g keys) mal (honest g keys x enum) env order setup =
      ThresholdDKGDistributedGame.real (Multiplicative.ofAdd g) x L enum (ThresholdDKGTranscript.enc (draw (d:=d) g keys)) mal setup
        (ThresholdDKGTranscript.simulated (sim g keys x) env order) := by
  classical
  let finProof : ∀ _ : Fin (h+1), Finite (Proof G q N d) := fun _ => Finite.of_fintype _
  rw [←ThresholdDKGTranscript.endpoint (Multiplicative.ofAdd g) x L enum (draw (d:=d) g keys) mal (honest g keys x enum)
    (sim g keys x) env order setup]
  unfold ThresholdDKGTranscript.real ThresholdDKGEncryptionHybrid.game
  apply Probability.PMF.bind_congr_on_support
  intro z hz
  apply congrArg (fun μ : PMF (Fin (h+1) → Proof G q N d) => μ.bind (ThresholdDKGTranscript.test (Multiplicative.ofAdd g) x enum mal env order z))
  apply congrArg (fun f : Fin (h+1) → PMF (Proof G q N d) => @pi (Fin (h+1)) _ (fun _ => Proof G q N d) finProof f)
  funext i
  simpa [ThresholdDKGEncryptionHybrid.slot,ThresholdDKGTranscript.proofAt,i.isLt] using (on_record g keys x enum setup hw z hz (order i)).symm

theorem security (setup : PMF S) (hw : q≤2^d) (L : Finset (Fin N)) (mal : S → Vec q k)
    (order : Fin (h+1) ≃ Dealers h) (env : ThresholdDKGTranscript.Env N k h q S (Multiplicative G) (Ct d G) (Proof G q N d))
    (hg : (Multiplicative.ofAdd g)^q=1) (ε : ℝ)
    (ind : ∀ i : Fin J,
      let E : Bool → PMF Bool := ThresholdDKGEncryptionHybrid.embed (seed setup)
        (encryptAt enum (ThresholdDKGTranscript.enc (draw (d:=d) g keys))) (replaceAt L enum) (plain x enum) 0
        (observe (Multiplicative.ofAdd g) x enum mal (ThresholdDKGTranscript.simulated (sim g keys x) env order)) i
      |(E false true).toReal-(E true true).toReal|≤ε) :
    |(ThresholdDKGTranscript.real (Multiplicative.ofAdd g) x enum (draw (d:=d) g keys) mal (honest g keys x enum) env order setup true).toReal-
      (ThresholdDKGDistributedGame.ideal (Multiplicative.ofAdd g) x L enum (ThresholdDKGTranscript.enc (draw (d:=d) g keys)) mal setup
        (ThresholdDKGTranscript.simulated (sim g keys x) env order) true).toReal|≤J*ε := by
  rw [board g keys x enum setup hw L mal order env]
  exact ThresholdDKGDistributedGame.security _ _ _ _ _ _ hg setup _ ε ind

end Foundations.ThresholdVESSDistributed
