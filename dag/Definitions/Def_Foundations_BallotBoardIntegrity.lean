import Definitions.Def_Foundations_BallotElectionBits
import Definitions.Def_Foundations_BallotTallyRange

/-! Integrity of the honest finite-bit voting protocol. Every compact proof
verifies against the final shared oracle, even when distinct voters hit the same
coordinate. The count is decoded after decrypting the aggregate ciphertext. -/
namespace Foundations.BallotBoardIntegrity
open Cslib Probability.PMF BallotProofCompression BallotProofGeneration ElGamalStatementSigma
open BallotElectionHybrid BallotElectionBits ElGamalBitCoins
variable {q : ℕ} [Fact q.Prime] {G : Type} [AddCommGroup G] [Module (ZMod q) G] [DecidableEq G] [Fintype G]

def checked (g : G) (s : Board G (ZMod q) q) := ∀ a∈s.1,
  s.2.lookup (a.1,rebuild g (identityChallenge q) a.1 a.2)=some (a.2.1+a.2.2.1)

def aggregate (sk : ZMod q) (s : Board G (ZMod q) q) :=
  (s.1.map (fun a => a.1.2.2)).sum-sk • (s.1.map (fun a => a.1.2.1)).sum

private theorem opening (g : G) (sk r : ZMod q) (b : Bool) (s : Board G (ZMod q) q)
    (p : Ticket (ZMod q) q × Log G (ZMod q)) :
    aggregate sk (post s (encrypt g (sk • g) r b) p)=aggregate sk s+b.toNat • g := by
  cases b <;> simp [aggregate,post,encrypt,smul_add,smul_comm r sk] <;> abel

private theorem preserve (g : G) (s : Board G (ZMod q) q) (ok : checked g s) (y : ElGamalStatementSigma.Cipher G)
    (t : First G) (z : ZMod q → ZMod q × ZMod q × ZMod q) (coin : ZMod q)
    (rt : ∀ c,rebuild g (identityChallenge q) y (compact c (z c))=t) :
    checked g (install s y t z coin) := by
  unfold install
  split
  · rename_i c h
    intro a ha
    change a∈(_,_)::s.1 at ha
    rcases List.mem_cons.mp ha with rfl|ha
    · change s.2.lookup (y,rebuild g _ y (compact c (z c)))=some _
      rw [rt];simpa [compact] using h
    · exact ok _ ha
  · rename_i h
    intro a ha
    change a∈(_,_)::s.1 at ha
    rcases List.mem_cons.mp ha with rfl|ha
    · change (((y,t),coin)::s.2).lookup (y,rebuild g _ y (compact coin (z coin)))=_
      rw [rt];simp [output,post,compact]
    · have old := ok a ha
      have ne : (a.1,rebuild g (identityChallenge q) a.1 a.2)≠(y,t) := by
        intro eq;rw [eq,h] at old;contradiction
      change (((y,t),coin)::s.2).lookup _=_
      rw [List.lookup_cons,show ((a.1,rebuild g (identityChallenge q) a.1 a.2)==(y,t))=false from beq_eq_false_iff_ne.mpr ne]
      exact old

private theorem step_law (g : G) (sk : ZMod q) (b : Bool) (s u : Board G (ZMod q) q) (width : ℕ)
    (ok : checked g s) (hu : u∈(step g (LinearSigma.draw q width) (LinearSigma.draws q width 3) (sk • g) b s).support) :
    checked g u ∧ aggregate sk u=aggregate sk s+b.toNat • g := by
  obtain ⟨r,_,w,_,c,_,rfl⟩ := by simpa only [step,PMF.mem_support_bind_iff,PMF.mem_support_map_iff] using hu
  let y := encrypt g (sk • g) r b
  let x := wit r b
  let t := ElGamalBitCoins.commit g x y w
  let z := ElGamalBitCoins.response x w
  have hr : (t,z)∈((bitP g (identityChallenge q)).prover x (choices g y)).support := by
    rw [←rows];exact (PMF.mem_support_map_iff ..).mpr ⟨w,mem_support_uniformOfFintype _,rfl⟩
  refine ⟨preserve g s ok y t z c (fun h => ?_),?_⟩
  · apply (reconstruct ..).mp
    apply SigmaCompose.Protocol.correct_of_hvzk _ (bit_laws g (identityChallenge q)).2 x (choices g y) (valid g _ (sk • g) r b) h (t,z h)
    exact (PMF.mem_support_map_iff ..).mpr ⟨(t,z),hr,rfl⟩
  · unfold install;split <;> apply opening

theorem run_law (g : G) (sk : ZMod q) (width : ℕ) (bs : List Bool) (s u : Board G (ZMod q) q)
    (ok : checked g s) (hu : u∈(BallotElectionBits.run g width (sk • g) bs s).support) :
    checked g u ∧ aggregate sk u=aggregate sk s+(bs.map Bool.toNat).sum • g := by
  induction bs generalizing s with
  | nil =>
    obtain rfl : u=s := (PMF.mem_support_pure_iff ..).mp hu
    simp [ok]
  | cons b bs ih =>
    obtain ⟨v,hv,hu⟩ := (PMF.mem_support_bind_iff ..).mp hu
    obtain ⟨hv₁,hv₂⟩ := step_law g sk b s v width ok hv
    obtain ⟨h₁,h₂⟩ := ih v hv₁ hu
    exact ⟨h₁,by simp [h₂,hv₂,add_nsmul,add_assoc]⟩

theorem count (g : G) (ord : addOrderOf g=q) (sk : ZMod q) (width : ℕ)
    (bs : List Bool) (small : bs.length<q) (tab : Log G (ZMod q)) (u : Board G (ZMod q) q)
    (hu : u∈(BallotElectionBits.run g width (sk • g) bs ([],tab)).support) :
    checked g u ∧ BallotTallyRange.recover g (aggregate sk u) bs.length=some (bs.map Bool.toNat).sum := by
  have ⟨ok,total⟩ := run_law g sk width bs ([],tab) u (by simp [checked]) hu
  refine ⟨ok,?_⟩
  simp [aggregate] at total
  rw [show aggregate sk u=_ from total]
  apply BallotTallyRange.recover_unique g ord _ _ small
  clear hu total ok small
  induction bs with
  | nil => simp
  | cons b bs ih => cases b <;> simp_all <;> omega
end Foundations.BallotBoardIntegrity
