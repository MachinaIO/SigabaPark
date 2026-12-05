import Definitions.Def_Foundations_ThresholdVESSSaltedFork

/-! Public verification of a salted dealer proof makes a single ordinary
hash query. It checks the canonical proof against the returned challenge
and records verification in the public oracle log. -/
namespace Foundations.ThresholdVESSPublicVerify
open SigabaNeo Cslib ROM ThresholdVESSSimLaw ThresholdVESSBitPlan ThresholdVESSSaltedROM
open ThresholdVESSProgrammedProof ThresholdVESSSaltedChecker
variable {q P N k d : ℕ} [Fact q.Prime] [NeZero P] (H : Subgroup (ZMod P)ˣ)
  [Module (ZMod q) (Additive H)] [Fintype (Additive H)]
variable (g : Additive H) (pk : Fin N → Additive H) (x : Fin N → ZMod q) (B : Board (Additive H) N k d)

noncomputable def address (w b : ℕ) (proof : Word) :=
  let fs := decodeTuple 2 proof
  addr (ThresholdVESSSaltedROM.statement H g pk x w b B) (head (fs.getD 1 [])) (fs.getD 0 [])
noncomputable def run (w b n : ℕ) (h : ROM.Params) (proof : Word) (s : ROM.State) : PMF (Bool × ROM.State) :=
  let fs := decodeTuple 2 proof
  let salt := fs.getD 0 []
  let raw := fs.getD 1 []
  let a := address H g pk x B w b proof
  (hash h true a s).map fun y =>
    let c := ThresholdVESSSaltedROM.challenge q y.1
    let V := transcript H g pk x B c (coins b raw)
    (decide (salt.length=n ∧ a.length≤h.maxInput ∧ proof=reply salt raw ∧ raw=output H g pk x B w b c V),y.2)

theorem on_hit (w b n : ℕ) (h : ROM.Params) (s : ROM.State) (proof ch : Word)
    (fit : (address H g pk x B w b proof).length≤h.maxInput)
    (hit : s.table.lookup (address H g pk x B w b proof)=some ch) :
    run H g pk x B w b n h proof s=PMF.pure
      (verify H g pk x B w b n h s proof,record true s (address H g pk x B w b proof)) := by
  rw [run,hash_hit _ _ _ _ _ fit hit,PMF.pure_map]
  unfold address at hit
  simp only [verify,address,hit]
  rfl

theorem honest (a : Fin k → ZMod q) (r : Fin N → Fin d → ZMod q) (w b n : ℕ) (hb : q≤2^b) (hd : q≤2^d)
    (h : ROM.Params) (fit : ThresholdVESSSaltedCompleteness.cap N k d w b n≤h.maxInput) (s : ROM.State)
    (y : Word × ROM.State) (hy : y∈(prover H g pk x a r w b n h s).support) :
    let B := plan g pk x a r
    run H g pk x B w b n h y.1 y.2=PMF.pure (true,record true y.2 (address H g pk x B w b y.1)) := by
  intro B
  obtain ⟨salt,ch,v,_,_,_,eq,valid,hit⟩ := ThresholdVESSSaltedCompleteness.completeness H g pk x a r w b n hd h fit s y hy
  let raw := output H g pk x B w b (ThresholdVESSSaltedROM.challenge q ch) v
  change y.1=reply salt raw at eq
  have whereAt : address H g pk x B w b y.1=addr (ThresholdVESSSaltedROM.statement H g pk x w b B) (head raw) salt := by
    have dec : decodeTuple 2 (reply salt raw)=[salt,raw] := decodeTuple_encodeTuple [salt,raw]
    simp [address,eq,dec]
  rw [on_hit H g pk x B w b n h _ _ ch (whereAt ▸ valid) (whereAt ▸ hit)]
  rw [ThresholdVESSSaltedChecker.honest H g pk x a r w b n hb hd h fit s y hy]
end Foundations.ThresholdVESSPublicVerify
