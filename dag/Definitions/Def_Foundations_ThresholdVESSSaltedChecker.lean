import Definitions.Def_Foundations_ThresholdVESSSaltedCompleteness

/-! A public word verifier for salted VESS. It parses the packed responses,
recomputes the complete transcript for the table challenge, and checks the
entire canonical wire proof, including its public board coordinates. -/
namespace Foundations.ThresholdVESSSaltedChecker
open SigabaNeo Cslib ROM ThresholdVESSBitPlan ThresholdVESSSimSchedule ThresholdVESSSimLaw
open ThresholdVESSProgrammedProof ThresholdVESSSaltedROM
variable {q P N k d : ℕ} [Fact q.Prime] [NeZero P] (H : Subgroup (ZMod P)ˣ)
  [Module (ZMod q) (Additive H)] [Fintype (Additive H)]
variable (g : Additive H) (pk : Fin N → Additive H) (x : Fin N → ZMod q) (B : Board (Additive H) N k d)

noncomputable def coins (b : ℕ) (raw : Word) (j : Coin N d) : ZMod q :=
  LinearSigma.unpack q b (count (Slot N d)) ((decodeTuple 4 raw).getD 1 []) (idx _ (Sum.inl j))

noncomputable def verify (w b n : ℕ) (h : ROM.Params) (s : ROM.State) (proof : Word) : Bool := Id.run do
  let fields := decodeTuple 2 proof
  let salt := fields.getD 0 []
  let raw := fields.getD 1 []
  let a := addr (ThresholdVESSSaltedROM.statement H g pk x w b B) (head raw) salt
  let some ch := s.table.lookup a | return false
  let c := ThresholdVESSSaltedROM.challenge q ch
  let v := transcript H g pk x B c (coins b raw)
  return decide (salt.length=n ∧ a.length≤h.maxInput ∧ proof=reply salt raw ∧ raw=output H g pk x B w b c v)

theorem recover (w b : ℕ) (hb : q≤2^b) (c : ZMod q) (R : Coin N d → ZMod q) :
    coins b (output H g pk x B w b c (transcript H g pk x B c R))=R := by
  funext j
  unfold coins output
  rw [show 4=[_,_,_,_].length from rfl,decodeTuple_encodeTuple]
  change LinearSigma.unpack q b _ (PrimeShamirTapeSchemes.pack b _) _=_
  rw [PrimeShamirTapeSchemes.unpack_pack hb]
  simp only [Equiv.symm_apply_apply,Sum.elim_inl]
  rcases j with ⟨ij,l⟩|i
  · fin_cases l <;> rfl
  · rfl

theorem honest (a : Fin k → ZMod q) (r : Fin N → Fin d → ZMod q) (w b n : ℕ) (hb : q≤2^b) (hd : q≤2^d)
    (h : ROM.Params) (fit : ThresholdVESSSaltedCompleteness.cap N k d w b n≤h.maxInput) (s : ROM.State)
    (y : Word × ROM.State) (hy : y∈(prover H g pk x a r w b n h s).support) :
    verify H g pk x (plan g pk x a r) w b n h y.2 y.1=true := by
  let B := plan g pk x a r
  obtain ⟨salt,ch,v,len,mem,_,eq,fits,hit⟩ := ThresholdVESSSaltedCompleteness.completeness H g pk x a r w b n hd h fit s y hy
  rw [←ThresholdVESSSimPrecision.ideal H g pk x B _] at mem
  obtain ⟨R,_,rfl⟩ := (PMF.mem_support_map_iff ..).mp mem
  let c := ThresholdVESSSaltedROM.challenge q ch
  let V := transcript H g pk x B c (R ∘ idx _)
  let raw := output H g pk x B w b c V
  change y.1=reply salt raw at eq
  change y.2.table.lookup (addr (ThresholdVESSSaltedROM.statement H g pk x w b B) (head raw) salt)=some ch at hit
  change (addr (ThresholdVESSSaltedROM.statement H g pk x w b B) (head raw) salt).length≤h.maxInput at fits
  rw [eq]
  have decode : decodeTuple 2 (reply salt raw)=[salt,raw] := decodeTuple_encodeTuple [salt,raw]
  have cr : coins b raw=R ∘ idx _ := recover H g pk x B w b hb c _
  change verify H g pk x B w b n h y.2 (reply salt raw)=true
  simp only [verify,decode,List.getD_cons_zero,List.getD_cons_succ,List.getD_nil,hit,Id.run_pure]
  simp [hit,len,fits,cr]
  rfl
end Foundations.ThresholdVESSSaltedChecker
