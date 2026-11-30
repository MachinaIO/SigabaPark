import Definitions.Def_Foundations_CramerShoup_RedInstalledEnc
import Definitions.Def_Foundations_CramerShoup_RedAEDecLaw

/-! # Replay memory indexed by the one-time AE host's challenge list -/
namespace Foundations.CSM.AETrace
open SigabaNeo SigabaNeo.Tape.Prog Cslib Turing PacketCode SeedTrace QueryState CramerShoup
variable (C : Comp)
abbrev Hist := List Word
noncomputable def wrap (p : Seed) (c : Word) := encodeTuple [C.P.elt p.β,C.P.elt p.γ,tag C p,c]
noncomputable def log (p : Seed) (cs : Hist) : Log := ([],(cs.map (wrap C p)).headD [])
def good (cs : Hist) := cs.length ≤ 1 ∧ ∀ c ∈ cs, c.length ≤ Te C
noncomputable def state (p : Seed) (cs : Hist) := data C true p (log C p cs)
noncomputable def repr (p : Seed) (cs : Hist) := (packet true (state C p cs),cs)
noncomputable def forget (p : Seed) (cs : Hist) := (cs.map (wrap C p),false)

theorem fits (p : Seed) (cs : Hist) (h : good C cs) : SeedTrace.Fits C (log C p cs) := by
  cases cs with
  | nil => exact SeedTrace.empty C
  | cons c l =>
    have hc := h.2 c (by simp)
    have ht : (tag C p).length = C.P.width := length_elt _
    simp [SeedTrace.Fits,log,wrap,encodeTuple_cons,encodeTuple_nil,length_elt,ht,inspectCap]; omega

theorem history (t : ℕ) (p : Seed) (v : Valid C true t p) (cs : Hist) (h : good C cs) :
    EncHistory.history (state C p cs) = cs.map (ForwardHistory.wrapped (state C p cs)) := by
  have e := SeedTrace.history C true p (log C p cs)
  have ht := tag_eq C true t p (log C p cs) v
  have hw : ForwardHistory.wrapped (state C p cs) = wrap C p := by
    funext c; unfold ForwardHistory.wrapped wrap; rw [show (state C p cs).tag = tag C p from ht]; rfl
  rw [hw]; change EncHistory.history (data C true p (log C p cs)) = _; rw [e]
  cases cs with
  | nil => rfl
  | cons c l =>
    have hl : l = [] := by have := h.1; simpa using this
    subst l
    have hn : wrap C p c ≠ [] := by simp [wrap,encodeTuple_cons,MultiTapeTM.frame]
    simp [hist,log,hn]

noncomputable def host (b : Bool) (k : Word) := AE.ccaOracle C.pC C.e true b k
theorem host_good (b : Bool) (k : Word) (op : Fin 2) (x : Word) (cs : Hist) (h : good C cs)
    (z : Word × Hist) (hz : z ∈ (host C b k (op,x) cs).support) : good C z.2 := by
  fin_cases op
  · cases cs with
    | nil =>
      cases hm : CPACipher.lorPair C.pC b x with
      | none => simp [host,AE.ccaOracle,hm] at hz; exact hz ▸ h
      | some m =>
        simp [host,AE.ccaOracle,hm,PMF.mem_support_map_iff] at hz
        obtain ⟨c,hc,rfl⟩ := hz; rw [← cipher_raw] at hc
        have hl := decoded_length _ _ _ hc
        change c.length ≤ Te C at hl
        simpa [good] using hl
    | cons c l => simp [host,AE.ccaOracle] at hz; exact hz ▸ h
  · by_cases hm : x ∈ cs
    · simp [host,AE.ccaOracle,hm] at hz; exact hz ▸ h
    · simp [host,AE.ccaOracle,hm,PMF.mem_support_map_iff] at hz
      obtain ⟨_,_,_,rfl⟩ := hz; exact h

end Foundations.CSM.AETrace
