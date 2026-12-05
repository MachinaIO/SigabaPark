import Definitions.Def_Foundations_ThresholdGSCiphertextClockLimit
import Definitions.Def_Foundations_ThresholdGSOrderedProver

/-! # Finite capacity of a physical strong-CCA response port
For any fixed dispatcher and workspace, there is an admissible GS ciphertext
suite whose full LR response exceeds the capacity of this port. The comparison
uses the actual word ABI on the canonical empty-message request. -/
namespace Foundations.ThresholdGSStrongReplyLimit
open SigabaNeo Cslib ROM ROMStatefulDriver ThresholdGSROMCCA ThresholdGSStrongWordClock
open ThresholdGSCiphertextClockLimit
variable {G S : Type} [CommGroup G] {q a e : ℕ} [Fact q.Prime]

theorem portWidth (F : Plan a e) (i : Fin a) (L : ℕ) (O : Fin e × Word → StateT S PMF Word)
    (z : Word) (st : Word × S) (r : Word × Word × S) (hr : r∈(ROMStatefulDriver.host F L O (i,z) st).support) :
    r.1.length≤max (headM F i).cost (tailM F i).cost := by
  unfold ROMStatefulDriver.host at hr
  split at hr
  · obtain ⟨u,hu,rfl⟩ := (PMF.mem_support_map_iff ..).mp hr
    exact (sizes _ _ _ hu).1.trans (Nat.le_max_left ..)
  · obtain ⟨p,_,hp⟩ := (PMF.mem_support_bind_iff ..).mp hr
    obtain ⟨y,_,hy⟩ := (PMF.mem_support_bind_iff ..).mp hp
    obtain ⟨u,hu,rfl⟩ := (PMF.mem_support_map_iff ..).mp hy
    exact (sizes _ _ _ hu).1.trans (Nat.le_max_right ..)

theorem truncates (I : Suite G q) (H : Word → Word) (g pk : G)
    (code : G → Word) (parse : Word → Option G) (bit : Bool) (dec : G → G)
    (F : Plan 6 3) (L : ℕ) (st : Word) (ban : Finset Word) :
    ∃ J : Suite G q,
      let O := ports (ThresholdGSROMCCA.host J H g pk bit none (fun v => pure (some (dec v)))) code parse
      let request := encodeTuple [([] : Word),[],[]]
      ((ROMStatefulDriver.host F L O (2,request) (st,ban)).map Prod.fst) ≠
        (O (1,request) ban).map Prod.fst := by
  let B := max (headM F 2).cost (tailM F 2).cost
  let J := ThresholdGSProofWidth.padded I (B+1)
  refine ⟨J,?_⟩
  intro O req eq
  have law := lr J H g pk code parse bit dec ban
  change (O (1,req) ban).map Prod.fst=answer J H g pk code at law
  obtain ⟨ct,hct⟩ := (evalH H (enc J g pk [] [])).support_nonempty
  have big := proofField I (B+1) H g pk [] [] ct hct
  let w := reply (ctWord code) (some ct)
  have mem : w∈(answer J H g pk code).support := (PMF.mem_support_map_iff ..).mpr ⟨ct,hct,rfl⟩
  rw [←law,←eq] at mem
  obtain ⟨r,hr,hrw⟩ := (PMF.mem_support_map_iff ..).mp mem
  have bound : w.length≤B := hrw ▸ portWidth F 2 L O req (st,ban) r hr
  have fld : ct.2.2.2.length ≤ (ctWord code ct).length := by simp [ctWord,GGM.length_encodeTuple'];omega
  have len : ct.2.2.2.length=B+1 := by rw [big,List.length_replicate]
  change (ctWord code ct).length+1≤B at bound
  omega

end Foundations.ThresholdGSStrongReplyLimit
