import Definitions.Def_Foundations_AKEPartner

/-! # Charging vulnerable Chapter 21 sessions to HSM queries
For an honest uncompromised peer, each previous vulnerable instance requires
one distinct HSM input. A newly needed input seen during the current instance
therefore leaves room under the book's per-user HSM quota. Repeated HSM
queries and accesses by other users are allowed.
-/
namespace Foundations.AKEHSMCharges
open SigabaNeo Cslib AKEPartner

structure Access where
  user : W
  time : ℕ
  input : W
  deriving DecidableEq

def forUser (calls : List Access) (id : W) := calls.filter (fun a => a.user==id)
def demands (log : List Record) (id : W) (msg : Record → W) :=
  (log.filter (fun r => r.cls==vulnerable && r.inst.peer==id)).map msg

private theorem count (calls : List Access) (e : Exposure) (id : W)
    (journal : e.accesses=calls.map (fun a => (a.user,a.time))) :
    accessCount e id=(forUser calls id).length := by
  simp [accessCount,journal,forUser,List.filter_map,Function.comp_def]

theorem charge (K : PMF W) (e : Exposure) (log : List Record) (i : Finish) (now : ℕ)
    (calls : List Access) (msg : Record → W) (a : Access)
    (journal : e.accesses=calls.map (fun x => (x.user,x.time)))
    (honest : i.peer∈e.honest) (hc : i.peer∉e.corrupt) (hp : i.peer∉e.compromised)
    (during : a∈calls) (who : a.user=i.peer) (lo : i.started≤a.time) (hi : a.time≤now)
    (distinct : (demands log i.peer msg).Nodup)
    (previous : ∀ w∈demands log i.peer msg, w∈(forUser calls i.peer).map Access.input)
    (unused : a.input∉demands log i.peer msg) :
    effective K hsm e log i now vulnerable=PMF.pure (some i.actual) := by
  have incl : (a.input::demands log i.peer msg).toFinset⊆((forUser calls i.peer).map Access.input).toFinset := by
    intro w hw
    simp only [List.mem_toFinset,List.mem_cons] at hw ⊢
    rcases hw with rfl|prior
    · exact List.mem_map.mpr ⟨a,by simp [forUser,during,who],rfl⟩
    · exact previous w prior
  have quota := (Finset.card_le_card incl).trans (List.toFinset_card_le _)
  rw [List.toFinset_card_of_nodup (List.nodup_cons.mpr ⟨unused,distinct⟩),List.length_cons,List.length_map] at quota
  have ok : allowed hsm e log i now=true := (hsm_accounting e log i now hc hp).mpr
    ⟨honest,⟨(a.user,a.time),journal ▸ List.mem_map.mpr ⟨a,during,rfl⟩,who,lo,hi⟩,by
      rw [count calls e _ journal]
      simpa [demands,vulnerableCount] using quota⟩
  simp [effective,vulnerable,ok]

end Foundations.AKEHSMCharges
