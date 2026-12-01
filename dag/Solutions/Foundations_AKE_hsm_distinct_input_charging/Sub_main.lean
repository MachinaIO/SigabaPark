import Definitions.Def_Foundations_AKEHSMCharges

open Foundations
open SigabaNeo Cslib AKEPartner
open AKEHSMCharges

theorem solution (K : PMF W) (e : Exposure) (log : List Record) (i : Finish) (now : ℕ)
    (calls : List Access) (msg : Record → W) (a : Access)
    (journal : e.accesses=calls.map (fun x => (x.user,x.time)))
    (honest : i.peer∈e.honest) (hc : i.peer∉e.corrupt) (hp : i.peer∉e.compromised)
    (during : a∈calls) (who : a.user=i.peer) (lo : i.started≤a.time) (hi : a.time≤now)
    (distinct : (demands log i.peer msg).Nodup)
    (previous : ∀ w∈demands log i.peer msg, w∈(forUser calls i.peer).map Access.input)
    (unused : a.input∉demands log i.peer msg) :
    effective K hsm e log i now vulnerable=PMF.pure (some i.actual) := by
  exact AKEHSMCharges.charge K e log i now calls msg a journal honest hc hp during who lo hi distinct previous unused
