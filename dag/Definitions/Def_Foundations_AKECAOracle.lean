import Definitions.Def_Foundations_AKERegistrationGame

/-! # Externalizing the AKE1 certificate authority
An unrestricted honest registration generates both key pairs locally. A
corrupt user supplies the keys. Each accepted registration issues one
signature through the external CA signing oracle, with the actual challenger
journal. The simulation retains only the CA public key.
-/
namespace Foundations.AKECAOracle
open SigabaNeo Cslib AKEPartner AKEExperiment AKEOneFlows AKEOneSessions AKEClockDomains AKERegistrationDomains
abbrev Journal := List (W × W)
abbrev Oracle := Fin 1 × W → StateT Journal PMF W

noncomputable def issueAt (O : Oracle) (u : Public) (log : Journal) :=
  (O (0,payload u) log).map fun x => ((⟨u,x.1⟩ : Cert),x.2)

theorem issuing (g : Config) (ask : W) (u : Public) (log : Journal) (valid : Signature.IsMsg g.a (payload u)) :
    issueAt (Signature.signOracle g.a g.CA none ask) u log =
      (issue g ask u).map fun c => (c,log++[(payload u,c.stamp)]) := by
  simp [issueAt,issue,Signature.signOracle,valid,PMF.map_comp,Function.comp_def]

def hide (s : State) := {s with authority:=(s.authority.1,[])}
def liftStep (r : Event × State) (log : Journal) := (r.1,(hide r.2,log))

noncomputable def reg (g : Config) (O : Oracle) (id : W) (s : State) (log : Journal) :=
  if id∈ids s ∨ id∈s.corrupt then PMF.pure (event [],(s,log)) else
    (PKE.keyGen g.e g.E).bind fun ek => (Signature.keyGen g.s g.S).bind fun vk =>
      (issueAt O ⟨id,ek.1,vk.1⟩ log).map fun c =>
        (event [],({s with users:=⟨c.1,ek.2,vk.2⟩::s.users},c.2))

noncomputable def corruptAt (O : Oracle) (q : W) (s : State) (log : Journal) : PMF (Event × (State × Journal)) :=
  match decodeArgs 3 q with
  | some [id,ek,vk] => if id∈ids s then PMF.pure (event [],(s,log)) else
      (issueAt O ⟨id,ek,vk⟩ log).map fun c =>
        (event (certWord c.1),(trace {s with corrupt:=id::s.corrupt} (encodeTuple [unary 0,id]),c.2))
  | _ => PMF.pure (event [],(s,log))

theorem honest_register (g : Config) (A : Machine 7) (cover : Covers g.a.msgLens (certBound g A.time))
    (id : W) (s : State) (log : Journal) (bound : id.length≤A.time) :
    (reg g (Signature.signOracle g.a g.CA none s.authority.2) id (hide s) log).map
        (fun z => (z.1,z.2.1)) = (register g id s).map (fun z => (z.1,hide z.2)) := by
  unfold reg register
  by_cases known : id∈ids s ∨ id∈s.corrupt
  · have hidden : id∈ids (hide s) ∨ id∈(hide s).corrupt := known
    simp [known,hidden,rejected]
  · have hidden : ¬(id∈ids (hide s) ∨ id∈(hide s).corrupt) := known
    simp only [known,hidden,ite_false]
    rw [PMF.map_bind,PMF.map_bind]
    apply Probability.PMF.bind_congr_on_support
    intro ek he
    rw [PMF.map_bind,PMF.map_bind]
    apply Probability.PMF.bind_congr_on_support
    intro vk hv
    rw [issuing g s.authority.2 _ log (honest g A.time cover id bound ek vk he hv)]
    rw [PMF.map_comp,PMF.map_comp,PMF.map_comp]
    rfl

theorem corrupt_register (g : Config) (A : Machine 7) (cover : Covers g.a.msgLens (certBound g A.time))
    (q : W) (s : State) (log : Journal) (bound : q.length≤A.time) :
    (corruptAt (Signature.signOracle g.a g.CA none s.authority.2) q (hide s) log).map
        (fun z => (z.1,z.2.1)) = (malicious g q s).map (fun z => (z.1,hide z.2)) := by
  unfold malicious corruptAt
  by_cases ok : ∃ id ek vk,decodeArgs 3 q=some [id,ek,vk]
  · obtain ⟨id,ek,vk,h⟩ := ok
    rw [h]
    by_cases known : id∈ids s
    · have hidden : id∈ids (hide s) := known
      simp [known,hidden,rejected]
    · have hidden : id∉ids (hide s) := known
      simp only [known,hidden,ite_false]
      rw [issuing g s.authority.2 _ log (corrupt g A.time cover q id ek vk bound h)]
      rw [PMF.map_comp,PMF.map_comp,PMF.map_comp]
      rfl
  · split
    next id ek vk h => exact False.elim (ok ⟨id,ek,vk,h⟩)
    next =>
      split
      next id ek vk h => exact False.elim (ok ⟨id,ek,vk,h⟩)
      next => simp [rejected]

end Foundations.AKECAOracle
