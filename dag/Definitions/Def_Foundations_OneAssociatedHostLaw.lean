import Definitions.Def_Foundations_OneAssociatedChoice
import Definitions.Def_Foundations_OneAssociatedStop

/-! Instantiate the physical selected-bit exchange with the actual MAC
signing host of the stopped one-time reduction and its concrete reply clock.
The same signed input and tag appear in both the MAC challenger history and
the adversary's replay record. -/
namespace Foundations.OneAssociatedHostLaw
open SigabaNeo Cslib Turing OneAssociatedGame
theorem replies (p : MAC.Params) (I : Impl MAC.sig) (km q : W) (log : List (W × W)) (z : W × List (W × W))
    (hz : z∈(MAC.signOracle p I km (0,q) log).support) : z.1.length≤(I.machine MAC.Alg.sign).time := by
  unfold MAC.signOracle at hz
  split at hz
  · obtain ⟨t,ht,rfl⟩ := (PMF.mem_support_map_iff ..).mp hz
    rw [MAC.sign,Glue.out1_eq_map _ _ rfl] at ht
    obtain ⟨raw,hr,rfl⟩ := (PMF.mem_support_map_iff ..).mp ht
    exact (ElGamalM.length_dec1_le _).trans (ElGamalM.length_le_time_of_mem _ _ _ hr)
  · obtain rfl : z=([],log) := by simpa using hz
    simp

theorem coupled (p : Params) (E : Impl Cipher.sig) (I : Impl MAC.sig) (B T : ℕ) (right : Bool)
    (ke km l r d : W) (dom : OneAssociatedStop.Domain p E ke) (ml : Cipher.IsMsg p.cipher l)
    (mr : Cipher.IsMsg p.cipher r) (ad : d.length∈p.adLens) (hp : (Cipher.paramsWord p.cipher).length≤B)
    (hk : ke.length≤B) (hl : l.length≤B) (hr : r.length≤B) (hd : d.length≤B) (ht : (E.machine Cipher.Alg.enc).time≤B)
    (hq : (encodeTuple [l,r,d]).length≤T) :
    let M := OneAssociatedChoice.core B right p.cipher E ke
    let lim := (I.machine MAC.Alg.sign).time
    let q := encodeTuple [l,r,d]
    Relay.FwdRuns (MAC.signOracle p.mac I km) (OneAssociatedExchange.handler M T lim) (Inline.layout q [] [])
      (fun log => (Cipher.enc p.cipher E ke (if right then r else l)).bind fun c =>
        (MAC.sign p.mac I km (encodeTuple [c,d])).map fun tag =>
        let w := encodeTuple [c,tag]
        (Inline.layout q w (encodeTuple [encodeTuple [w,d]]),log++[(encodeTuple [c,d],tag)])) := by
  intro M lim q
  have base := OneAssociatedChoice.challenge (MAC.signOracle p.mac I km) p.cipher E B T lim right ke l r d
    hp hk hl hr hd ht hq (replies p.mac I km)
  convert base using 1 <;> try rfl
  funext log
  apply Probability.PMF.bind_congr_on_support
  intro c hc
  have ok := dom (if right then r else l) (by split <;> assumption) c hc d ad
  simp only [MAC.signOracle,ok,ite_true,PMF.map_comp,Function.comp_def]
  rfl
end Foundations.OneAssociatedHostLaw
