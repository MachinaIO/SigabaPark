import Definitions.Def_Foundations_MerkleSigningHybrid

/-! # Native real and ideal prefix-PRF games for the adaptive Merkle signer -/
namespace Foundations.MerkleSigningPRF
open SigabaNeo Cslib MerkleSigningHybrid
attribute [local irreducible] MerkleSigningHybrid.attacker Machine.runWith MerkleSigningHybrid.host MerkleSigningHybrid.input

theorem integrate {α β γ : Type} (u : PMF α) (mk : α → β) (run : β → PMF γ) (rest : α → PMF γ)
    (eq : ∀ k∈u.support,run (mk k)=rest k) : (u.map mk).bind run = u.bind rest := by
  rw [PMF.bind_map];exact Probability.PMF.bind_congr_on_support u _ _ eq

theorem games (g : Config) (A : Machine 1) (p : PRF.Params) (I : Impl PRF.sig) (F : W → W)
    (f : W → W → W) (hin : p.inLen=g.d*g.w+1) (hout : p.outLen=g.l)
    (impl : ∀ k z : W,k.length=p.keyLen → z.length=p.inLen → PRF.eval p I k z=PMF.pure (f k z))
    (wf : PRF.WellFormed p I) (gen : ∀ c : W,c.length=g.l → g.D.run c=PMF.pure (F c))
    (kw : ∀ c : W,c.length=g.l → (F c).length=g.root.length) :
    PRF.prfExp p (PRF.realFun p I) (attacker g A)=
      (uniformWord p.keyLen).bind (fun k => A.runWith (host g (f k) F) (input g) ()) ∧
    PRF.prfExp p (PRF.idealFun p) (attacker g A)=
      (Cslib.Probability.PMF.uniformOfFintype (PRF.Funs p.inLen p.outLen)).bind
        (fun t => A.runWith (host g (fun z => PRF.funWord (t (PRF.wordFun p.inLen z))) F) (input g) ()) := by
  constructor
  · unfold PRF.prfExp PRF.realFun
    apply integrate;intro k hk
    have kl:=BitString.length_of_mem_support_uniformList hk
    have eq : PRF.evalOracle p.inLen (PRF.eval p I k)=PRF.evalOracle (g.d*g.w+1) (fun z => PMF.pure (f k z)) := by
      funext q u;unfold PRF.evalOracle;rw [←hin];split
      next yes => rw [impl k q.2 kl yes]
      next => rfl
    have width (z : W) (hz : z.length=g.d*g.w+1) : (f k z).length=g.l := by
      rw [←hin] at hz
      have mem : f k z ∈ (PRF.eval p I k z).support := by rw [impl k z kl hz];simp
      exact (wf k z kl hz _ mem).trans hout
    exact (congrArg (fun O => (attacker g A).runWith O (PRF.paramsWord p) ()) eq).trans
      (fixed g A (f k) F width gen kw (PRF.paramsWord p))
  · unfold PRF.prfExp PRF.idealFun
    apply integrate;intro t _
    let H : W → W := fun z => PRF.funWord (t (PRF.wordFun p.inLen z))
    have eq:=congrArg (fun n => PRF.evalOracle n (fun z => PMF.pure (H z))) hin
    exact (congrArg (fun O => (attacker g A).runWith O (PRF.paramsWord p) ()) eq).trans
      (fixed g A H F (fun z _ =>(PRF.funWord_length _).trans hout) gen kw (PRF.paramsWord p))
end Foundations.MerkleSigningPRF
