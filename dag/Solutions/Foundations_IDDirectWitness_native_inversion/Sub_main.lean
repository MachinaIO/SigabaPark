import Definitions.Def_Foundations_IDDirectWitness

open SigabaNeo Cslib Foundations Foundations.IDDirectBridge Foundations.IDDirectWitness

/-- For any finite key generator and response-pair extractor, a machine inverts a public key with probability at least the squared real-game advantage minus its challenge collision term. -/
theorem solution {J : Type} [Fintype J] (p : ID.Params) (I : Impl ID.sig) (w h : ℕ)
    (D : PMF J) (key : J → W × W) (gen : ID.gen p I=D.map key)
    (wide : ∀ j,(key j).1.length=w) (keep : W → W) (good : W → W → W → W → Prop)
    (hl : ∀ j,Laws p I h (key j).1 keep (good (key j).1))
    (E : Machine) (valid : W → W → Bool) (A : Machine 3)
    (extract : ∀ j u c z d t,good (key j).1 u c z → good (key j).1 u d t → c≠d →
      ((E.run (encodeTuple [encodeTuple [encodeTuple [c,z],encodeTuple [d,t]],(key j).1])).map (valid (key j).1)) true=1) :
    let ε := prob (ID.exp p I ID.Attack.direct A) (fun o => o.2.won=true)
    ε^2-ε/2^h≤((D.bind fun j => ((machine p w h A E).run (key j).1).map (valid (key j).1)) true).toReal := by
  exact Foundations.IDDirectWitness.direct p I w h D key gen wide keep good hl E valid A extract
