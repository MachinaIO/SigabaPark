import Definitions.Def_Foundations_RevocationTreeHeaderMachine

open SigabaNeo Foundations Foundations.RevocationTree Foundations.RevocationTree.Receiver

theorem solution (h : ℕ) (f : Leaf h → Bool)
    (x : Leaf h) (p q : Cipher.Params) (I J : Impl Cipher.sig) (keys : Word → Word) (m : Word) :
    let a := path h x
    let B := fieldBound h I
    let n := (cover h f).length
    (machine a B n).Deterministic ∧ (machine a B n).cost ≤ costBound a.length B n ∧
    ∀ ct ∈ (encrypt h f p q I J keys m).support,
      (machine a B n).run (entries ct.1) = PMF.pure (answer (ct.1.find? fun z => decide (z.1 <+: a))) := by
  dsimp only
  exact ⟨GlueP.deterministic_boundedM _ (scan_flags ..).2 _,
    machine_cost .., fun ct hc => from_encrypt h f _ p q I J keys m ct hc⟩
