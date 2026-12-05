import Definitions.Def_Foundations_RevocationTreeSystem

open SigabaNeo Foundations Foundations.RevocationTree

theorem solution (h : ℕ) (f : Leaf h → Bool)
    (x : Leaf h) (p q : Cipher.Params) (I J : Impl Cipher.sig) (hi : Cipher.Correct p I)
    (hj : Cipher.Correct q J) (hk : q.keyLen ∈ p.msgLens) (m : Word) (hm : Cipher.IsMsg q m) :
    let L := q.msgLens.sup id
    (Setup.tableMachine h p.keyLen).cost ≤ GGMHM.KM*(3*((Setup.nodes h).length*p.keyLen)+2)^2 ∧
    (Provision.machine h p.keyLen x).cost ≤ Provision.costBound h p.keyLen ∧
    (Sender.machine h f L p q I J).cost ≤ Sender.costBound h f L p q I J ∧
    (DeviceInput.machine h f x p q I J).cost ≤ DeviceInput.costBound h f x p q I J ∧
    (∀ t : Word, t.length = (Setup.nodes h).length*p.keyLen →
      (Sender.machine h f L p q I J).run (encodeTuple [t,m]) =
        (encrypt h f p q I J (Setup.tableKey h p.keyLen t) m).map SenderOutput.wire) ∧
    System.experiment h f x p q I J m = PMF.pure (Device.output (if f x then none else some m)) := by
  exact ⟨Setup.bits_cost _, Provision.machine_cost ..,Sender.machine_cost ..,
    DeviceInput.machine_cost ..,fun t ht => Sender.machine_run _ _ _ _ _ _ _ t m ht
      (Finset.le_sup (f := id) hm), System.run_experiment h f x p q I J hi hj hk m hm⟩
