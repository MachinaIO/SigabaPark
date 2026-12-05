import Definitions.Def_Foundations_HashBid

open Cslib Foundations Foundations.HashBid 

theorem solution {R C : Type} {q : ℕ} [NeZero q] (coins : PMF R) (h : R → C) (g : R → ZMod q) (D : C × ZMod q → Bool) (m n : ZMod q) (o : R) : (∀ a b, m ≠ n → weak h g m a = weak h g n b → a ≠ b ∧ h a = h b) ∧
    (shifted (1 : ZMod q) (weak h g m o) = weak h g (m+1) o ∧
       (m.val+1 < q → m.val < (m+1).val)) ∧
    (let real := coins.map (fun r => (h r,g r))
     let ideal := masked coins h
     |accept (coins.map (weak h g m)) D - accept (coins.map (weak h g n)) D| ≤
      |accept real (D ∘ shifted m) - accept ideal (D ∘ shifted m)| +
      |accept real (D ∘ shifted n) - accept ideal (D ∘ shifted n)|) := ⟨fun a b => weak_binding h g m n a b,⟨update h g m 1 o,higher m⟩,hiding_bound coins h g D m n⟩
