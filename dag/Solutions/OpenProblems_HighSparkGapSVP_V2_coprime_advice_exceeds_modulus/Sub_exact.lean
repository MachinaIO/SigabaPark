import Definitions.Def_Open_HighSparkGapSVP_V2

open OpenProblems.HighSparkGapSVP_V2

theorem solution (n c q A : ℕ) (hn : 4 ≤ n) (hc : n ≤ c)
    (hq : q ≤ 2 ^ (8*(n+c+1))) (hA : 0 < A)
    (f : ThreeCNF n c → ℕ)
    (hmin : ∀ φ, isSatCNF φ → 2 ≤ f φ)
    (hdiv : ∀ φ, isSatCNF φ → f φ ∣ A)
    (hcop : ∀ φ ψ, φ ≠ ψ → isSatCNF φ → isSatCNF ψ → (f φ).Coprime (f ψ)) :
    q < A := by
  classical
  let F (u : Fin c → Fin n) : ThreeCNF n c := fun j _ => (u j, true)
  have hF : Function.Injective F := by
    intro u v h
    funext j
    exact congrArg Prod.fst (congrFun (congrFun h j) 0)
  have hsat u : isSatCNF (F u) := ⟨fun _ => true, fun _ => ⟨0,rfl⟩⟩
  have hd : (∏ u : Fin c → Fin n, f (F u)) ∣ A := by
    apply Fintype.prod_dvd_of_isRelPrime
    · exact fun u v h => Nat.coprime_iff_isRelPrime.mp (hcop _ _ (hF.ne h) (hsat u) (hsat v))
    · exact fun u => hdiv _ (hsat u)
  have hprod : 2^(n^c) ≤ ∏ u : Fin c → Fin n, f (F u) := by
    simpa [Fintype.card_fun] using Finset.prod_le_prod (s:=Finset.univ)
      (f:=fun _ : Fin c → Fin n => (2:ℕ)) (g:=fun u => f (F u)) (fun u _ => hmin _ (hsat u))
  have growth (k : ℕ) (hk : 4 ≤ k) : 8*(k+k+1) < 4^k := by
    induction k, hk using Nat.le_induction with
    | base => decide
    | succ k hk ih => rw [pow_succ]; omega
  have hnc : 8*(n+c+1) < n^c := by
    have h := growth c (by omega)
    have hp := Nat.pow_le_pow_left hn c
    omega
  exact lt_of_le_of_lt hq (lt_of_lt_of_le (Nat.pow_lt_pow_right (by decide) hnc)
    (le_trans hprod (Nat.le_of_dvd hA hd)))
