import Definitions.Def_Foundations_MerkleSlotSimulation
import CslibFrontier.Probability.Forking

/-! # Independent challenger keys in the adaptive Merkle simulator

For any guess in the finite slot budget, exchange its unused local coins
with the independent coins of the indexed-signature challenger. The exchange
preserves uniform measure. The resulting adaptive transcript is exactly that
of a single uniform slot table, including the public key given to the forger. -/
namespace Foundations.MerkleSlotKeys
open Cslib Cslib.Probability.PMF MerkleSlotSimulation IndexedSignatureTree MerkleTreeOracle
variable {I K S W C Coins α : Type} [DecidableEq I] {N : ℕ}

def exchange (g : Fin N) (p : Coins × (Fin N → Coins)) :=
  (p.2 g,Function.update p.2 g p.1)

theorem twice (g : Fin N) (p : Coins × (Fin N → Coins)) : exchange g (exchange g p) = p := by
  ext i <;> simp [exchange,Function.update_idem]

def perm (g : Fin N) : Equiv.Perm (Coins × (Fin N → Coins)) :=
  ⟨exchange g,exchange g,twice g,twice g⟩

def pool (gen : Coins → K × S) (fallback : K × S) (t : Fin N → Coins) (i : ℕ) :=
  if h : i<N then gen (t ⟨i,h⟩) else fallback

noncomputable def honest (keys : ℕ → K × S) (serial : K → W) (sign : S → I → W → C)
    (q : W × List I) (seen : Visits I) :=
  let next := seen ++ touched [] q.2
  PMF.pure (signPath (fun v => keys (next.idxOf v)) serial sign q.1 [] q.2,next)

theorem keyLaw (gen : Coins → K × S) (fallback : K × S) (g : Fin N)
    (p : Coins × (Fin N → Coins)) (i : ℕ) :
    (if i = g.val then gen p.1 else pool gen fallback p.2 i) =
      pool gen fallback (exchange g p).2 i := by
  by_cases hi : i = g.val
  · subst i; simp [pool,exchange,g.isLt]
  · by_cases hb : i<N
    · have hn : (⟨i,hb⟩ : Fin N) ≠ g := fun h => hi (congrArg Fin.val h)
      simp [pool,exchange,hi,hb,hn]
    · simp [pool,exchange,hi,hb]

theorem random (gen : Coins → K × S) [Fintype Coins] [Nonempty Coins] (fallback : K × S)
    (g : Fin N) (serial : K → W) (sign : S → I → W → C)
    (A : K → ProbOracleComp (SignReply I W K C) α) :
    ((uniformOfFintype Coins).bind fun coin => (uniformOfFintype (Fin N → Coins)).bind fun t =>
      let pk := (gen coin).1
      let keys := pool gen fallback t
      (ProbOracleComp.runWith (host sign (gen coin).2)
        (driver keys pk g.val serial sign (A (publicKey (I := I) keys pk g.val [] [])) []) ()).map Prod.fst) =
    (uniformOfFintype (Fin N → Coins)).bind fun t =>
      let keys := pool gen fallback t
      ProbOracleComp.runWith (honest keys serial sign) (A (keys 0).1) [] := by
  classical
  let eval := fun (t : Fin N → Coins) =>
    let keys := pool gen fallback t
    ProbOracleComp.runWith (honest keys serial sign) (A (keys 0).1) []
  let μ := uniformOfFintype (Coins × (Fin N → Coins))
  have hperm := uniformOfFintype_map_equiv (perm (Coins := Coins) g)
  have he : (μ.bind fun z => eval (exchange g z).2) = μ.bind (fun z => eval z.2) := by
    change μ.bind ((fun z => eval z.2) ∘ (perm (Coins := Coins) g)) = _
    rw [← PMF.bind_map,hperm]
  calc
    _ = μ.bind (fun z => eval (exchange g z).2) := by
      simp only [μ,← uniformOfFintype_prod,PMF.bind_bind,PMF.bind_map,Function.comp_def]
      apply Probability.PMF.bind_congr_on_support
      intro coin _
      apply Probability.PMF.bind_congr_on_support
      intro t _
      rw [execution]
      let z := (coin,t)
      have hk (seen : Visits I) (v : List I) : paired (pool gen fallback t) (gen coin).1
          (gen coin).2 g.val seen v = pool gen fallback (exchange g z).2 (seen.idxOf v) := by
        simpa [paired,z] using keyLaw gen fallback g z (seen.idxOf v)
      have hpub := visible (pool gen fallback t) (gen coin).1 (gen coin).2 g.val ([] : Visits I) []
      rw [hk] at hpub
      rw [hpub]
      unfold eval
      congr 1
      funext q seen
      simp only [reference,honest,funext (hk _)]
      rfl
    _ = _ := he.trans (by simp [μ,← uniformOfFintype_prod,PMF.bind_bind,PMF.bind_map,Function.comp_def,eval,PMF.bind_const])

end Foundations.MerkleSlotKeys
