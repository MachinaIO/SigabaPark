import Definitions.Def_Foundations_SchnorrIDC_SimCost

open SigabaNeo Foundations

theorem solution :
    ∃ Kr er : ℕ, ∀ (P : DLog.ZpParams) (p : ID.Params) (ℓ t : ℕ), P.Valid → 2 ^ ℓ ≤ P.q →
      ∃ (m : ℕ) (Hf : Fin 5 → Relay.FwdRoutine (m + 3) 3) (Q : ℕ)
        (tr : List Bool → PMF (List Bool)),
        (∀ o, (Hf o).time ≤ Q) ∧
        InlineFwd.fwdFactor0 Hf Q (SchnorrID.lAns P ℓ) 1 * InlineFwd.wsFactor 1 ≤
          Kr * (P.width + ℓ + t + p.secBits + 1) ^ er ∧
        (∀ x, ∀ w ∈ (tr x).support, w.length ≤ SchnorrID.lAns P ℓ) ∧
        (∀ α, α < P.q →
          tr (encodeTuple [ID.paramsWord p, SchnorrID.vkOf P α]) = SchnorrID.simTr P ℓ t α) ∧
        ∀ (τ : Type) (O' : Fin 3 × List Bool → StateT τ PMF (List Bool)) (o : Fin 5)
          (b : List Bool) (s : SchnorrID.SimSt), s.2.length ≤ SchnorrID.nIn P p + 1 →
          Relay.FwdRuns O' (Hf o) (Inline.layout b [] (SchnorrID.encSt s))
            (fun u => (SchnorrID.ojS P p ℓ tr O' (o, b) (s, u)).map
              fun r => (Inline.layout b r.1 (SchnorrID.encSt r.2.1), r.2.2)) :=
  Foundations.SchnorrIDR.simRoutines_exist_proof
