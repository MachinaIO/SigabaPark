import Definitions.Def_Foundations_PKE_HybridInitRoutine

/-! # Composing forwarding phases at a specified store

The intermediate stores depend on the input and on the oracle reply. A pure
phase feeds its exact output into its successor. A query phase passes each
possible answer to a continuation whose clock is independent of the answer.
-/

namespace Foundations.PKE.HybridRelay

open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Turing Cslib MRoutine EtMR ElGamalM

abbrev Call {n : ℕ} := ProbOracleComp (fun _ : Fin 2 × List Bool => List Bool) (Store n)

abbrev AtStore {n : ℕ} {S : Type} (m : MultiTapePTM n Bool S (Fin 2)) (t : ℕ)
    (s : Store n) (c : Call (n := n)) :=
  m.RunsWords [] s [] t c id (fun _ => [])

section
variable {n : ℕ} {U V : Type} {m : MultiTapePTM n Bool U (Fin 2)}
  {m' : MultiTapePTM n Bool V (Fin 2)} {t t' : ℕ} {s z : Store n}

theorem thenPure (h : AtStore m t s (pure z)) {c : Call (n := n)}
    (h' : AtStore m' t' z c) : AtStore (m.seq m') (t + t') s c := by
  have a : SRuns m t (fun v => v = s) (fun _ => pure z) := by rintro _ rfl; exact h
  have b : SRuns m' t' (fun v => v = z) (fun _ => c) := by rintro _ rfl; exact h'
  simpa only [pure_bind] using a.seq b (fun _ _ _ hz => supp_pure hz) s rfl

theorem thenDraw {α : Type} (d : ProbOracleComp (fun _ : Fin 2 × List Bool => List Bool) α)
    (f : α → Store n) (g : Store n → Call (n := n))
    (h : AtStore m t s (f <$> d)) (h' : ∀ x, AtStore m' t' (f x) (g (f x))) :
    AtStore (m.seq m') (t + t') s (d >>= fun x => g (f x)) := by
  have a : SRuns m t (fun v => v = s) (fun _ => f <$> d) := by rintro _ rfl; exact h
  have b : SRuns m' t' (fun v => ∃ x, v = f x) g := by rintro _ ⟨x,rfl⟩; exact h' x
  simpa only [bind_map_left] using a.seq b (by
    intro _ _ y hy
    obtain ⟨x, _, rfl⟩ := supp_map hy
    exact ⟨x,rfl⟩) s rfl
end

noncomputable def viewM (M : Machine) (P : Prog 42) :=
  liftOps (ops' := 2) (viewPhase M P)

theorem atView (M : Machine) (P : Prog 42) (hl : P.LoopFree) (hc : P.CoinFree)
    (B : ℕ) (q : List Bool) (v : Store 42) (hv : Fits v (fun _ => B)) :
    AtStore (viewM M P) (timeBoundT P (fun _ => B)) (G M q v) (pure (G M q (P.run v))) := by
  have h := ((srunsView M P (wf_of_lf P hl) (fun _ => B)).lift (ops' := 2)) (G M q v)
    (by simpa only [G_comp] using hv)
  dsimp only at h
  rw [G_comp, denote_eq_run_of_coinFree P hc, map_pure, embedF_G, ProbOracleComp.sample_pure] at h
  exact h

theorem atPrefix (M : Machine) (L : ℕ) (q st : List Bool) (hq : q.length ≤ L + 1) :
    AtStore (takePhase (Op := Fin 2) L (eT M)) (takeTime L) (G M q (lv [] st))
      (pure (G M q (Function.update (lv [] st) 39 q))) := by
  have h := srunsTake (Op := Fin 2) L (eT M) (G M q (lv [] st)) (by simp [eT_out, eT_2, lv])
  simpa only [SchnorrIDR.take_upd, List.take_of_length_le hq] using h

theorem atQuery (M : Machine) (op : Fin 2) (lim B : ℕ) (q w : List Bool) (v : Store 42)
    (hi : v 36 = MultiTapeTM.frame w ++ List.replicate lim true) (hw : w.length ≤ B)
    (ho : v 37 = []) (hm : v 35 = []) :
    AtStore (queryPhase op (eQ M)) (queryTime B lim) (G M q v)
      ((fun r : List Bool => G M q (Function.update v 37 (r.take lim))) <$>
        ProbOracleComp.query (op,w)) := by
  have h := srunsQuery op (eQ M) lim B (fun _ => w) (G M q v)
    (by simp [eQ_in, eQ_out, eQ_2, hi, hw, ho, hm])
  simpa only [eQ_out, update_G] using h

end Foundations.PKE.HybridRelay
