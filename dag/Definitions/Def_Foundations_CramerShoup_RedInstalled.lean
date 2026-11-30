import Definitions.Def_Foundations_CramerShoup_RedPhysical
import Definitions.Def_Foundations_CramerShoup_RedTables

/-! # Forwarding inliner law for an installed table of reduction machines -/
namespace Foundations.CSM.Installed
open SigabaNeo SigabaNeo.Tape.Prog Cslib Turing PacketCode ChannelBudget RedTables

variable {channels ops : ℕ} {U : Type}
def cap : Phase ops → Cap
  | .local _ c _ => c
  | .exchange _ _ _ c _ _ => c

noncomputable def step (C : CramerShoup.Comp) (t : ℕ) (host : Fin ops × Word → StateT U PMF Word)
    (p : Phase ops) (q st : Word) (u : U) : PMF (Word × Word × U) :=
  match p with
  | .local m c init => Physical.localO C init (m.make C t) (c.get C) q st u
  | .exchange op m n c lim init => Physical.exchangeO C host op init (m.make C t) (n.make C t)
      (c.get C) (lim C) q st u

noncomputable def oracle (ph : Fin channels → Phase ops) (C : CramerShoup.Comp) (t : ℕ)
    (host : Fin ops × Word → StateT U PMF Word) (q : Fin channels × Word) (s : Word × U) :=
  step C t host (ph q.1) q.2 s.1 s.2

theorem holds (C : CramerShoup.Comp) (t : ℕ) (host : Fin ops × Word → StateT U PMF Word)
    (p : Phase ops) (q st : Word) (u : U) (r : Word × Word × U) (h : r ∈ (step C t host p q st u).support) :
    r.1.length < nn C ∧ r.2.1.length < nn C := by
  cases p with
  | «local» m c init => exact Physical.local_preserves C init _ _ _ _ u r h
  | exchange op m n c lim init => exact Physical.exchange_preserves C host op init _ _ _ _ _ _ u r h

private theorem lookup_local (ph : Fin channels → Phase ops) (C : CramerShoup.Comp) (t : ℕ) (i : Fin channels)
    (m : Family) (c : Cap) (z : Bool) (e : ph i = .local m c z) :
    routine ph C t i = LocalRoutine.routine C ops _ (m.make C t)
      (member ph C t i m (by simp [e,components])).2 (c.get C) (budget ph C t) z := by
  unfold routine; split <;> rename_i h <;> rw [h] at e <;> cases e <;> rfl

private theorem lookup_exchange (ph : Fin channels → Phase ops) (C : CramerShoup.Comp) (t : ℕ) (i : Fin channels)
    (op : Fin ops) (m n : Family) (c : Cap) (lim : CramerShoup.Comp → ℕ) (z : Bool) (e : ph i = .exchange op m n c lim z) :
    routine ph C t i = ExchangeRoutine.routine C op _ (m.make C t) (n.make C t)
      (member ph C t i m (by simp [e,components])).2 (member ph C t i n (by simp [e,components])).2
      (c.get C) (lim C) (budget ph C t) z := by
  unfold routine; split <;> rename_i h <;> rw [h] at e <;> cases e <;> rfl

theorem runs (ph : Fin channels → Phase ops) (C : CramerShoup.Comp) (t : ℕ)
    (host : Fin ops × Word → StateT U PMF Word) (i : Fin channels) (q st : Word)
    (hcap : (cap (ph i)).get C+1 ≤ nn C) (hs : st.length ≤ nn C) :
    Relay.FwdRuns host (routine (lower ∘ ph) C t i) (Inline.layout q [] st)
      (fun u => (step C t host (ph i) q st u).map fun r => (Inline.layout q r.1 r.2.1,r.2.2)) := by
  let tab := lower ∘ ph
  let B := budget tab C t
  let Mc := HashSignS.padM (tapes tab C t)
  have hB : 4*nn C+4 ≤ B := by unfold B budget; omega
  cases e : ph i with
  | «local» m c init =>
    have he : tab i = Phase.local (normalized init m) c init := by rw [show tab i = lower (ph i) from rfl,e]; rfl
    have hh := member tab C t i (normalized init m) (by simp [he,components])
    have ht := (EtMR.time_le_cost ((normalized init m).make C t)).trans hh.1
    have hl : c.get C+1 ≤ nn C := by simpa only [e,cap] using hcap
    have H := Physical.local_runs C host init Mc (m.make C t) hh.2 (c.get C) B q st hl hs hB ht
    rw [lookup_local tab C t i _ _ _ he]
    exact H
  | exchange op m n c lim init =>
    have he : tab i = Phase.exchange op (normalized false m) (normalized init n) c lim init := by
      rw [show tab i = lower (ph i) from rfl,e]; rfl
    have hm := member tab C t i (normalized false m) (by simp [he,components])
    have hn := member tab C t i (normalized init n) (by simp [he,components])
    have ht := (EtMR.time_le_cost ((normalized false m).make C t)).trans hm.1
    have ht' := (EtMR.time_le_cost ((normalized init n).make C t)).trans hn.1
    have hl : c.get C+1 ≤ nn C := by simpa only [e,cap] using hcap
    have H := Physical.exchange_runs C host op init Mc (m.make C t) (n.make C t) hm.2 hn.2
      (c.get C) (lim C) B q st hl hs hB ht ht'
    rw [lookup_exchange tab C t i _ _ _ _ _ _ he]
    exact H

theorem inlined (ph : Fin channels → Phase ops) (C : CramerShoup.Comp) (t : ℕ)
    (host : Fin ops × Word → StateT U PMF Word) (A : Machine channels) (x : Word) (u : U)
    (hc : ∀ i, (cap (ph i)).get C+1 ≤ nn C) :
    (InlineFwd.fwdMachine (routine (lower ∘ ph) C t) A [] (clock (lower ∘ ph) C t) (nn C)).runWith host x u =
      (A.runWith (oracle ph C t host) x ([],u)).map (fun r => (r.1,r.2.2)) := by
  apply InlineFwd.runWith_fwdMachine _ _ _ _ _ host id (fun st => st.length ≤ nn C) (oracle ph C t host)
  · exact fun i => (resources (lower ∘ ph) C t i).1
  · intro i w s _ hs; exact runs ph C t host i w s (hc i) hs
  · intro i w s v _ _ r hr
    have h := holds C t host (ph i) w s v r hr
    exact ⟨h.2.le,h.1.le⟩
  · simp
  · rfl

end Foundations.CSM.Installed
