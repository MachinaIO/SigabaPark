import Definitions.Def_Foundations_CramerShoup_RedDriver
import Definitions.Def_Foundations_InlineForward

/-! # Inlining an initialized Cramer–Shoup simulation

The reduction has a private store separated from the external oracle state.
Initialization can depend on the external instance and can query the external
oracle. Once the private seed is fixed, an arbitrary adaptive execution of the
two-channel adversary has exactly the law of the seeded game.
-/
namespace Foundations.CSM.RedInline
open SigabaNeo Cslib
variable {S U T : Type}

def attach (s : S) (u : U × T) : Option (S × U) × T := (some (s,u.1),u.2)

noncomputable def joint (init : List Bool → T → PMF (S × T)) (view : S → List Bool)
    (step : S → Fin 2 × List Bool → StateT (U × T) PMF (List Bool)) (u₀ : U) :
    Fin 4 × List Bool → StateT (Option (S × U) × T) PMF (List Bool) := fun (o,x) st =>
  if o = 3 then (init x st.2).map fun (s,t) => ([],attach s (u₀,t))
  else match st.1 with
  | none => PMF.pure ([],st)
  | some (s,u) =>
    if h : o.val < 2 then (step s (⟨o.val,h⟩,x) (u,st.2)).map fun (a,r) => (a,attach s r)
    else PMF.pure (view s,st)

theorem run_seed (init : List Bool → T → PMF (S × T)) (view : S → List Bool)
    (step : S → Fin 2 × List Bool → StateT (U × T) PMF (List Bool)) (u₀ : U) (A : Machine 2)
    (s : S) (u : U × T) :
    A.runWith (fun q => joint init view step u₀ (q.1.castSucc.castSucc,q.2)) (view s) (attach s u) =
      (A.runWith (step s) (view s) u).map (fun (a,r) => (a,attach s r)) := by
  apply Relay.runWith_stateMap
  intro q t
  have hn : q.1.castSucc.castSucc ≠ (3 : Fin 4) := by
    intro h; have := congrArg Fin.val h; simp at this; omega
  simp [joint,attach,hn,q.1.isLt]

theorem run_driver (C : CramerShoup.Comp) (N : ℕ) (A : Machine 2)
    (init : List Bool → T → PMF (S × T)) (view : S → List Bool)
    (step : S → Fin 2 × List Bool → StateT (U × T) PMF (List Bool)) (u₀ : U)
    (x : List Bool) (hx : x.length = N) (t : T)
    (hview : ∀ r ∈ (init x t).support, (view r.1).length ≤ redViewLen C) :
    (redDriver C N A).runWith (joint init view step u₀) x (none,t) =
      (init x t).bind fun (s,t') =>
        (A.runWith (step s) (view s) (u₀,t')).map fun (a,r) => (a,attach s r) := by
  have hi : joint init view step u₀ (3,x) (none,t) = (init x t).map (fun (s,t') => ([],attach s (u₀,t'))) := by
    simp [joint]
  have hv (s : S) (t' : T) : joint init view step u₀ (2,[]) (attach s (u₀,t')) =
      PMF.pure (view s,attach s (u₀,t')) := by simp [joint,attach]
  rw [run_redDriver C N A _ x hx _ (by
    intro a ha r hr; rw [hi,PMF.mem_support_map_iff] at ha
    obtain ⟨⟨s,t'⟩,hs,rfl⟩ := ha
    change r ∈ (joint init view step u₀ (2,[]) (attach s (u₀,t'))).support at hr
    rw [hv,PMF.mem_support_pure_iff] at hr; exact hr ▸ hview _ hs),hi,PMF.bind_map]
  apply congrArg
  funext ⟨s,t'⟩
  simp [Function.comp_def,hv,run_seed]

variable {m ops : ℕ}
noncomputable def machine (C : CramerShoup.Comp) (N : ℕ) (A : Machine 2)
    (H : Fin 4 → Relay.FwdRoutine (m+3) ops) (Q L : ℕ) (ws : List Bool) : Machine ops :=
  InlineFwd.fwdMachine H (redDriver C N A) ws Q L

theorem machine_cost (C : CramerShoup.Comp) (N : ℕ) (A : Machine 2)
    (H : Fin 4 → Relay.FwdRoutine (m+3) ops) (Q L : ℕ) (ws : List Bool) :
    (machine C N A H Q L ws).cost ≤
    (InlineFwd.fwdFactor0 H Q L ws.length * InlineFwd.wsFactor ws.length *
      (InSubmit.subFactor N * QFetchU.factor 2 0 (redViewLen C))) * A.cost := by
  apply (InlineFwd.cost_fwdMachine_le H _ ws Q L).trans
  simpa only [Nat.mul_assoc] using Nat.mul_le_mul_left
    (InlineFwd.fwdFactor0 H Q L ws.length * InlineFwd.wsFactor ws.length) (cost_redDriver C N A)

theorem machine_law (C : CramerShoup.Comp) (N : ℕ) (A : Machine 2)
    (H : Fin 4 → Relay.FwdRoutine (m+3) ops) (Q L : ℕ)
    (host : Fin ops × List Bool → StateT T PMF (List Bool))
    (init : List Bool → T → PMF (S × T)) (view : S → List Bool)
    (step : S → Fin 2 × List Bool → StateT (U × T) PMF (List Bool)) (u₀ : U)
    (enc : Option (S × U) → List Bool) (inv : Option (S × U) → Prop) (h₀ : inv none)
    (clock : ∀ o, (H o).time ≤ Q)
    (implements : ∀ o w s, w.length ≤ (redDriver C N A).time → inv s →
      Relay.FwdRuns host (H o) (Inline.layout w [] (enc s))
        (fun t => (joint init view step u₀ (o,w) (s,t)).map
          fun r => (Inline.layout w r.1 (enc r.2.1),r.2.2)))
    (preserves : ∀ o w s t, w.length ≤ (redDriver C N A).time → inv s →
      ∀ r ∈ (joint init view step u₀ (o,w) (s,t)).support, inv r.2.1 ∧ r.1.length ≤ L)
    (x : List Bool) (hx : x.length = N) (t : T)
    (hview : ∀ r ∈ (init x t).support, (view r.1).length ≤ redViewLen C) :
    (machine C N A H Q L (enc none)).runWith host x t =
      (init x t).bind fun (s,t') =>
        (A.runWith (step s) (view s) (u₀,t')).map fun (a,u) => (a,u.2) := by
  rw [machine,InlineFwd.runWith_fwdMachine H _ _ Q L host enc inv (joint init view step u₀)
    clock implements preserves none h₀ rfl,run_driver C N A init view step u₀ x hx t hview,PMF.map_bind]
  apply congrArg
  funext ⟨s,t'⟩
  rw [PMF.map_comp]
  rfl

end Foundations.CSM.RedInline
