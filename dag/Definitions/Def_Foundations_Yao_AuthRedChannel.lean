import Definitions.Def_Foundations_Yao_AuthRedHandler
import Definitions.Def_Foundations_Yao_AuthRedState
import Definitions.Def_Foundations_Yao_AuthRedBatch

/-! The shared inliner contract reduces to closed tape laws. The private state
is itself framed so every local machine can separate it from the reply bank.
Different channels may prefetch different host points and different widths. -/
namespace Foundations.Yao.AuthRedChannel
open SigabaNeo SigabaNeo.Tape Cslib Garbling Turing MRoutine EtMR

abbrev W := List Bool
def encode (p : Params) (κ : ℕ) (s : AuthRedInline.S p κ) :=
  MultiTapeTM.frame (AuthRedState.encode p κ s)
def bound (p : Params) (κ : ℕ) := 2*AuthRedState.bound p κ+1

theorem length_encode (p : Params) (κ : ℕ) (s : AuthRedInline.S p κ) (hs : AuthRedInline.Valid p s) :
    (encode p κ s).length ≤ bound p κ := by
  have := AuthRedState.length_encode p κ s hs
  simp only [encode,MultiTapeTM.length_frame,bound];omega

theorem channel (p : Params) (ι κ : ℕ) (F : W → W → W) (j : ℕ) (h : W → W) (o : Fin 4)
    (M : Machine) (T l : ℕ) (zs : List W) (width : ∀ z ∈ zs, z.length = ι+3)
    (q : W) (s : AuthRedInline.S p κ) (hq : q.length ≤ T) (hs : AuthRedInline.Valid p s)
    (localLaw : M.run (encodeTuple [q,encode p κ s ++ HostBatch.reply h l zs]) =
      (AuthRedInline.localO p ι κ F j h (o,q) s).map
        fun r => encodeTuple [r.1,encode p κ r.2]) :
    Relay.FwdRuns (PRF.evalOracle (ι+3) (fun z => PMF.pure (h z)))
      (AuthRedHandler.routine M T (bound p κ) l zs) (Inline.layout q [] (encode p κ s))
      fun u => (AuthRedInline.joint p ι κ F j h (o,q) (s,u)).map
        fun r => (Inline.layout q r.1 (encode p κ r.2.1),r.2.2) := by
  let μ := AuthRedInline.localO p ι κ F j h (o,q) s
  let dist := μ.map (fun r => (r.1,encode p κ r.2))
  have hpack : M.run (encodeTuple [q,encode p κ s ++ HostBatch.reply h l zs]) =
      dist.map AuthRedHandler.pack := by rw [PMF.map_comp];exact localLaw
  have he := AuthRedHandler.realizes M T (bound p κ) (ι+3) l zs width h q (encode p κ s)
    hq (length_encode p κ s hs) dist hpack
  simpa only [dist,μ,HandlerPrefix.layout,AuthRedInline.joint,PMF.map_comp,Function.comp_def] using he

theorem routine_time (M : Machine) (T E n l : ℕ) (zs : List W) (hw : ∀ z ∈ zs, z.length = n) :
    (AuthRedHandler.routine M T E l zs).time ≤
      zs.length*HostBatch.timeStep n l (T+E+zs.length*(2*l+1))+
        (2*((T+E+zs.length*(2*l+1))+1)+5)+GGMRoutine.tT T (AuthRedHandler.extra zs l E) M :=
  Nat.add_le_add_right (HostBatch.batch_time zs n l (T+E) _ hw le_rfl) _

theorem routine_states (M : Machine) (T E n l : ℕ) (zs : List W) (hw : ∀ z ∈ zs, z.length = n) :
    Fintype.card (AuthRedHandler.routine M T E l zs).State ≤
      zs.length*HostBatch.stateStep n l+60+
        (GGMRoutine.routM T (AuthRedHandler.extra zs l E) M 0).states := by
  let U := HostBatch.batch l (T+E) zs
  let V := GGMRoutine.routM T (AuthRedHandler.extra zs l E) M 0
  rw [← Nat.card_eq_fintype_card]
  change Nat.card (U.State ⊕ V.State) ≤ _
  rw [Nat.card_sum,Nat.card_eq_fintype_card,Nat.card_eq_fintype_card]
  exact Nat.add_le_add_right (HostBatch.batch_states zs n l (T+E) hw) _

end Foundations.Yao.AuthRedChannel
