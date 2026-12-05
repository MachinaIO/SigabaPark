import Definitions.Def_Foundations_NoncePadNativeTerminal
import Definitions.Def_Foundations_ThresholdOracleDriver

/-! Deterministic nonce tags need only a pair journal, so signing history can be updated before the pad reply. -/
namespace Foundations.NoncePadPairJournal
open SigabaNeo Cslib
abbrev W := List Bool
abbrev Log := List (W × W)
def triples (g : W → W → W) (s : Log) : List NonceMAC.Triple := s.map fun z => (z.1,g z.1 z.2,z.2)
noncomputable def route (p : NonceMAC.Params) (g : W → W → W) (q : Fin 1 × W) (s : Log) : PMF (W × Log) :=
  match decodeArgs 2 q.2 with
  | some [m,v] => if NonceMAC.IsMsg p m ∧ NonceMAC.IsNonce p v ∧ v∉s.map Prod.snd then
      PMF.pure (g m v,s++[(m,v)]) else PMF.pure ([],s)
  | _ => PMF.pure ([],s)
noncomputable def finish (p : NonceMAC.Params) (g : W → W → W) (s : Log) (q : W) : Bool :=
  match decodeArgs 3 q with
  | some [m,t,v] => decide (NonceMAC.IsMsg p m ∧ NonceMAC.IsNonce p v ∧ (m,v)∉s ∧ g m v=t)
  | _ => false

theorem serve (p : NonceMAC.Params) (I : Impl NonceMAC.sig) (k : W) (g : W → W → W)
    (hs : ∀ m v,NonceMAC.IsMsg p m → NonceMAC.IsNonce p v → NonceMAC.sign p I k m v=PMF.pure (g m v))
    (q : Fin 1 × W) (s : Log) :
    NonceMAC.signOracle p I k q (triples g s)=(route p g q s).map fun z => (z.1,triples g z.2) := by
  unfold NonceMAC.signOracle route
  cases e : decodeArgs 2 q.2 with
  | none => simp
  | some xs =>
    rcases xs with _|⟨m,_|⟨v,_|⟨z,zs⟩⟩⟩ <;> try simp
    simp only [triples,List.map_map,Function.comp_def]
    split
    · next ok => simp [hs m v ok.1 ok.2.1,List.map_append]
    · simp

theorem score (p : NonceMAC.Params) (I : Impl NonceMAC.sig) (k : W) (g : W → W → W)
    (hv : ∀ m t v,NonceMAC.IsMsg p m → NonceMAC.IsNonce p v → NonceMAC.accepts p I k m t v=PMF.pure (decide (g m v=t)))
    (q : W) (s : Log) : NonceMAC.forgeryWins p I k (triples g s) q=PMF.pure (finish p g s q) := by
  unfold NonceMAC.forgeryWins finish
  cases e : decodeArgs 3 q with
  | none => rfl
  | some xs =>
    rcases xs with _|⟨m,_|⟨t,_|⟨v,_|⟨z,zs⟩⟩⟩⟩ <;> try rfl
    have eq : (m,t,v)∈triples g s ↔ (m,v)∈s ∧ g m v=t := by
      constructor
      · rintro h
        obtain ⟨⟨a,b⟩,he,h⟩ := List.mem_map.mp h
        simp only [Prod.mk.injEq] at h
        obtain ⟨rfl,rfl,rfl⟩ := h
        exact ⟨he,rfl⟩
      · rintro ⟨he,rfl⟩;exact List.mem_map.mpr ⟨(m,v),he,rfl⟩
    by_cases hm : NonceMAC.IsMsg p m <;> by_cases hn : NonceMAC.IsNonce p v <;>
      by_cases ht : g m v=t <;> by_cases mem : (m,v)∈s <;> simp [eq,hm,hn,ht,mem,hv]

noncomputable def machine (p : NonceMAC.Params) (A : Machine 1) :=
  ThresholdOracleDriver.driver A (NonceMAC.paramsWord p) 0 1
noncomputable def host (p : NonceMAC.Params) (g : W → W → W) :=
  ThresholdOracleDriver.oracle (fun _ (s : Log) => PMF.pure s) (route p g)
    (fun w s => PMF.pure (encBit (finish p g s w),s))

theorem game (p : NonceMAC.Params) (I : Impl NonceMAC.sig) (k : W) (g : W → W → W)
    (hs : ∀ m v,NonceMAC.IsMsg p m → NonceMAC.IsNonce p v → NonceMAC.sign p I k m v=PMF.pure (g m v))
    (hv : ∀ m t v,NonceMAC.IsMsg p m → NonceMAC.IsNonce p v → NonceMAC.accepts p I k m t v=PMF.pure (decide (g m v=t)))
    (A : Machine 1) :
    ((machine p A).runWith (host p g) [] []).map (fun z => MAC.Accepts z.1)=
      (A.runWith (NonceMAC.signOracle p I k) (NonceMAC.paramsWord p) []).bind
        (fun z => NonceMAC.forgeryWins p I k z.2 z.1) := by
  have h := Relay.runWith_stateMap (route p g) (NonceMAC.signOracle p I k) (triples g) (serve p I k g hs)
    (A.machine.runOracle A.time (NonceMAC.paramsWord p)) []
  change A.runWith _ _ (triples g [])=(A.runWith _ _ []).map _ at h
  rw [show ([] : List NonceMAC.Triple)=triples g [] from rfl,h,PMF.bind_map]
  rw [machine,host,ThresholdOracleDriver.law _ _ _ _ _ _ _ (by intro w s z hz;rw [PMF.mem_support_pure_iff] at hz;subst z;simp [encBit]) _ (by simp),PMF.pure_bind,PMF.map_bind]
  apply congrArg (PMF.bind _);funext z
  simp only [Function.comp_apply,score p I k g hv,PMF.pure_map]
  cases finish p g z.2 z.1 <;> rfl
end Foundations.NoncePadPairJournal
