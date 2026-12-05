import Definitions.Def_Foundations_MACChallengeIDCachedOracle
import Definitions.Def_Foundations_SigChallengeIDHostFuel
import Definitions.Def_Foundations_MACChallengeIDLocalJournalCost

/-! # Native two-channel adapter with bounded adaptive signing storage -/
namespace Foundations.MACChallengeIDCachedMachine
open SigabaNeo Cslib
open SigChallengeIDControlPorts (W)
open MACChallengeIDLocalJournalTape (Log)
open VerificationDenyTape (history pair)
open MACChallengeIDCachedOracle (signing verifying)
open MACChallengeIDOraclePackets (mode)

def budget (T L : ℕ) := T*(4*(T+L)+5)
noncomputable def ports (T L cut : ℕ) (i : Fin 2) : Relay.FwdRoutine 24 2 :=
  if i=0 then signing T L (budget T L) else verifying T (2*(T+L)+3) T cut (budget T L)
noncomputable def machine (A : Machine 2) (L cut : ℕ) :=
  let H := ports A.time L cut
  InlineFwd.fwdMachine H A [] (∑ i,(H i).time) (L+1)

noncomputable def oracle {U : Type} (O : Fin 2 × W → StateT U PMF W) (cut : ℕ)
    (a : Fin 2 × W) : StateT (Log × U) PMF W := fun (s,u) =>
  if a.1=0 then (O (0,a.2) u).map fun r => (r.1,(a.2,r.1)::s,r.2)
  else match mode cut a.2 s with
    | some ok => PMF.pure ([ok],s,u)
    | none => (O (1,a.2) u).map fun r => (r.1.take 1,s,r.2)

theorem run {U : Type} (O : Fin 2 × W → StateT U PMF W) (A : Machine 2) (L cut : ℕ)
    (bounded : ∀ q u,∀ r∈(O (0,q) u).support,r.1.length≤L) (x : W) (u : U) :
    (machine A L cut).runWith O x u = (A.runWith (oracle O cut) x ([],u)).map (fun r => (r.1,r.2.2)) := by
  let T := A.time
  let I (j : ℕ) (s : Log) := s.length+j≤T ∧ ∀ v∈s,v.1.length≤T ∧ v.2.length≤L
  let H := ports T L cut
  apply InlineFwd.runWith_fwdMachine_fuel H A [] _ _ O history I _ (oracle O cut) _ _ _ [] _ rfl
  · intro j s hs
    exact ⟨by have := hs.1;omega,hs.2⟩
  · exact fun i => Finset.single_le_sum (fun k _ => Nat.zero_le ((H k).time)) (Finset.mem_univ i)
  · intro j i q s hq hs
    have ht : s.length≤T := by have := hs.1;omega
    have hb := (MACChallengeIDLocalJournalCost.history_size s T L hs.2).trans (Nat.mul_le_mul_right _ ht)
    fin_cases i
    · simpa [budget,MACChallengeIDOraclePackets.bank,H,ports,oracle,PMF.map_comp,Function.comp_def] using MACChallengeIDCachedOracle.sign_run O T L _ q s hq hb (bounded q)
    · have hpair (v) (hv : v∈s) : (pair v).length<2*(T+L)+3 := by
        have := hs.2 v hv
        simp only [pair,PRFMAC.length_two];omega
      convert MACChallengeIDCachedOracle.verify_run O T _ T cut _ q s hq hb ht hpair using 1 <;> try rfl
      funext t
      cases e : mode cut q s <;> simp [oracle,e,PMF.map_comp,Function.comp_def,MACChallengeIDOraclePackets.bank]
  · intro j i q s t hq hs r hr
    have ht := hs.1
    fin_cases i
    · simp only [oracle,Fin.isValue,ite_true] at hr
      obtain ⟨v,hv,rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
      have hl := bounded q t v hv
      exact ⟨⟨by simp;omega,by simpa [hs.2] using And.intro (And.intro hq hl) hs.2⟩,by dsimp;omega⟩
    · cases e : mode cut q s with
      | none =>
        simp [oracle,e] at hr
        obtain ⟨v,w,_,rfl⟩ := hr
        exact ⟨⟨by dsimp;omega,hs.2⟩,by simp⟩
      | some ok =>
        have eq : r=([ok],s,t) := by simpa [oracle,e] using hr
        subst r
        exact ⟨⟨by dsimp;omega,hs.2⟩,by simp⟩
  · simp [I,T]
end Foundations.MACChallengeIDCachedMachine
