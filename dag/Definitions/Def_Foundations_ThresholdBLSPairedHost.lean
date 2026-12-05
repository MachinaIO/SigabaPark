import Definitions.Def_Foundations_ThresholdBLSDoublePort
import Definitions.Def_Foundations_ThresholdBLSHashPort

/-! One clocked two-channel machine adapts every request of a clocked client to
ordinary BLS signing and hash calls, with a joint state law for an arbitrary host. -/
namespace Foundations.ThresholdBLSPairedHost
open SigabaNeo Cslib Turing MRoutine EtMR
abbrev W := List Bool
noncomputable def work := GGMHM.idM 0
noncomputable def ports (T L : ℕ) : Fin 2 → Relay.FwdRoutine (nT work) 2 :=
  ![ThresholdBLSDoublePort.routine work T L 0,ThresholdBLSHashPort.routine work T L 0]
noncomputable def clock (T L : ℕ) := ∑ o,(ports T L o).time
def cap (L : ℕ) := 4*L+2
noncomputable def machine (A : Machine 2) (L : ℕ) := InlineFwd.fwdMachine
  (m:=42+mTapes work) (ports A.time L) A [] (clock A.time L) (cap L)

noncomputable def host {U : Type} (O : Fin 2 × W → StateT U PMF W) (L : ℕ)
    (z : Fin 2 × W) (u : U) : PMF (W × U) :=
  if z.1=0 then (O (0,z.2) u).bind fun s => (O (1,z.2) s.2).map fun h =>
    (encodeTuple [s.1.take L,h.1.take L],h.2)
  else (O (1,z.2) u).map fun h => (h.1.take L,h.2)

theorem width {U : Type} (O : Fin 2 × W → StateT U PMF W) (L : ℕ) (z : Fin 2 × W) (u : U)
    (r : W × U) (hr : r∈(host O L z u).support) : r.1.length≤cap L := by
  unfold host at hr
  split at hr
  · obtain ⟨s,_,hh⟩ := (PMF.mem_support_bind_iff ..).mp hr
    obtain ⟨h,_,rfl⟩ := (PMF.mem_support_map_iff ..).mp hh
    simp only [GGM.length_encodeTuple',List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,List.length_cons,List.length_nil,cap]
    have hs := List.length_take_le L s.1
    have hh := List.length_take_le L h.1
    omega
  · obtain ⟨h,_,rfl⟩ := (PMF.mem_support_map_iff ..).mp hr
    exact (List.length_take_le L h.1).trans (by unfold cap;omega)

theorem run {U : Type} (O : Fin 2 × W → StateT U PMF W) (A : Machine 2) (L : ℕ) (x : W) (u : U) :
    (machine A L).runWith O x u=A.runWith (host O L) x u := by
  let J := fun z (s : Unit × U) => (host O L z s.2).map fun v => (v.1,(),v.2)
  have h := InlineFwd.runWith_fwdMachine (m:=42+mTapes work) (ports A.time L) A [] (clock A.time L) (cap L)
    O (fun _ : Unit => []) (fun _ => True) J (fun o => Finset.single_le_sum (f:=fun j => (ports A.time L j).time)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ o)) (by
      intro o q s hq _
      fin_cases o
      · simpa [J,host,ports,PMF.map_bind,PMF.map_comp,Function.comp_def] using
          ThresholdBLSDoublePort.runs O work A.time L 0 q [] hq (by simp)
      · simpa [J,host,ports,PMF.map_comp,Function.comp_def] using
          ThresholdBLSHashPort.runs O work A.time L 0 q [] hq (by simp)) (by
      intro o q s t _ _ z hz
      obtain ⟨r,hr,rfl⟩ := (PMF.mem_support_map_iff ..).mp hz
      exact ⟨trivial,width O L _ _ r hr⟩) () trivial rfl x u
  rw [show (machine A L).runWith O x u=_ from h]
  have push := ProbOracleComp.runWith_map_state (host O L) J (fun t => ((),t)) (by intro;intros;rfl)
    (A.machine.runOracle A.time x) u
  unfold Machine.runWith
  rw [←push,PMF.map_comp]
  exact PMF.map_id _

end Foundations.ThresholdBLSPairedHost
