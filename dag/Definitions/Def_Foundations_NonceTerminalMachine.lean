import Definitions.Def_Foundations_NonceTerminalRoutines

namespace Foundations.NonceTerminalMachine
open SigabaNeo CSM NonceSealTape NonceTerminalLocal NonceTerminalRoutines

noncomputable def handlers (D R : ℕ) (F : Machine) (o : Fin 2) :=
  if o=0 then pass D R F else terminal D R F
noncomputable def machine (A : Machine 1) (D R : ℕ) (F : Machine) :=
  let V := core A F
  InlineFwd.fwdMachine (handlers D R F) V [] (max (pass D R F).time (terminal D R F).time) (max R F.time)
noncomputable def host {σ : Type} (O : Fin 1 × W → StateT σ PMF W) (F : Machine)
    (q : Fin 2 × W) (s : σ) : PMF (W × σ) :=
  if q.1=0 then O (0,q.2) s else (F.run q.2).map fun w => (w,s)
noncomputable def joined {σ : Type} (O : Fin 1 × W → StateT σ PMF W) (F : Machine)
    (q : Fin 2 × W) (s : Unit × σ) : PMF (W × Unit × σ) :=
  (host O F q s.2).map fun z => (z.1,(),z.2)

private theorem core_run {σ : Type} (A : Machine 1) (F : Machine) (O : Fin 1 × W → StateT σ PMF W)
    (x : W) (s : σ) : (core A F).runWith (host O F) x s =
    (A.runWith O x s).bind fun z => (F.run z.1).map fun w => (w,z.2) := by
  let J := host O F
  have inner : (fun q : Fin 1 × W => J (q.1.castSucc,q.2)) = O := by
    funext q; obtain ⟨o,w⟩ := q; obtain rfl : o=0 := Subsingleton.elim ..; rfl
  have last (w : W) (v : σ) : J (Fin.last 1,w) v = (F.run w).map (fun a => (a,v)) := by rfl
  have bound (w : W) (v : σ) : ∀ z ∈ (J (Fin.last 1,w) v).support,z.1.length≤F.time := by
    intro z hz; rw [last] at hz
    obtain ⟨a,ha,rfl⟩ := (PMF.mem_support_map_iff ..).mp hz; exact ElGamalM.length_le_time_of_mem F w a ha
  rw [core,OutQ.runWith_outQuery _ _ J x s (by rw [inner]; exact ThresholdOracleClock.halts A O x s) bound,
    inner,ThresholdOracleClock.law]
  rfl

private theorem simulate {σ : Type} (V : Machine 2) (D R : ℕ) (F : Machine) (hD : V.time≤D)
    (O : Fin 1 × W → StateT σ PMF W) (hR : ∀ w s, ∀ z ∈ (O (0,w) s).support,z.1.length≤R)
    (x : W) (s : σ) :
    (InlineFwd.fwdMachine (handlers D R F) V [] (max (pass D R F).time (terminal D R F).time) (max R F.time)).runWith O x s
      = V.runWith (host O F) x s := by
  let J := host O F
  have mapV := Relay.runWith_stateMap J (joined O F) (fun v => ((),v)) (fun _ _ => rfl) (V.machine.runOracle V.time x) s
  change V.runWith _ x ((),s) = (V.runWith J x s).map _ at mapV
  have fw := InlineFwd.runWith_fwdMachine (handlers D R F) V [] (max (pass D R F).time (terminal D R F).time)
    (max R F.time) O (fun _ : Unit => ([] : W)) (fun _ => True) (joined O F)
    (by intro o; by_cases e : o=0
        · rw [handlers,if_pos e]; exact Nat.le_max_left _ _
        · rw [handlers,if_neg e]; exact Nat.le_max_right _ _)
    (by
      intro o q _ hq _
      by_cases e : o=0
      · simpa [handlers,e,joined,host,PMF.map_comp,Function.comp_def] using pass_law O D R F q (hq.trans hD) (hR q)
      · simpa [handlers,e,joined,host,PMF.map_comp,Function.comp_def] using terminal_law O D R F q (hq.trans hD))
    (by
      intro o q _ u _ _ z hz
      obtain ⟨a,ha,rfl⟩ := (PMF.mem_support_map_iff ..).mp hz
      refine ⟨trivial,?_⟩
      unfold host at ha
      split at ha
      · exact (hR _ _ _ ha).trans (Nat.le_max_left ..)
      · obtain ⟨w,hw,rfl⟩ := (PMF.mem_support_map_iff ..).mp ha
        exact (ElGamalM.length_le_time_of_mem F _ w hw).trans (Nat.le_max_right ..))
    () trivial rfl x s
  rw [fw,mapV,PMF.map_comp]
  exact PMF.map_id _

theorem run {σ : Type} (A : Machine 1) (D R : ℕ) (F : Machine) (hD : (core A F).time ≤ D)
    (O : Fin 1 × W → StateT σ PMF W) (hR : ∀ w s, ∀ z ∈ (O (0,w) s).support,z.1.length≤R)
    (x : W) (s : σ) :
    (machine A D R F).runWith O x s = (A.runWith O x s).bind fun z => (F.run z.1).map fun w => (w,z.2) := by
  exact (simulate (core A F) D R F hD O hR x s).trans (core_run A F O x s)

end Foundations.NonceTerminalMachine
