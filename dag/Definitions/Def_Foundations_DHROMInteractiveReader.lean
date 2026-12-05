import Definitions.Def_Foundations_DHROMTerminalReader

/-! # Native ROM log extraction with live interactive DH tests
The first ports forward the challenger's decision tests. The next port
uses a private lazy random oracle. A final port applies a native decoder
to its log. The decision and ROM histories can depend on one another. -/
namespace Foundations.DHROMInteractiveReader
open SigabaNeo Cslib ROM ROMKDF CacheEncoding DHROMTerminalReader
variable {k : ℕ}

def route : Fin ((k+1)+1) → Option (Fin k) := Fin.lastCases none DHROMDecisionHash.route
noncomputable def localM (h : ROM.Params) (T : ℕ) (P : Machine) : Fin ((k+1)+1) → Machine :=
  Fin.lastCases (reader h T P) (fun _ => DHROMDecisionHash.localM h T)
noncomputable def read (P : Machine) (s : State) := (P.run (log s)).map fun w => (w,s)
noncomputable def steps (F : Word → StateT State PMF Word) (P : Machine) :
    Fin ((k+1)+1) → Word → StateT State PMF Word :=
  Fin.lastCases (fun _ => read P) (fun _ => F)

noncomputable def host {U : Type} (h : ROM.Params) (P : Machine) (O : Fin k × Word → StateT U PMF Word) :=
  ChapterThirteenPrivateStore.host route (steps (ROM.hash h true) P) O

def cap (h : ROM.Params) (P : Machine) := h.outLen+P.time+1
noncomputable def native (h : ROM.Params) (P : Machine) (B : Machine ((k+1)+1)) :=
  DHROMDecisionAdversary.machine route (localM h B.time P) (DHROMDecisionHash.space h B.time)
    (cap h P) B (enc B.time empty)

theorem bounded {U : Type} (h : ROM.Params) (P : Machine) (B : Machine ((k+1)+1))
    (O : Fin k × Word → StateT U PMF Word) (input : Word) (u : U)
    (small : ∀ q v r,r∈(O q v).support → r.1.length≤1) :
    (native h P B).runWith O input u =
      (B.runWith (ChapterThirteenPrivateStore.host route (steps (BoundedHost.hash h B.time) P) O) input (empty,u)).map
        (fun z => (z.1,z.2.2)) := by
  apply ChapterThirteenPrivateStore.run (Good:=BoundedHost.Good h B.time B.time)
  · exact BoundedHost.initial ..
  · exact size h B.time B.time
  · intro q s r hr
    exact (small _ _ _ hr).trans (by simp [cap])
  · intro j q s hq hs _
    induction j using Fin.lastCases with
    | last => simpa [localM,steps,read,PMF.map_comp,Function.comp_def] using readLaw h B.time P q s hq hs
    | cast j => simpa [localM,steps] using DHROMDecisionHash.localLaw h B.time q s hq hs
  · intro j q s hq hs r hr
    induction j using Fin.lastCases with
    | last =>
      simp only [steps,Fin.lastCases_last,read] at hr
      obtain ⟨z,hz,rfl⟩ := (PMF.mem_support_map_iff ..).mp hr
      exact ⟨hs,(ElGamalM.length_le_time_of_mem P _ _ hz).trans (by dsimp [cap];omega)⟩
    | cast j =>
      simp only [steps,Fin.lastCases_castSucc] at hr
      obtain ⟨good,len⟩ := BoundedHost.step h B.time B.time q s hq hs r hr
      exact ⟨good,len.trans (by dsimp [cap];omega)⟩

theorem exactRun {U : Type} (h : ROM.Params) (P : Machine) (B : Machine ((k+1)+1))
    (O : Fin k × Word → StateT U PMF Word) (input : Word) (u : U)
    (small : ∀ q v r,r∈(O q v).support → r.1.length≤1) :
    (native h P B).runWith O input u =
      (B.runWith (host h P O) input (empty,u)).map (fun z => (z.1,z.2.2)) := by
  rw [bounded h P B O input u small]
  apply congrArg (PMF.map _)
  symm
  have bd := (Turing.MultiTapePTM.query_bounds_runOracle B.machine B.time input).1
  apply PKE.runWith_congr_budget _ _ (fun s => s.1.publicLog.length) B.time _ _
    (bd.of_le (by intro e;rcases e with _|_ <;> simp)) (empty,u) (by simp [empty])
  · rintro ⟨j,w⟩ s active
    induction j using Fin.lastCases with
    | last => simp [host,ChapterThirteenPrivateStore.host,route,steps]
    | cast j => simp [host,ChapterThirteenPrivateStore.host,route,steps,BoundedHost.hash,active]
  · rintro ⟨j,w⟩ s r hr
    induction j using Fin.lastCases with
    | last =>
      simp [host,ChapterThirteenPrivateStore.host,route,steps,read,PMF.map_comp,Function.comp_def] at hr
      obtain ⟨z,hz,eq⟩ := hr
      cases eq
      simp
    | cast j =>
      simp only [host,ChapterThirteenPrivateStore.host,route,steps,Fin.lastCases_castSucc] at hr
      split at hr
      · obtain ⟨z,hz,rfl⟩ := (PMF.mem_support_map_iff ..).mp hr
        simp [hash_logged h _ _ _ hz]
      · obtain ⟨z,_,rfl⟩ := (PMF.mem_support_map_iff ..).mp hr
        simp
end Foundations.DHROMInteractiveReader
