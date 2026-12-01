import Definitions.Def_Foundations_SigncryptionRandomPort
import Definitions.Def_Foundations_SigncryptionDecisionFrame
/-! # Native adaptive six-channel relay with stochastic signature admission
Every decision and continuation is a tape machine. The local controls can
sample coins before deciding whether to consume an external oracle response.
The two remote services share a single host state across all six channels. -/
namespace Foundations.SigncryptionSixRelay
open SigabaNeo Cslib Turing
abbrev W := List Bool
structure Config where
  pre : Fin 6 → Machine
  post : Fin 6 → Machine
  port : Fin 6 → Fin 2
  limit : ℕ
noncomputable def bound (c : Config) := Finset.univ.sup fun j=>(c.post j).time
noncomputable def slots (c : Config) := Finset.univ.sup fun j=>max (SigncryptionDecisionFrame.machine (c.pre j)).tapes (c.post j).tapes
noncomputable def ports (c : Config) : IDWholeRelay.Ports 6 2 where
  carrier := HashSignS.padM (slots c)
  pre := fun j=>SigncryptionDecisionFrame.machine (c.pre j)
  post := c.post
  preFit := fun j=>(le_max_left ..).trans (Finset.le_sup (f:=fun j=>max (SigncryptionDecisionFrame.machine (c.pre j)).tapes (c.post j).tapes) (Finset.mem_univ j))
  postFit := fun j=>(le_max_right ..).trans (Finset.le_sup (f:=fun j=>max (SigncryptionDecisionFrame.machine (c.pre j)).tapes (c.post j).tapes) (Finset.mem_univ j))
  port := c.port
  limit := c.limit
  stateCap := bound c
noncomputable def joint {U : Type} (c : Config) (O : Fin 2 × W → StateT U PMF W)
    (q : Fin 6 × W) (s : W × U) :=
  (((ports c).pre q.1).run (encodeTuple [q.2,s.1])).bind fun w =>
    (IDSessionHandler.serve (c.post q.1) (c.port q.1) c.limit q.2 s.1 (SigncryptionDecisionFrame.read w) O s.2).map
      fun z => (z.1.1,z.1.2,z.2)
private theorem frameBound : ∀ w : W,(MultiTapeTM.unframe w).length≤w.length
  | true :: _ :: v => by simp only [MultiTapeTM.unframe,List.length_cons]; have h:=frameBound v; omega
  | [] | [true] | false :: _ => by simp [MultiTapeTM.unframe]
theorem limits {U : Type} (c : Config) (O : Fin 2 × W → StateT U PMF W) (q : Fin 6 × W) (s : W × U)
    (v : W × W × U) (hv : v∈(joint c O q s).support) : v.2.1.length≤bound c ∧ v.1.length≤bound c := by
  have h (w : W) (x : W) (hx : x∈((c.post q.1).run w).support) :
      (IDReturnFrames.saved x).length≤bound c ∧ (IDReturnFrames.response x).length≤bound c := by
    have t := (MLoop.length_le_time_of_mem_run _ _ _ hx).trans (Finset.le_sup (f:=fun j=>(c.post j).time) (Finset.mem_univ q.1))
    exact ⟨(frameBound _).trans ((HashSignS.length_dropFrame_le _).trans t),(frameBound _).trans t⟩
  obtain ⟨w,_,hw⟩:=(PMF.mem_support_bind_iff ..).mp hv
  obtain ⟨z,hz,rfl⟩:=(PMF.mem_support_map_iff ..).mp hw
  unfold IDSessionHandler.serve at hz
  split at hz
  · obtain ⟨r,hr,rfl⟩:=(PMF.mem_support_map_iff ..).mp hz
    obtain ⟨x,hx,rfl⟩:=(PMF.mem_support_map_iff ..).mp hr;exact h _ _ hx
  · obtain ⟨r,_,hr⟩:=(PMF.mem_support_bind_iff ..).mp hz
    obtain ⟨a,ha,rfl⟩:=(PMF.mem_support_map_iff ..).mp hr
    obtain ⟨x,hx,rfl⟩:=(PMF.mem_support_map_iff ..).mp ha;exact h _ _ hx

noncomputable def machine (c : Config) (A : Machine 6) := IDWholeRelay.wrapper (ports c) A [] (bound c)
attribute [local irreducible] Machine.run in
theorem adaptive {U : Type} (c : Config) (A : Machine 6) (O : Fin 2 × W → StateT U PMF W) (x : W) (u : U) :
    (machine c A).runWith O x u=(A.runWith (joint c O) x ([],u)).map fun z=>(z.1,z.2.2) := by
  let p:=ports c
  unfold machine IDWholeRelay.wrapper
  apply InlineFwd.runWith_fwdMachine _ A [] _ _ O id (fun s:W => s.length≤bound c) (joint c O) _ _ _ [] (by simp) rfl
  · intro j;exact Finset.single_le_sum (fun j _=>Nat.zero_le ((IDWholeRelay.family p A.time j).time)) (Finset.mem_univ j)
  · intro j q st hq hs
    have h:=SigncryptionRandomPort.physical p.carrier (p.pre j) (p.post j) (p.preFit j) (p.postFit j) (p.port j)
      A.time p.stateCap p.limit q st hq hs SigncryptionDecisionFrame.read (SigncryptionDecisionFrame.canonical (c.pre j) _) O
    simpa only [p,ports,IDWholeRelay.family,joint,PMF.map_bind,PMF.map_comp,Function.comp_def,id] using h
  · intro j q s t hq hs a ha;exact limits c O _ _ _ ha
end Foundations.SigncryptionSixRelay
