import Definitions.Def_Foundations_GaloisPrivateBoot

/-! A one-channel GCM encryption observer. Key setup, adaptive message processing and all block calls share one oracle. -/
namespace Foundations.GaloisOnlineCipher
open SigabaNeo Cslib Turing Tape Tape.Prog EtMR NonceRouteWorkspace
open GaloisRuntimeStream (W)
open GaloisRoundExchange (Params)
noncomputable def runSource (A : Machine 1) (x : W) := QFetchU.machine [] x.length A
def params (B L t : ℕ) (T : ℕ) : Params := ⟨T,B,L,t⟩
noncomputable def bank (a : Params) (x : W) :=
  padded (padded a.prep a.post) (padded GaloisPrivateBoot.before (GaloisPrivateBoot.afterM x))
noncomputable def ports (a : Params) (x : W) (i : Fin 2) : Relay.FwdRoutine (nT (bank a x)) 1 :=
  if i=0 then a.port (bank a x) ((pad_left ..).trans (pad_left ..)) ((pad_right ..).trans (pad_left ..))
  else GaloisPrivateBoot.port a.T x (bank a x) ((pad_left ..).trans (pad_right ..)) ((pad_right ..).trans (pad_right ..))
noncomputable def relay (a : Params) (x : W) (A : Machine 2) :=
  InlineFwd.fwdMachine (ports a x) A [] (∑ i,((ports a x) i).time) (max a.F.time x.length)
noncomputable def machine (B L t : ℕ) (A : Machine 1) (x : W) :=
  let V := runSource A x
  ParallelRuntimeVector.machine 128 128 (L+1) (relay (params B L t V.time) x V)
def blocks (L : ℕ) (g : W → W) := ParallelRuntimeVector.bytes 128 128 g (L+1)
noncomputable def reply (a : Params) (g : W → W) (key q : W) :=
  GaloisRoundExchange.result a key q (blocks a.L g (GaloisRoundExchange.batch a key q))
noncomputable def oracle (a : Params) (g : W → W) (key : W) (q : Fin 1 × W) (u : Unit) :=
  (reply a g key q.2).map (fun w => (w,u))
noncomputable def joint (a : Params) (g : W → W) (x : W) (q : Fin 2 × W) (s : W × Unit) : PMF (W × W × Unit) :=
  if q.1=0 then (reply a g s.1 q.2).map (fun w => (w,s))
  else PMF.pure (x,(blocks a.L g GaloisReservedFetch.zero).take 128,s.2)
theorem shared (a : Params) (x : W) (A : Machine 2) (clock : A.time=a.T) (g : W → W) (y : W) :
    (relay a x A).runWith (ParallelRuntimeVector.host (blocks a.L g)) y ()=
      (A.runWith (joint a g x) y ([],())).map fun z => (z.1,z.2.2) := by
  let O := ParallelRuntimeVector.host (blocks a.L g)
  apply InlineFwd.runWith_fwdMachine _ _ _ _ _ O id (fun key : W => key.length≤128) (joint a g x)
    (fun i => Finset.single_le_sum (fun k _ => Nat.zero_le (((ports a x) k).time)) (Finset.mem_univ i))
    _ _ [] (by simp) rfl
  · intro i q key hq hk
    by_cases e : i=0
    · simpa [ports,e,joint,O,ParallelRuntimeVector.host,reply,PMF.map_comp,Function.comp_def] using
        GaloisRoundExchange.transaction O a (bank a x) ((pad_left ..).trans (pad_left ..)) ((pad_right ..).trans (pad_left ..)) key q hk (clock ▸ hq)
    · simpa [ports,e,joint,O,ParallelRuntimeVector.host] using GaloisPrivateBoot.transaction O a.T x (bank a x)
        ((pad_left ..).trans (pad_right ..)) ((pad_right ..).trans (pad_right ..)) q key (clock ▸ hq) hk
  · intro i q key u hq hk z hz
    by_cases e : i=0
    · simp only [joint,e,ite_true] at hz
      obtain ⟨w,hw,rfl⟩ := (PMF.mem_support_map_iff ..).mp hz
      exact ⟨hk,(ElGamalM.length_le_time_of_mem a.F _ _ hw).trans (Nat.le_max_left ..)⟩
    · simp only [joint,e,ite_false,PMF.mem_support_pure_iff] at hz;subst z
      exact ⟨List.length_take_le ..,Nat.le_max_right ..⟩
theorem reserved (L : ℕ) (g : W → W) : blocks L g GaloisReservedFetch.zero=(g GaloisReservedFetch.zero).take 128 := by
  have h := ParallelInnerRuntime.packets 128 128 (L+1) (by decide) g [GaloisReservedFetch.zero]
    (by simp) (by simp [GaloisReservedFetch.zero])
  simpa [blocks] using h
theorem adaptive (B L t : ℕ) (A : Machine 1) (x y : W) (g : W → W) :
    let a := params B L t (runSource A x).time
    (machine B L t A x).runWith (ParallelRuntimeVector.host g) y ()=
      A.runWith (oracle a g ((g GaloisReservedFetch.zero).take 128)) x () := by
  intro a
  let V := runSource A x
  let J := joint a g x
  let key := (g GaloisReservedFetch.zero).take 128
  rw [machine,ParallelRuntimeVector.law]
  change (relay a x V).runWith (ParallelRuntimeVector.host (blocks a.L g)) y ()=_
  rw [shared a x V rfl g]
  have setup : J (Fin.last 1,[]) ([],())=PMF.pure (x,key,()) := by
    simp [J,joint,a,params,Fin.last,reserved, key,List.take_take]
  change ((runSource A x).runWith J y ([],())).map _=_
  rw [runSource,QFetchU.machine_law [] x.length J A ([],()) (by rw [setup];intro z hz;rw [PMF.mem_support_pure_iff] at hz;subst z;exact le_rfl),setup,PMF.pure_bind]
  have st := Relay.runWith_stateMap (oracle a g key) (fun q : Fin 1 × W => J (q.1.castSucc,q.2))
    (fun u => (key,u)) (fun q u => by
      obtain ⟨i,q⟩ := q;obtain rfl : i=0 := Subsingleton.elim ..
      simp [J,joint,oracle,PMF.map_comp,Function.comp_def])
    (A.machine.runOracle A.time x) ()
  unfold Machine.runWith
  rw [st,PMF.map_comp]
  exact PMF.map_id _
noncomputable def charge (B L t : ℕ) (A : Machine 1) (x : W) :=
  let V := runSource A x
  let a := params B L t V.time
  let H := ParallelRuntimeVector.port (relay a x V).time 128 128 (L+1)
  InlineFwd.fwdFactor0 (fun _ : Fin 1 => H) H.time ((L+1)*128) 0*InlineFwd.wsFactor 0*
    (InlineFwd.fwdFactor0 (ports a x) (∑ i,(ports a x i).time) (max a.F.time x.length) 0*
      InlineFwd.wsFactor 0)*QFetchU.factor 1 0 x.length
theorem cost (B L t : ℕ) (A : Machine 1) (x : W) : (machine B L t A x).cost≤charge B L t A x*A.cost := by
  let V := runSource A x
  let a := params B L t V.time
  have r : (relay a x V).cost≤InlineFwd.fwdFactor0 (ports a x) (∑ i,(ports a x i).time)
      (max a.F.time x.length) 0*InlineFwd.wsFactor 0*V.cost := InlineFwd.cost_fwdMachine_le ..
  have f : V.cost≤QFetchU.factor 1 0 x.length*A.cost := QFetchU.machine_cost [] _ _
  apply (ParallelRuntimeVector.budget _ _ _ _).trans
  exact (Nat.mul_le_mul_left _ (r.trans (Nat.mul_le_mul_left _ f))).trans_eq (by unfold charge;dsimp only [V,a];ring)
end Foundations.GaloisOnlineCipher
