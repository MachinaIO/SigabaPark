import Definitions.Def_Foundations_RSARevealInverter
/-! # The joint law of a native interactive RSA inversion attempt -/
namespace Foundations.RSARevealInversionLaw
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog SigabaNeo.Lattices.Algo Cslib Turing RSAHashStages RSAHashWires RSARevealInverter
open RSARevealSampledDriver (prep supportCalls valid accepted)
theorem carryLaw (N : ℕ) (x : W) (C E : Machine) (mu : PMF (W × Unit))
    (sz : x.length=N) (out : C.run x=mu.map Prod.fst) :
    ((routeN N [] dupExpr).M.andThenLin ((Carry.onFirst C (3*N+1)).andThenLin E)).run x =
      mu.bind (fun z => E.run (MultiTapeTM.frame z.1++x)) := by
  have dup : (routeN N [] dupExpr).M.run x=PMF.pure (MultiTapeTM.frame x++x) := by
    rw [routeN,routing _ _ _ _ sz];rfl
  rw [Machine.run_andThenLin,dup,PMF.pure_bind,Machine.run_andThenLin,
    Carry.run_onFirst _ _ _ _ (by simp [MultiTapeTM.length_frame,sz];omega),out,PMF.map_comp,PMF.bind_map]
  rfl
theorem postMap (M E : Machine) (x : W) (mu : PMF (W × Unit)) (pack : W × Unit → W)
    (law : M.run x=mu.map pack)
    (ev : ∀ z : W × Unit, (pack z).length≤M.time → E.run (pack z)=PMF.pure z.1) :
    (M.andThenLin E).run x=mu.map Prod.fst := by
  rw [Machine.run_andThenLin,law,PMF.bind_map,←PMF.bind_pure_comp]
  apply Probability.PMF.bind_congr_on_support;intro z h
  apply ev
  apply ElGamalM.length_le_time_of_mem M x
  rw [law];exact (PMF.mem_support_map_iff ..).mpr ⟨z,h,rfl⟩

theorem extract (M : Machine) (x state : W) (mu : PMF (W × Unit))
    (law : M.run x=mu.map (fun z => Inline.pairOut z.1 state)) :
    (M.andThenLin (GGMExt.extM M.time)).run x=mu.map Prod.fst :=
  postMap M (GGMExt.extM M.time) x mu _ law (fun z => GGMExt.run_extM M.time z.1 state)

attribute [local irreducible] Machine.run RSARevealAccepted.machine RSARevealSelectedRecovery.machine Machine.andThenLin
set_option maxRecDepth 4096 in
set_option maxHeartbeats 300000 in
theorem retained (A : Machine 1) (rp : RSA.Params) (bs : Finset ℕ) (ms : List Bool) (n y : ℕ) (zs : List ℕ)
    (hn : 1<n) (hw : n<2^(2*rp.primeBits)) (hy : y<n) (len : zs.length=ms.length) (hz : ∀ z∈zs,z<n) :
    let w:=2*rp.primeBits
    let rows:=RSARevealAccepted.replies w zs ms
    let pub:=encodeTuple ((RSARevealAccepted.flags ms).map (RSARevealAccepted.image w rp.e n y zs))
    let x:=encodeTuple (RSARevealAccepted.inputs w n y zs)
    (post A rp bs ms).run x =
      (A.runWith (fun q (_ : Unit) => PMF.pure (RSARevealRuntime.get q.2 0 rows,())) pub ()).bind fun z =>
        (RSARevealSelectedRecovery.machine rp bs ms).run (MultiTapeTM.frame z.1 ++ x) := by
  dsimp only
  let w:=2*rp.primeBits
  let M:=RSARevealAccepted.machine A w rp.e ms
  let rows:=RSARevealAccepted.replies w zs ms
  let pub:=encodeTuple ((RSARevealAccepted.flags ms).map (RSARevealAccepted.image w rp.e n y zs))
  let x:=encodeTuple (RSARevealAccepted.inputs w n y zs)
  let N:=RSARevealTimeoutDriver.size w ms.length
  let O:=fun (q : Fin 1 × W) (_ : Unit) => PMF.pure (RSARevealRuntime.get q.2 0 rows,())
  have law : M.run x=(A.runWith O pub ()).map (fun z => Inline.pairOut z.1 (RSARevealRuntime.state pub rows)) :=
    RSARevealAccepted.execution A w rp.e n y zs ms hn hw hy len hz
  have out : (client A w rp.e ms).run x=(A.runWith O pub ()).map Prod.fst :=
    extract M x _ _ law
  have sz : x.length=N := by
    have hh:=Glue.length_encodeTuple_eq (RSARevealAccepted.inputs w n y zs) w (by
      simp [RSARevealAccepted.inputs])
    simpa [x,N,RSARevealTimeoutDriver.size,RSARevealAccepted.inputs,len] using hh
  exact carryLaw N x (client A w rp.e ms) (RSARevealSelectedRecovery.machine rp bs ms) (A.runWith O pub ()) sz out
noncomputable def experiment (A : Machine 1) (rp : RSA.Params) (bs : Finset ℕ) (b T n y : ℕ) (ms : List Bool) :=
  let w:=2*rp.primeBits
  (RevocationTree.Batch.allCalls (RSARevealRetryMachine.machine w rp.e b T)
    (ms.map (RSARevealTableMachine.argWord w n y))).bind (fun rs =>
      if []∈rs then PMF.pure [] else
        let zs:=rs.map val
        let rows:=RSARevealAccepted.replies w zs ms
        let pub:=encodeTuple ((RSARevealAccepted.flags ms).map (RSARevealAccepted.image w rp.e n y zs))
        (A.runWith (fun q (_ : Unit) => PMF.pure (RSARevealRuntime.get q.2 0 rows,())) pub ()).bind fun z =>
          (RSARevealSelectedRecovery.machine rp bs ms).run (MultiTapeTM.frame z.1++encodeTuple (toBits w n::toBits w y::rs)))

theorem whole (A : Machine 1) (rp : RSA.Params) (bs : Finset ℕ) (b T n y : ℕ) (ms : List Bool)
    (hn : 1<n) (hw : n<2^(2*rp.primeBits)) (hy : y<n) (hb : b<n) :
    (inverter A rp bs b T ms).run (RSABlinderTrial.input (2*rp.primeBits) n y)=experiment A rp bs b T n y ms := by
  let w:=2*rp.primeBits
  rw [inverter,RSARevealSamplePost.sampling _ _ _ _ _ _ _ _ hn hw hy hb,experiment]
  apply Probability.PMF.bind_congr_on_support;intro rs hrs
  split
  · rfl
  next good =>
    let M:=RSARevealRetryMachine.machine w rp.e b T
    let args:=ms.map (RSARevealTableMachine.argWord w n y)
    obtain ⟨len,fit⟩:=supportCalls M args (valid w n) (by
      intro x hx;obtain ⟨m,hm,rfl⟩:=List.mem_map.mp hx
      exact accepted w rp.e b T n _ hn hw (by cases m <;> simp <;> omega) hb) rs hrs
    have each (v : W) (hv : v∈rs) := (fit v hv).resolve_left (fun eq =>good (eq ▸ hv))
    have restore : (rs.map val).map (toBits w)=rs := by
      rw [List.map_map];conv_rhs => rw [←List.map_id rs]
      apply List.map_congr_left;intro v hv;change toBits w (val v)=v
      rw [←(each v hv).1,toBits_val]
    have h:=retained A rp bs ms n y (rs.map val) hn hw hy (by simpa [args] using len)
      (by intro z hz;obtain ⟨v,hv,rfl⟩:=List.mem_map.mp hz;exact (each v hv).2)
    change (List.map (toBits (2*rp.primeBits)) (rs.map val))=rs at restore
    simpa only [RSARevealAccepted.inputs,restore] using h

end Foundations.RSARevealInversionLaw
