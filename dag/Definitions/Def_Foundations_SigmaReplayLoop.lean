import Definitions.Def_Foundations_SigmaReplayQueue
import Definitions.Def_Foundations_Impl_GGM_HMain

/-! # A single machine clock for all pending multi-extraction jobs
The loop stores queue and results between iterations and reuses the same
replay machine. K is a global cap across jobs, including repeated misses. -/
namespace Foundations.SigmaReplayLoop
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib Turing SigmaShares
open SigmaReplayQueue GQTape ShamirRoot RSAHashStages RSAHashWires

def length (B j a : ℕ) := bytes (widths B j a)
def framed (s : State) := encodeTuple [pack s]
noncomputable def saveState (n : ℕ) := (route [n] .input).M
noncomputable def output (n : ℕ) := (route [n] (.reg 0)).M
def capacity (n : ℕ) := 2*n+1
noncomputable def machine (B j a K : ℕ) (R : Machine) :=
  let n := length B j a
  MLoop.loopMachine (tick B j a R).M (saveState n) (output n) (capacity n) K

theorem fits_next (B j a : ℕ) (hp : 0<B) (s : State) (hs : Fits B j a s) (b : Bool) (z : Wd) (hz : z.length=a) :
    Fits B j a (next j a s b z) := by
  have J : j ≤ B*j := by nlinarith
  have A : a ≤ B*a := by nlinarith
  unfold next
  split
  · simp [SigmaReplayQueue.Fits,advance,hs.1,hs.2.1,hs.2.2,hz];omega
  · exact hs

noncomputable def decode (w : Wd) : State :=
  let xs := decodeTuple 3 ((decodeTuple 1 w)[0]?.getD [])
  ⟨xs[0]?.getD [],xs[1]?.getD [],xs[2]?.getD []⟩
theorem decode_framed (s : State) : decode (framed s)=s := by
  cases s with
  | mk f j z =>
    have a := decodeTuple_encodeTuple [encodeTuple [f,j,z]]
    have b := decodeTuple_encodeTuple [f,j,z]
    change decodeTuple 1 _=_ at a
    change decodeTuple 3 _=_ at b
    simp [decode,framed,pack,fields,a,b]

noncomputable def step (j a : ℕ) (trial : Wd → PMF (Bool × Wd)) (s : State) :=
  (trial (s.jobs.take j)).map (fun p => next j a s p.1 p.2)
noncomputable def iterate (step : State → PMF State) : ℕ → State → PMF State
  | 0,s => PMF.pure s
  | k+1,s => (step s).bind (iterate step k)

theorem law (B j a K : ℕ) (R : Machine) (positive : 0<B) (trial : Wd → PMF (Bool × Wd))
    (run : ∀ w,R.run w=(trial w).map (fun p => p.1::p.2))
    (width : ∀ w,∀ p∈(trial w).support,p.2.length=a) (s : State) (hs : Fits B j a s) :
    (machine B j a K R).run (framed s)=(iterate (step j a trial) K s).map pack := by
  let n := length B j a
  let S := step j a trial
  let L := fun w => (S (decode w)).map framed
  let I := fun (_ : ℕ) w => ∃ s,Fits B j a s ∧ w=framed s
  have l (s : State) (h : Fits B j a s) : (pack s).length=n := by
    rw [pack,enc_len,lengths h];rfl
  have closed (s : State) (h : Fits B j a s) : ∀ t∈(S s).support,Fits B j a t := by
    intro t ht
    change t∈((trial _).map _).support at ht
    rw [PMF.mem_support_map_iff] at ht
    obtain ⟨p,hp,rfl⟩ := ht
    exact fits_next B j a positive s h _ _ (width _ p hp)
  have round : ∀ i w,I (i+1) w → ∃ u rest,w=MultiTapeTM.frame u++rest ∧
      (((tick B j a R).M.run u).bind fun z => (saveState n).run (MultiTapeTM.frame z++rest))=L w := by
    rintro i w ⟨s,h,rfl⟩
    refine ⟨pack s,[],rfl,?_⟩
    rw [tick_run B j a R s h positive _ (run _) (width _)]
    simp only [L,decode_framed,S,step,PMF.map_comp,PMF.bind_map]
    rw [← PMF.bind_pure_comp]
    apply RSATDF.MachAssembly.bind_congr_support
    intro p hp
    have f := fits_next B j a positive s h p.1 p.2 (width _ p hp)
    exact route_run [n] .input [pack (next j a s p.1 p.2)] (by simp [l _ f])
  have inv : ∀ i w,I (i+1) w → ∀ t∈(L w).support,I i t := by
    rintro i w ⟨s,h,rfl⟩ t ht
    simp only [L,decode_framed,PMF.mem_support_map_iff] at ht
    obtain ⟨v,hv,rfl⟩ := ht
    exact ⟨v,closed _ h _ hv,rfl⟩
  have finish : ∀ m s,Fits B j a s →
      (Iterate.kpow L m (framed s)).bind (output n).run=(iterate S m s).map pack := by
    intro m
    induction m with
    | zero =>
      intro s h
      simp only [Iterate.kpow,iterate,PMF.pure_bind,PMF.pure_map]
      exact route_run [n] (.reg 0) [pack s] (by simp [l _ h])
    | succ m ih =>
      intro s h
      simp only [Iterate.kpow,L,decode_framed,PMF.bind_map,PMF.bind_bind,iterate,PMF.map_bind]
      apply RSATDF.MachAssembly.bind_congr_support
      intro y hy
      exact ih y (closed _ h y hy)
  apply Eq.trans (MLoop.run_loopMachine L I round inv (capacity n) K _ ⟨s,hs,rfl⟩ ?_) (finish K s hs)
  simp [framed,encodeTuple_cons,encodeTuple_nil,capacity,l _ hs,length_frame]
end Foundations.SigmaReplayLoop
