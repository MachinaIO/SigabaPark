import Definitions.Def_Foundations_ParallelLiveTag

/-! The actual mask-sampling machine incurs one residue-sampling penalty for an entire adaptive session of canonical PMAC messages. -/
namespace Foundations.ParallelLiveSampling
open SigabaNeo Cslib PrefixCBCExpansion HashComposeMachineView
open SigabaNeo.Lattices.Algo (val)
open ParallelRuntimeVector (host)
abbrev Program := ProbOracleComp (fun _ : Fin 1 × W => W) W

def queries (allowed : W → Prop) : Program → Prop
  | .pure _ => True
  | .liftBind (.inl _) k => ∀ u,queries allowed (k u)
  | .liftBind (.inr q) k => allowed q.2 ∧ ∀ u,queries allowed (k u)

theorem transport (allowed : W → Prop) (F G : Fin 1 × W → StateT Unit PMF W)
    (eq : ∀ q,allowed q.2 → F q ()=G q ()) (d : Program) (h : queries allowed d) :
    ProbOracleComp.runWith F d ()=ProbOracleComp.runWith G d () := by
  induction d using ProbOracleComp.induction with
  | pure => rfl
  | sample_bind n k ih =>
    rw [ProbOracleComp.runWith_sample_bind,ProbOracleComp.runWith_sample_bind]
    exact congrArg (PMF.bind _) (funext fun u => ih u (h u))
  | query_bind q k ih =>
    change ((F q ()).bind fun z => ProbOracleComp.runWith F (k z.1) z.2)=((G q ()).bind fun z => ProbOracleComp.runWith G (k z.1) z.2)
    rw [eq q h.1]
    apply congrArg (PMF.bind _);funext z;exact ih z.1 (h.2 z.1)

noncomputable def raw {p L : ℕ} (w : ℕ) [NeZero p] (idx : Fin L ↪ ZMod p) (q : ParallelMACGame.Msg p L) :=
  (HashIndexedXor.positions q).toList.flatMap (ParallelRuntimeTag.packet w idx)
def allowed {p L : ℕ} [NeZero p] (w T : ℕ) (idx : Fin L ↪ ZMod p) (u : W) :=
  u.length≤T ∧ ∃ q,u=raw w idx q

theorem distance {p L n : ℕ} [Fact p.Prime] (w t : ℕ) (hw : 0<w) (hn : 0<n) (room : 2*p≤2^w)
    (idx : Fin L ↪ ZMod p) (E : Machine) (A : Machine 1) (f : Block w → Block n) (g : Block n → Block n)
    (outer : ∀ z,E.run (PRF.funWord z)=PMF.pure (PRF.funWord (g z))) (x input : W)
    (admitted : queries (allowed w A.time idx) (A.machine.runOracle A.time x)) :
    let F := fun y => PRF.funWord (f (PRF.wordFun w y))
    let real := ((ParallelLiveTag.machine w p t n L E A x).runWith (host F) input ()).map
      (fun z => MAC.Accepts z.1)
    let ideal := (Probability.PMF.uniformOfFintype (ZMod p)).bind fun k =>
      (A.runWith (ParallelInnerTag.oracle w p k.val n L A.time E F) x ()).map fun z => MAC.Accepts z.1
    |prob real (·=true)-prob ideal (·=true)|≤(p:ℝ)/2^t := by
  intro F real ideal
  let K := fun k : ZMod p => (A.runWith (ParallelInnerTag.oracle w p k.val n L A.time E F) x ()).map
    (fun z => MAC.Accepts z.1)
  have same (k : W) : A.runWith (ParallelLiveTag.oracle w p n L A.time E F k) x () =
      A.runWith (ParallelInnerTag.oracle w p (val k:ZMod p).val n L A.time E F) x () := by
    apply transport (allowed w A.time idx) _ _ _ _ admitted
    rintro ⟨o,u⟩ ⟨size,q,rfl⟩
    obtain rfl : o=0 := Subsingleton.elim .. 
    exact (ParallelLiveTag.reply w A.time hw hn room idx k E f g outer q size).trans
      (ParallelInnerTag.reply w A.time hw hn room idx (val k:ZMod p) E f g outer q size).symm
  have law : real=ParallelSessionMask.sample t K := by
    dsimp only [real]
    rw [ParallelLiveTag.run _ _ _ _ _ _ _ F (by intro q;exact (PRF.funWord_length _).le),PMF.map_bind]
    apply congrArg (PMF.bind _);funext k
    rw [same]
    simp [K]
  rw [law]
  exact ParallelSessionMask.distance t K
end Foundations.ParallelLiveSampling
