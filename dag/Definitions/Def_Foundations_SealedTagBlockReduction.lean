import Definitions.Def_Foundations_SealedTagTableSecurity
import Definitions.Def_Foundations_SealedTagCounterRows

/-! Theorem 9.3. The keyed counter-block integrity reduction reads the
actual final IV through the same PRF as encryption. One joint observer
samples the MAC key once and runs the concrete verifier on the opened payload. -/
namespace Foundations.SealedTagBlockReduction
open Cslib SigabaNeo Probability.PMF SealedTagPRF SealedTagTrials SealedTagCounterRows
open SealedTagTableSecurity SealedTagPosterior SealedTagOneSignature

def seen (r : Full) : SealedTagHybrid.Seen :=
  ⟨r.msg,r.iv,OTP.xorWord (r.msg++r.tag) r.pad,none⟩
def packetOf (z : SealedTagHybrid.Seen) := encodeTuple [z.iv,z.payload]

noncomputable def localRead (p : MAC.Params) (I : Impl MAC.sig) (km : W) (v n : ℕ) : Local v n :=
  fun z q s => if MAC.IsMsg p q.2 then do
    let tag ← OneAssociatedSemantic.sign p I km q.2
    let r := entry ([] : List Full) q.2 tag z.1 z.2
    return (packet r,seen r::s)
  else pure ([],s)

theorem projected (p : MAC.Params) (I : Impl MAC.sig) (km : W) (v n : ℕ)
    (f : F v n) (q : Fin 1 × W) (s : List Full) :
    (fixed p I km f q s).map (fun z => (z.1,z.2.map seen)) =
    (uniformOfFintype (BitString v)).bind (fun x => ProbComp.eval (localRead p I km v n (x,f x) q (s.map seen))) := by
  simp only [fixed,PMF.bind_map,PMF.map_bind,Function.comp_def]
  apply congrArg (PMF.bind _)
  funext x
  by_cases h : MAC.IsMsg p q.2 <;>
    simp only [SealedTagTableTrials.read,localRead,h,ite_true,ite_false,ProbComp.eval_bind,ProbComp.eval_pure,
      OneAssociatedSemantic.sign_eq,PMF.pure_map,PMF.map_comp,Function.comp_def,← PMF.bind_pure_comp,List.map_cons,PMF.bind_bind,PMF.pure_bind] <;> rfl

noncomputable def verify (p : MAC.Params) (I : Impl MAC.sig) (km m tag : W) : ProbComp Bool := do
  let M := I.machine MAC.Alg.verify
  let y ← M.machine.run (ProbComp.uniform Bool) (fun o => o.elim0) M.time (encodeTuple [MAC.paramsWord p,km,m,tag])
  return MAC.Accepts ((decodeTuple (MAC.sig MAC.Alg.verify).outputs.length y).getD 0 [])
theorem verifies (p : MAC.Params) (I : Impl MAC.sig) (km m tag : W) :
    ProbComp.eval (verify p I km m tag)=MAC.accepts p I km m tag := by
  simp only [verify,MAC.accepts,MAC.verify,out1,Impl.run,ProbComp.eval_bind,ProbComp.eval_pure,
    PMF.map_comp,← PMF.bind_pure_comp,PMF.bind_bind,PMF.pure_bind,Function.comp_def]
  rfl

noncomputable def iv (v : ℕ) (z : View) := SealedTagOpeningGame.chooseIV v (z.1,[])
noncomputable def test (p : MAC.Params) (I : Impl MAC.sig) (km : W) (v n t : ℕ) (z : View) (y : BitString n) : ProbComp Bool :=
  match decodeArgs 2 z.1 with
  | some [x,u] =>
    if z.1∈z.2.map packetOf ∨ x.length≠v ∨ u.length<t ∨ n<u.length then pure false
    else let c := SealedTagExtraction.candidate t u (PRF.funWord y)
         if MAC.IsMsg p c.1 then verify p I km c.1 c.2 else pure false
  | _ => pure false

theorem test_eq (p : MAC.Params) (I : Impl MAC.sig) (km : W) (v n t : ℕ) (w : W) (s : List Full) (y : BitString n) :
    ProbComp.eval (test p I km v n t (w,s.map seen) y)=SealedTagOpeningGame.check p I km v n t (w,s) y := by
  unfold test SealedTagOpeningGame.check
  simp only [List.map_map,show packetOf ∘ seen=packet from rfl]
  cases h : decodeArgs 2 w with
  | none => rfl
  | some xs =>
    rcases xs with _|⟨x,_|⟨u,_|⟨a,as⟩⟩⟩ <;> try rfl
    by_cases bad : w∈s.map packet ∨ x.length≠v ∨ u.length<t ∨ n<u.length
    · simp only [bad,ite_true,ProbComp.eval_pure]
    · simp only [bad,ite_false,SealedTagOpeningGame.openWith,MAC.forgeryWins,EtM.decodeArgs_pair,List.not_mem_nil,
        not_false_eq_true,and_true]
      split <;> first | apply verifies | apply ProbComp.eval_pure

noncomputable def observer (p : MAC.Params) (I : Impl MAC.sig) (v d L m t : ℕ) (hl : L≤2^d) (A : Machine 1) (w : W) :
    Target (v+d) m Bool := do
  let z ← ProbOracleComp.sample (ProbComp.uniform (BitString p.keyLen))
  let k := PRF.funWord z
  SealedTagCounterRows.adapt v d L m hl (SealedTagPRF.terminal (localRead p I k v (L*m)) A w (iv v) (test p I k v (L*m) t))

theorem observes (p : MAC.Params) (I : Impl MAC.sig) (v d L m t : ℕ) (hl : L≤2^d) (A : Machine 1) (w : W) :
    let a := observer p I v d L m t hl A w
    a.IsQueryBounded ((A.time+1)*L) ∧ ∀ (D : PMF (PRF.Funs (v+d) m)),
    (D.bind (fun f => run f a))=average p I v (L*m) t A w (D.map (wide v d L m hl)) := by
  intro a
  have loc (km : W) := SealedTagCounterRows.observer v d L m hl (localRead p I km v (L*m)) A w (iv v) (test p I km v (L*m) t)
  constructor
  · simpa only [a,observer,Nat.zero_add] using OracleComp.IsCostBounded.bind
      (ProbOracleComp.IsQueryBounded.sample (spec:=fun _:BitString (v+d) => BitString m) (ProbComp.uniform (BitString p.keyLen)))
      (fun z => (loc (PRF.funWord z)).1)
  · intro D
    simp only [a,observer,run,OracleComp.interpret_bind,ProbOracleComp.interpret_sample,ProbComp.eval_uniform,monad_bind_eq_bind]
    rw [PMF.bind_comm]
    simp only [average,uniformWord,PMF.bind_map,BitString.uniformList,Function.comp_def,SealedTagTableSecurity.experiment]
    rw [show OracleComp.interpret ProbComp.unifOracle (ProbComp.uniform (BitString p.keyLen))=uniformOfFintype _ from ProbComp.eval_uniform _]
    apply congrArg (PMF.bind _)
    funext key
    apply congrArg (PMF.bind _)
    funext f
    change run f _ = _
    rw [(loc (PRF.funWord key)).2.1 f]
    unfold play
    let F' := wide v d L m hl f
    have eq := ProbOracleComp.runWith_map_state (fixed p I (PRF.funWord key) F') (fun q s => (uniformOfFintype (BitString v)).bind fun x => ProbComp.eval (localRead p I (PRF.funWord key) v (L*m) (x,F' x) q s)) (List.map seen) (fun q s => projected p I (PRF.funWord key) v (L*m) F' q s) (A.machine.runOracle A.time w) []
    change (A.runWith _ w []).map _ = A.runWith _ w [] at eq
    rw [← eq,PMF.bind_map]
    apply congrArg (PMF.bind _)
    
    funext z
    exact test_eq .. 

theorem block_bound (s keyBits : ℕ) (J : Impl PRF.sig) (p : MAC.Params) (I : Impl MAC.sig)
    (v d L m t : ℕ) (hl : L≤2^d) (fits : ∀ msg, MAC.IsMsg p msg → msg.length+t≤L*m)
    (width : ∀ k∈(uniformWord p.keyLen).support, ∀ msg, MAC.IsMsg p msg → ∀ tag∈(MAC.sign p I k msg).support, tag.length=t)
    (quota : ∀ M : Machine 1, WinBits p.secBits M.cost (prob (EtM.OneTime.forge p I M) (·=true)))
    (A : Machine 1) (w : W) :
    let D := SealedTagSwitch.keyed s keyBits (v+d) m J
    let a := observer p I v d L m t hl A w
    a.IsQueryBounded ((A.time+1)*L) ∧
    (average p I v (L*m) t A w (D.map (wide v d L m hl)) true).toReal ≤
      |SealedTagSwitch.observes D a-SealedTagSwitch.observes (uniformOfFintype (PRF.Funs (v+d) m)) a|+
      (A.time.choose 2:ℝ)/2^v+
      (∑ j ∈ Finset.range A.time, (risk p I v (L*m) t j A w true).toReal)+
      (SealedTagFreshMachine.budget p (L*m) t:ℝ)/2^p.secBits := by
  intro D a
  obtain ⟨hq,he⟩ := observes p I v d L m t hl A w
  refine ⟨hq,?_⟩
  have hr := average_bound p I v (L*m) t fits width quota A w
  have real : SealedTagSwitch.observes D a = _ := congrArg (fun μ : PMF Bool => (μ true).toReal) (he D)
  have eq := he (uniformOfFintype (PRF.Funs (v+d) m))
  rw [SealedTagCounterRows.random] at eq
  have random : SealedTagSwitch.observes (uniformOfFintype (PRF.Funs (v+d) m)) a = _ :=
    congrArg (fun μ : PMF Bool => (μ true).toReal) eq
  rw [real,random]
  linarith [le_abs_self ((average p I v (L*m) t A w (D.map (wide v d L m hl)) true).toReal-
    (average p I v (L*m) t A w (uniformOfFintype (F v (L*m))) true).toReal)]

end Foundations.SealedTagBlockReduction
