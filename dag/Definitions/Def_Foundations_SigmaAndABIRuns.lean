import Definitions.Def_Foundations_SigmaAndABILaws

/-! # Execution of all five packaged AND algorithms
The branch hypotheses describe only the original machines on their own
serialized inputs. Correctly framed branch outputs produce the exact joint
commitment, response, decision, witness and simulation laws. -/
namespace Foundations.SigmaAndABI
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib ShamirRoot RSAHashWires RSAHashStages
open SigmaShares SigmaORView GQTape
def outer (cs : List Cell) (pw : W) := encodeTuple (pw::cs.map Cell.encode)
noncomputable def callL (A : Interface) (left : Bool) (cs : List Cell) (i : SigmaProtocol.Alg) := A.impl.machine i |>.run (branchInput A.header left cs)
def one (w : W) := encodeTuple [w]
def resultPair (x y : W) := one (encodeTuple [x,y])

theorem two (A B : Interface) (pw : W) (h : ℕ) (cs : List Cell) (i : SigmaProtocol.Alg)
    (kind : i=SigmaProtocol.Alg.commit ∨ i=SigmaProtocol.Alg.simulate)
    (shape : cs.map Cell.layout=spec A B h i) (μ ν : PMF (W × W))
    (ml : callL A true cs i=μ.map report) (mr : callL B false cs i=ν.map report)
    (sl : ∀ z∈μ.support,z.1.length=A.commit ∧ z.2.length=(if i=SigmaProtocol.Alg.commit then A.state else A.response))
    (sr : ∀ z∈ν.support,z.1.length=B.commit ∧ z.2.length=(if i=SigmaProtocol.Alg.commit then B.state else B.response)) :
    ((implementation A B pw.length h).machine i).run (outer cs pw)=SigmaCompose.pair μ ν SigmaAndHonest.assembled := by
  rw [outer,enter A B pw h i cs shape]
  have L := local_length A.header true cs
  have R := local_length B.header false cs
  rw [shape] at L R
  rcases kind with rfl | rfl
  · exact SigmaAndHonest.commit_run _ _ _ _ _ _ _ _ _ _ L R μ ν ml mr sl sr
  · exact SigmaAndHonest.commit_run _ _ _ _ _ _ _ _ _ _ L R μ ν ml mr sl sr

theorem singles (A B : Interface) (pw : W) (h : ℕ) (cs : List Cell) (i : SigmaProtocol.Alg)
    (kind : i=SigmaProtocol.Alg.respond ∨ i=SigmaProtocol.Alg.extract)
    (shape : cs.map Cell.layout=spec A B h i) (μ ν : PMF W)
    (ml : callL A true cs i=μ.map one) (mr : callL B false cs i=ν.map one)
    (sl : ∀ z∈μ.support,z.length=(if i=SigmaProtocol.Alg.respond then A.response else A.witness))
    (sr : ∀ z∈ν.support,z.length=(if i=SigmaProtocol.Alg.respond then B.response else B.witness)) :
    ((implementation A B pw.length h).machine i).run (outer cs pw)=SigmaCompose.pair μ ν resultPair := by
  let a := if i=SigmaProtocol.Alg.respond then A.response else A.witness
  let b := if i=SigmaProtocol.Alg.respond then B.response else B.witness
  let S := SigmaParallel.parallel (inputLen A.header true (spec A B h i)) (inputLen B.header false (spec A B h i))
    (2*a+1) (2*b+1) (A.impl.machine i) (B.impl.machine i)
  have l := local_length A.header true cs
  have r := local_length B.header false cs
  rw [shape] at l r
  have oneL (w : W) (D : PMF W) (hd : ∀ z∈D.support,z.length=w.length) :
      ∀ z∈(D.map one).support,z.length=2*w.length+1 := by
    intro z hz;rw [PMF.mem_support_map_iff] at hz
    obtain ⟨v,hv,rfl⟩ := hz;simp [one,encodeTuple_cons,encodeTuple_nil,hd v hv]
  have len {n : ℕ} {D : PMF W} (H : ∀ z∈D.support,z.length=n) : ∀ z∈(D.map one).support,z.length=2*n+1 := by
    simpa using oneL (List.replicate n false) D (by simpa using H)
  have par := SigmaParallel.run _ _ (2*a+1) (2*b+1) _ _ _ _ l r (ml ▸ len sl) (mr ▸ len sr)
  change S.M.run _ = SigmaCompose.pair (callL A true cs i) (callL B false cs i) _ at par
  rw [ml,mr,SigmaCompose.pair_inputs] at par
  rw [outer,enter A B pw h i cs shape]
  have implEq : finish A B h i=seq S (route [2*a+1,2*b+1] (wrap a b)) := by rcases kind with rfl|rfl <;> rfl
  rw [implEq,ShamirRoot.seq,Machine.run_andThenLin,par]
  simp only [SigmaCompose.pair,PMF.bind_bind,PMF.bind_map]
  apply RSATDF.MachAssembly.bind_congr_support
  intro v hv
  rw [←PMF.bind_pure_comp]
  apply RSATDF.MachAssembly.bind_congr_support
  intro z hz
  have eq := wrapped v z
  rw [sl v hv,sr z hz] at eq
  exact eq

theorem decision (A B : Interface) (pw : W) (h : ℕ) (cs : List Cell)
    (shape : cs.map Cell.layout=spec A B h SigmaProtocol.Alg.verify) (a b : Bool)
    (ml : callL A true cs SigmaProtocol.Alg.verify=PMF.pure (result a))
    (mr : callL B false cs SigmaProtocol.Alg.verify=PMF.pure (result b)) :
    ((implementation A B pw.length h).machine SigmaProtocol.Alg.verify).run (outer cs pw)=PMF.pure (result (a && b)) := by
  rw [outer,enter A B pw h _ cs shape]
  apply join_verdict
  have l := local_length A.header true cs
  have r := local_length B.header false cs
  rw [shape] at l r
  have len (b : Bool) : ∀ z∈(PMF.pure (result b)).support,z.length=3 := by
    intro w hw;rw [PMF.mem_support_pure_iff] at hw;subst w;cases b <;> rfl
  have q := SigmaParallel.run _ _ 3 3 _ _ _ _ l r (ml ▸ len a) (mr ▸ len b)
  change _ = SigmaCompose.pair (callL A true cs _) (callL B false cs _) _ at q
  simpa only [ml,mr,SigmaCompose.pair,PMF.pure_bind,PMF.pure_map] using q
end Foundations.SigmaAndABI
