import Definitions.Def_Foundations_SigmaReplayExtractTape
import Definitions.Def_Foundations_SigmaAndClosedBranch

/-! Decode the native extractor's tagged result back to a witness of the
underlying Sigma relation on every successful transcript pair. -/
namespace Foundations.SigmaReplayWitness
open SigabaNeo Cslib SigmaProtocol SigmaAndABI SigmaAndClosed SigmaReplayRecord
def transcriptPrefix (A : Interface) {R : Relation} (y : R.Y) (t : List Bool) := encodeTuple [A.header,R.encY y,t]
private theorem fromMap {D M : PMF (List Bool)} (valid : List Bool → Prop)
    (run : M=D.map (fun w => true::encodeTuple [w])) (sound : ∀ w∈D.support,valid w)
    (out : List Bool) (ho : out∈M.support) : ∃ w,valid w ∧ out=true::encodeTuple [w] := by
  rw [run,PMF.mem_support_map_iff] at ho
  obtain ⟨w,hw,eq⟩ := ho
  exact ⟨w,sound w hw,eq.symm⟩
theorem decoded {E : Machine} (k c z e v : List Bool) (u h r w : ℕ) (D : PMF (List Bool))
    (hk : k.length=u) (hc : c.length=h) (he : e.length=h) (hz : z.length=r) (hv : v.length=r) (ne : c≠e)
    (bound : ∀ x∈D.support,x.length=w) (raw : E.run (req k c z e v)=D.map one) :
    (SigmaReplayExtractTape.machine u h r (2*w+1) E).run (encodeTuple (fields true k c z++fields true k e v))=
      D.map (fun w => true::encodeTuple [w]) := by
  have size : ∀ x∈(E.run (req k c z e v)).support,x.length=2*w+1 := by
    rw [raw];intro x hx
    obtain ⟨y,hy,rfl⟩ := (PMF.mem_support_map_iff ..).mp hx
    simp [one,GGM.length_encodeTuple',bound y hy]
  have f := SigmaReplayExtractTape.run true true k k c e z v u h r (2*w+1) E hk hk hc he hz hv size
  have yes : ok true true k k c e=true := by simp [ok,ne]
  exact (f.trans (if_pos yes)).trans ((congrArg (PMF.map (true::·)) raw).trans (PMF.map_comp ..))
theorem accepted (R : Relation) (p : Params) (A : Interface) (b : Branch R p A) (ss : SpecialSound R p A.impl)
    (y : R.Y) (t c z e v : List Bool) (ht : t.length=A.commit) (hc : IsChal p c) (he : IsChal p e)
    (hz : z.length=A.response) (hv : v.length=A.response) (ne : c≠e)
    (first : Accepting p A.impl y t c z) (second : Accepting p A.impl y t e v) :
    let k := transcriptPrefix A (R:=R) y t
    let M := SigmaReplayExtractTape.machine k.length p.chalLen A.response (2*A.witness+1) (A.impl.machine Alg.extract)
    ∀ out∈(M.run (encodeTuple (fields true k c z++fields true k e v))).support,
      ∃ witness,R.IsWitWord witness y ∧ out=true::encodeTuple [witness] := by
  intro k M out ho
  have recover := b.recover y t c z e v ht hc hz he hv
  have inputEq : req k c z e v=encodeTuple [A.header,R.encY y,t,c,z,e,v] := by
    exact (GGMHM.encodeTuple_append' [A.header,R.encY y,t] [c,z,e,v]).symm
  have actual : (A.impl.machine Alg.extract).run (req k c z e v) =
      (extract (R:=R) p A.impl y t c z e v).map one := by rw [inputEq];exact recover
  apply fromMap (fun w => R.IsWitWord w y) (M:=M.run (encodeTuple (fields true k c z++fields true k e v))) (D:=extract (R:=R) p A.impl y t c z e v) ?_ (ss y t c z e v hc he ne first second) out ho
  dsimp only [M]
  exact decoded (E:=A.impl.machine Alg.extract) k c z e v k.length p.chalLen A.response A.witness
    (extract (R:=R) p A.impl y t c z e v) rfl hc he hz hv ne
    (b.recoverSize y t c z e v ht hc hz he hv) actual
end Foundations.SigmaReplayWitness
