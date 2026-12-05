import Definitions.Def_Foundations_FSSharedSpace
import Definitions.Def_Foundations_FSHonestProofPort
import Definitions.Def_Foundations_ROMHashImpl

/-! The honest cache also has a linear size invariant, including oversized
requests in both logs. Every stored value has the challenge width. -/
namespace Foundations.FSRealSpace
open SigabaNeo Cslib ROM SigmaProtocol FiatShamirROMProgramming FSSharedRoutes
open FSSharedSpace ROMHashImpl
theorem hash_growth (h : ROM.Params) (b : Bool) (a : Word) (s : ROM.State) (sz : Sized h s)
    (r : Word × ROM.State) (hr : r∈(ROM.hash h b a s).support) :
    Sized h r.2 ∧ r.2.table.length≤s.table.length+1 ∧
    (state r.2).length≤(state s).length+12*a.length+8*h.outLen+24 := by
  by_cases ok : a.length≤h.maxInput
  · refine ⟨(reply_size h b a s ok sz r hr).2,?_⟩
    cases hit : s.table.lookup a with
    | none =>
      rw [hash_fresh _ _ _ _ ok hit] at hr
      obtain ⟨c,hc,rfl⟩ := (PMF.mem_support_map_iff ..).mp hr
      have len := BitString.length_of_mem_support_uniformList hc
      refine ⟨by cases b <;> simp [program,record],?_⟩
      exact (entry b s a c).trans (by rw [len])
    | some c =>
      rw [hash_hit _ _ _ _ _ ok hit,PMF.mem_support_pure_iff] at hr;subst r
      exact ⟨by cases b <;> simp [record],(logged b s a).trans (by omega)⟩
  · simp [ROM.hash,ok] at hr;subst r
    exact ⟨by cases b <;> exact sz,by cases b <;> simp [record],(logged b s a).trans (by omega)⟩

private theorem commitSize {R : Relation} (p : SigmaProtocol.Params) (I : SigabaNeo.Impl SigmaProtocol.sig)
    (x : R.X) (y : R.Y) (v : Word × Word) (mem : v∈(commit p I x y).support) :
    v.1.length≤(I.machine Alg.commit).time := by
  simp only [commit,out2,SigabaNeo.Impl.run,PMF.map_comp,PMF.mem_support_map_iff] at mem
  obtain ⟨raw,hr,rfl⟩ := mem
  have size := MLoop.length_le_time_of_mem_run _ _ _ hr
  change ((decodeTuple 2 raw).getD 0 []).length≤_
  unfold decodeTuple
  split
  · rename_i ex
    obtain ⟨len,can⟩ := Classical.choose_spec ex
    obtain ⟨a,b,pair⟩ := List.length_eq_two.mp len
    rw [pair] at can ⊢
    rw [←can] at size
    simp [GGM.length_encodeTuple',List.getD] at size ⊢
    omega
  · simp
theorem grow {R : Relation} (p : SigmaProtocol.Params) (I : SigabaNeo.Impl SigmaProtocol.sig)
    (h : ROM.Params) (T n : ℕ) (cm : (I.machine Alg.commit).time≤n) (hh : h.outLen≤n) (q : Query) (s : ROM.State)
    (i : ℕ) (hq : q.2.length≤T) (ys : ∀ x y,request R q.2=some (x,y) → (R.encY y).length≤n)
    (ok : Good (stride T n n) i s) (sz : Sized h s) (r : Word × ROM.State) (hr : r∈(handler R p I h false q s).support) :
    Good (stride T n n) (i+1) r.2 ∧ Sized h r.2 := by
  obtain ⟨ct,space⟩ := ok
  have step (b : Bool) (a : Word) (ha : a.length≤T+4*n+2) (v : Word × ROM.State)
      (hit : v∈(ROM.hash h b a s).support) : Good (stride T n n) (i+1) v.2 ∧ Sized h v.2 := by
    obtain ⟨vs,vc,ve⟩ := hash_growth h b a s sz v hit
    refine ⟨⟨by omega,?_⟩,vs⟩
    rw [Nat.add_mul,Nat.one_mul];unfold stride at *;omega
  unfold handler at hr
  split at hr
  · cases eq : request R q.2 with
    | none =>
      simp [eq] at hr;subst r;refine ⟨⟨by simp;omega,?_⟩,sz⟩
      dsimp;rw [Nat.add_mul,Nat.one_mul];omega
    | some xy =>
      obtain ⟨x,y⟩ := xy
      simp only [eq,Bool.false_eq_true,ite_false,real,PMF.mem_support_bind_iff,PMF.mem_support_map_iff] at hr
      obtain ⟨ts,hc,v,hv,z,_,rfl⟩ := hr
      have t := (commitSize p I x y ts hc).trans cm
      have ysize := ys x y eq
      exact step false (coordinate (R.encY y) ts.1) (by simp [coordinate,GGM.length_encodeTuple'];omega) v hv
  · exact step true q.2 (by omega) r hr

end Foundations.FSRealSpace
