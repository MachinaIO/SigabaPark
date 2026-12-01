import Definitions.Def_Foundations_FSSharedRoutes

/-! Space of the actual shared Fiat–Shamir proof and hash tapes during an
adaptive run. Oversized public queries still contribute their length to the log. -/
namespace Foundations.FSSharedSpace
open SigabaNeo Cslib ROM SigmaProtocol FiatShamirROMProgramming FSSharedRoutes
def stride (T n J : ℕ) := 128*(T+n+J+1)
def Good (D i : ℕ) (s : ROM.State) := s.table.length ≤ i ∧ (state s).length≤3+i*D
theorem initial (D : ℕ) : Good D 0 empty := by simp [Good,state,empty,FSCacheTape.wire,FSCacheTape.tagged,SigabaNeo.Tape.Prog.encodeTuple_nil,GGM.length_encodeTuple']
theorem entry (b : Bool) (s : ROM.State) (x c : Word) :
    (state (program (record b s x) x c)).length ≤ (state s).length+12*x.length+8*c.length+24 := by
  cases b <;> simp [state,program,record,FSCacheTape.wire,FSCacheTape.tagged,GGM.encE,GGM.length_encodeTuple'] <;> omega
theorem logged (b : Bool) (s : ROM.State) (x : Word) :
    (state (record b s x)).length ≤ (state s).length+4*x.length+2 := by
  cases b <;> simp [state,record,GGM.length_encodeTuple'] <;> omega
theorem growth {R : Relation} (p : SigmaProtocol.Params) (I : SigabaNeo.Impl SigmaProtocol.sig)
    (h : ROM.Params) (T n : ℕ) (pw : (SigmaProtocol.paramsWord R p).length≤n)
    (hh : p.chalLen≤n) (wh : h.outLen≤n) (q : Query) (s : ROM.State) (i : ℕ) (hq : q.2.length≤T)
    (size : ∀ x y,request R q.2=some (x,y) → (R.encY y).length≤n)
    (ok : Good (stride T n (FSMixedWidthProof.sample (I.machine Alg.simulate) n p.chalLen).time) i s)
    (r : Word × ROM.State) (hr : r∈(handler R p I h true q s).support) :
    Good (stride T n (FSMixedWidthProof.sample (I.machine Alg.simulate) n p.chalLen).time) (i+1) r.2 := by
  let M := FSMixedWidthProof.sample (I.machine Alg.simulate) n p.chalLen
  let D := stride T n M.time
  obtain ⟨count,space⟩ := ok
  change (state s).length≤3+i*D at space
  refine ⟨(sim_growth R p I h q s r hr).trans (by omega),?_⟩
  change (state r.2).length≤3+(i+1)*D
  rw [Nat.add_mul,Nat.one_mul]
  suffices hstep : (state r.2).length≤(state s).length+D by omega
  unfold handler at hr
  split at hr
  · cases eq : request R q.2 with
    | none =>
      simp [eq] at hr
      rw [hr];exact Nat.le_add_right ..
    | some xy =>
      obtain ⟨x,y⟩ := xy
      simp only [eq,ite_true,simulated,PMF.mem_support_bind_iff,PMF.mem_support_map_iff] at hr
      obtain ⟨c,hc,tz,ht,rfl⟩ := hr
      have hy := size x y eq
      have mem : encodeTuple [tz.1,c,tz.2]∈(M.run (encodeTuple [SigmaProtocol.paramsWord R p,R.encY y])).support := by
        rw [show M.run _=_ from FSMixedWidthProof.transcript p I n y pw hy hh]
        exact (PMF.mem_support_bind_iff ..).mpr ⟨c,hc,(PMF.mem_support_map_iff ..).mpr ⟨tz,ht,rfl⟩⟩
      have length := MLoop.length_le_time_of_mem_run _ _ _ mem
      have he := entry false s (coordinate (R.encY y) tz.1) c
      change (state _).length≤(state s).length+D
      apply he.trans
      simp [coordinate,GGM.length_encodeTuple',D,stride] at length ⊢
      omega
  · by_cases valid : q.2.length≤h.maxInput
    · cases ht : s.table.lookup q.2 with
      | none =>
        rw [hash_fresh _ _ _ _ valid ht] at hr
        obtain ⟨c,hc,rfl⟩ := (PMF.mem_support_map_iff ..).mp hr
        have hc' := BitString.length_of_mem_support_uniformList hc
        exact (entry true s q.2 c).trans (by unfold D stride;omega)
      | some c =>
        rw [hash_hit _ _ _ _ _ valid ht,PMF.mem_support_pure_iff] at hr
        subst r
        exact (logged true s q.2).trans (by unfold D stride;omega)
    · simp [ROM.hash,valid] at hr
      subst r
      exact (logged true s q.2).trans (by unfold D stride;omega)

end Foundations.FSSharedSpace
