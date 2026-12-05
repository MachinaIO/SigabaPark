import Definitions.Def_Foundations_SigmaActiveFiveInstall

/-! The reachable private prover bank has at most T tagged states, each no
longer than the native first prover clock. The cap also bounds unary handles. -/
namespace Foundations.SigmaActiveFiveBank
open SigabaNeo SigabaNeo.Tape.Prog Cslib SigmaActiveFive SigmaActiveFiveGame
def first (I : Impl ID.sig) := (I.machine ID.Alg.prove1).time
def last (I : Impl ID.sig) := (I.machine ID.Alg.prove2).time
def budget (I : Impl ID.sig) (T : ℕ) := T*(2*first I+3)
def ans (I : Impl ID.sig) (T : ℕ) := 2*T+2*first I+last I+2
def Sized (a : ℕ) (s : Bank) := ∀ w,some w∈s → w.length≤a
def Valid (I : Impl ID.sig) (T : ℕ) (w : W) := ∃ s : Bank,w=pack s ∧ s.length≤T ∧ Sized (first I) s
theorem fits (I : Impl ID.sig) (T : ℕ) (w : W) (h : Valid I T w) : w.length≤budget I T+1 := by
  obtain ⟨s,rfl,hs,hw⟩ := h
  have aux : (pack s).length≤s.length*(2*first I+3) := by
    induction s with
    | nil => simp [pack,encodeTuple_nil]
    | cons x s ih =>
      have rest : Sized (first I) s := fun w h => hw w (by simp [h])
      have bound := ih (by simp only [List.length_cons] at hs;omega) rest
      have one : (tag x).length≤first I+1 := by
        cases x with
        | none => simp [tag]
        | some t => simpa [tag] using Nat.succ_le_succ (hw t (by simp))
      change (encodeTuple (tag x::s.map tag)).length≤_
      rw [encodeTuple_cons,List.length_append,SigabaNeo.Tape.Prog.length_frame]
      simp only [List.length_cons];rw [Nat.succ_mul s.length];unfold pack at bound;omega
  exact aux.trans ((Nat.mul_le_mul_right _ hs).trans (Nat.le_succ _))
theorem initial (I : Impl ID.sig) (T : ℕ) : Valid I T [] := ⟨[],rfl,by simp,by simp [Sized]⟩
theorem first_bound (p : ID.Params) (I : Impl ID.sig) (sk : W) (r : W × W) (hr : r∈(ID.prove1 p I sk).support) :
    r.1.length≤first I ∧ r.2.length≤first I := by
  rw [ID.prove1,out2,Impl.run,PMF.map_comp,PMF.mem_support_map_iff] at hr
  obtain ⟨v,hv,rfl⟩ := hr
  have w := ElGamalM.length_le_time_of_mem _ _ _ hv
  exact ⟨(SchnorrID.length_getD_decodeTuple_le _ _ _).trans w,(SchnorrID.length_getD_decodeTuple_le _ _ _).trans w⟩
theorem last_bound (p : ID.Params) (I : Impl ID.sig) (sk st c z : W) (hz : z∈(ID.prove2 p I sk st c).support) :
    z.length≤last I := by
  rw [ID.prove2,out1,Impl.run,PMF.map_comp,PMF.mem_support_map_iff] at hz
  obtain ⟨v,hv,rfl⟩ := hz
  exact (SchnorrID.length_getD_decodeTuple_le _ _ _).trans (ElGamalM.length_le_time_of_mem _ _ _ hv)
theorem retire {a} (s : Bank) (i : ℕ) (h : Sized a s) : Sized a (s.set i none) := by
  intro w hw
  apply h w
  rcases List.mem_or_eq_of_mem_set hw with orig|eq
  · exact orig
  · simp at eq
theorem preserves (p : ID.Params) (I : Impl ID.sig) (T : ℕ) (sk : W) (o : Fin 2) (q : W) (s : IDRelayTape.S)
    (hs : Valid I T s.2) (z : W × IDRelayTape.S) (hz : z∈(SigmaActiveFiveCap.proc T p I sk o q s).support) :
    z.1.length≤ans I T ∧ Valid I T z.2.2 := by
  obtain ⟨slots,eq,hlen,wide⟩ := hs
  unfold SigmaActiveFiveCap.proc at hz
  rw [eq,decode] at hz
  by_cases saturated : T≤slots.length
  · rw [if_pos saturated,PMF.mem_support_pure_iff] at hz
    subst z;exact ⟨by simp,slots,eq,hlen,wide⟩
  rw [if_neg saturated] at hz
  obtain ⟨r,hr,rfl⟩ := (PMF.mem_support_map_iff ..).mp hz
  have sm : slots.length<T := Nat.lt_of_not_ge saturated
  fin_cases o <;> simp [active,ID.Attack.active,ID.Attack.channels,ID.oracle,eq,decode] at hr
  all_goals repeat' split at hr
  all_goals first
    | obtain rfl := (PMF.mem_support_pure_iff ..).mp hr;exact ⟨by simp,slots,rfl,hlen,wide⟩
    | obtain ⟨v,hv,rfl⟩ := (PMF.mem_support_map_iff ..).mp hr
      first
        | obtain ⟨a,b⟩ := first_bound p I sk _ hv
          refine ⟨?_,_,rfl,by simpa using sm,?_⟩
          · simp [ans,encodeTuple_cons,encodeTuple_nil,unary];omega
          · intro w hw;rcases List.mem_append.mp hw with hold|new
            · exact wide w hold
            · rw [Option.some.inj (List.mem_singleton.mp new)];exact b
        | exact ⟨(last_bound p I sk _ _ _ hv).trans (by unfold ans;omega),_,rfl,by simpa using hlen,retire _ _ wide⟩
end Foundations.SigmaActiveFiveBank
