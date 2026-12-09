import Definitions.Def_Foundations_CramerShoup_RedTotalReturn
import Definitions.Def_Foundations_CramerShoup_RedJointCost

/-! # Total physical semantics for local and oracle-calling reduction phases -/
namespace Foundations.CSM.Physical
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib Turing PacketCode
open TotalReturn
open LocalRoutine (input)
variable (C : CramerShoup.Comp)

def unpack (init : Bool) (w : Word) : Word × Word := if init then ([],raw C w) else pair C w

theorem bounded (init : Bool) (w : Word) : (unpack C init w).1.length < nn C ∧ (unpack C init w).2.length < nn C := by
  cases init
  · exact pair_lt C w
  · exact ⟨by change 0 < nn C; unfold nn Nb Sz; omega,raw_lt C w⟩

noncomputable def output (init : Bool) (M : Machine) (I : Word) := (M.run I).map (unpack C init)

theorem holds (init : Bool) (M : Machine) (I : Word) (r : Word × Word) (hr : r ∈ (output C init M I).support) :
    r.1.length < nn C ∧ r.2.length < nn C := by
  rw [output,PMF.mem_support_map_iff] at hr; obtain ⟨w,_,rfl⟩ := hr; exact bounded C init w

noncomputable def localO {U : Type} (init : Bool) (M : Machine) (L : ℕ) (q st : Word) (u : U) :=
  (output C init M (input init st (q.take (L+1)))).map fun r => (r.1,r.2,u)

theorem local_runs {ops : ℕ} {U : Type} (host : Fin ops × Word → StateT U PMF Word)
    (init : Bool) (Mc M : Machine) (ht : (wrap C init M).tapes ≤ Mc.tapes)
    (L B : ℕ) (q st : Word) (hL : L+1 ≤ nn C) (hs : st.length ≤ nn C) (hB : 4*nn C+4 ≤ B)
    (hm : (wrap C init M).time ≤ B) :
    Relay.FwdRuns host (LocalRoutine.routine C ops Mc _ ht L B init) (Inline.layout q [] st)
      (fun u => (localO C init M L q st u).map fun r => (Inline.layout q r.1 r.2.1,r.2.2)) := by
  have hx := List.length_take_le (L+1) q
  cases init
  · have h := LocalRoutine.runs_step C host Mc _ ht L B q st hL hs (by omega) hm
      (by simp [input,encodeTuple_cons,encodeTuple_nil]; omega) _ (TotalReturn.wrap_step C M _) (holds C false M _)
    simpa only [localO,output,unpack,Bool.false_eq_true,ite_false,PMF.map_comp,Function.comp_def] using h
  · have h := LocalRoutine.runs_init C host Mc _ ht L B q st hL hs (by omega) hm
    simpa only [wrap_init,localO,output,unpack,input,ite_true,PMF.map_comp,Function.comp_def] using h

def returned (p a : Word) (lim : ℕ) := MultiTapeTM.frame (a.take (CommitQuery.limit C lim)) ++ ExchangeRoutine.cont p

noncomputable def exchangeO {ops : ℕ} {U : Type} (host : Fin ops × Word → StateT U PMF Word) (op : Fin ops)
    (init : Bool) (M N : Machine) (L lim : ℕ) (q st : Word) (u : U) :=
  ((wrap C false M).run (input init st (q.take (L+1)))).bind fun p =>
    (host (op,ExchangeRoutine.req p) u).bind fun (a,v) =>
      (output C init N (returned C p a lim)).map fun r => (r.1,r.2,v)

theorem good (M : Machine) (I p : Word) (hm : p ∈ ((wrap C false M).run I).support) : ExchangeRoutine.Good C p := by
  rw [wrap_step,PMF.mem_support_map_iff] at hm
  obtain ⟨r,hr,rfl⟩ := hm
  have h := holds C false M I r hr
  exact ⟨r.1,r.2,rfl,h.1,h.2⟩

theorem exchange_runs {ops : ℕ} {U : Type} (host : Fin ops × Word → StateT U PMF Word) (op : Fin ops)
    (init : Bool) (Mc M N : Machine) (hm : (wrap C false M).tapes ≤ Mc.tapes) (hn : (wrap C init N).tapes ≤ Mc.tapes)
    (L lim B : ℕ) (q st : Word) (hL : L+1 ≤ nn C) (hs : st.length ≤ nn C) (hB : 4*nn C+4 ≤ B)
    (ht : (wrap C false M).time ≤ B) (ht' : (wrap C init N).time ≤ B) :
    Relay.FwdRuns host (ExchangeRoutine.routine C op Mc _ _ hm hn L lim B init) (Inline.layout q [] st)
      (fun u => (exchangeO C host op init M N L lim q st u).map fun r => (Inline.layout q r.1 r.2.1,r.2.2)) := by
  have hx := List.length_take_le (L+1) q
  cases init
  · let μ := fun p a => output C false N (returned C p a lim)
    have h := ExchangeRoutine.runs_step C host op Mc _ _ hm hn L lim B q st hL hs hB ht ht'
      (by simp [input,encodeTuple_cons,encodeTuple_nil]; omega) (good C M _) μ
      (fun p a => wrap_step C N _) (fun p a => holds C false N _)
    simpa only [exchangeO,μ,PMF.map_bind,PMF.map_comp,Function.comp_def] using h
  · have h := ExchangeRoutine.runs_init C host op Mc _ _ hm hn L lim B q st hL hs hB ht ht' (good C M _)
    simpa only [exchangeO,output,unpack,input,ite_true,returned,wrap_init,PMF.map_bind,PMF.map_comp,Function.comp_def] using h

theorem local_preserves {U : Type} (init : Bool) (M : Machine) (L : ℕ) (q st : Word) (u : U) (r : Word × Word × U)
    (hr : r ∈ (localO C init M L q st u).support) : r.1.length < nn C ∧ r.2.1.length < nn C := by
  rw [localO,PMF.mem_support_map_iff] at hr; obtain ⟨z,hz,rfl⟩ := hr; exact holds C init M _ z hz

theorem exchange_preserves {ops : ℕ} {U : Type} (host : Fin ops × Word → StateT U PMF Word) (op : Fin ops)
    (init : Bool) (M N : Machine) (L lim : ℕ) (q st : Word) (u : U) (r : Word × Word × U)
    (hr : r ∈ (exchangeO C host op init M N L lim q st u).support) : r.1.length < nn C ∧ r.2.1.length < nn C := by
  rw [exchangeO,PMF.mem_support_bind_iff] at hr
  obtain ⟨p,_,hp⟩ := hr; rw [PMF.mem_support_bind_iff] at hp
  obtain ⟨⟨a,v⟩,_,ha⟩ := hp; rw [PMF.mem_support_map_iff] at ha
  obtain ⟨z,hz,rfl⟩ := ha; exact holds C init N _ z hz

end Foundations.CSM.Physical
