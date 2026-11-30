import Definitions.Def_Foundations_SaltedForwardViews

/-! # The adaptive base-signing oracle machine for salted signatures

The inlined attacker runs on its input and can make arbitrarily interleaved
signing requests within its clock. Its one external channel is the base
signature challenger. Rejected message lengths leave the host log unchanged. -/
namespace Foundations.SaltedForwardMachine
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib Turing
open HashSignS EtMM EtMR ElGamalM SchnorrIDR NumberKit GlueP GGMHM MRoutine
open SaltedSignatureTape (W)
open SaltedForwardViews

def width (M : Machine) (lim : ℕ) := M.time+lim+1
def cap (M : Machine) (T lim : ℕ) := 4*(M.time+T+lim+2)

noncomputable def handler (M : Machine) (lens : List ℕ) (T lim : ℕ) :=
  let N := width M lim
  gR M M le_rfl T lim (first lens) (second N lim) (finish N) (cap M T lim) N

noncomputable def machine (M : Machine) (lens : List ℕ) (A : Machine 1) (lim : ℕ) :=
  let H := handler M lens A.time lim
  InlineFwd.fwdMachine (fun _ : Fin 1 => H) A [] H.time (4*(width M lim+1))

def Stable (T : ℕ) (q st : W) := q.length≤T ∧ st=[]

theorem fieldBounds (M : Machine) (q x r : W) (h : encodeTuple [x,r] ∈ (M.run q).support) :
    x.length≤M.time ∧ r.length≤M.time := by
  have hl := MLoop.length_le_time_of_mem_run _ _ _ h
  rw [PRFMAC.length_two] at hl; omega

theorem hypotheses (M : Machine) (draw : W → PMF (W × W)) (lens : List ℕ) (T lim : ℕ)
    (law : ∀ q, q.length≤T → M.run q = (draw q).map fun z => encodeTuple [z.1,z.2]) :
    GHyp M T lim (cap M T lim) (width M lim) (first lens) (second (width M lim) lim)
      (finish (width M lim)) (Stable T) := by
  obtain ⟨l₁,c₁,l₂,c₂,l₃,c₃⟩ := shapes lens (width M lim) lim
  refine ⟨l₁,c₁,l₂,c₂,l₃,c₃,by unfold cap;omega,?_,?_,?_⟩
  · rintro q st ⟨_,rfl⟩;simp
  · rintro q st ⟨hq,rfl⟩
    unfold v1;rw [firstLaw lens T q hq]
    refine ⟨?_,by rfl⟩
    intro i; simp only [before,ℓB,Function.update_apply,EtMM.flagW];split_ifs <;> simp_all [cap] <;> omega
  · rintro q st ⟨hq,rfl⟩ o ho
    simp only [v1,firstLaw lens T q hq,before,Function.update_self] at ho
    have orig := ho
    rw [law q hq] at ho
    obtain ⟨⟨x,r⟩,_,rfl⟩ := (PMF.mem_support_map_iff ..).mp ho
    obtain ⟨hx,hr⟩ := fieldBounds M q x r orig
    unfold v3 v1
    rw [firstLaw lens T q hq,secondLaw (width M lim) lim _ q r x (by unfold width;omega) (by unfold width;omega)]
    split
    · refine ⟨?_,rfl,rfl,fun _ => ⟨x,rfl,by unfold width;omega⟩⟩
      intro i
      simp only [ready,vQ,ℓB,Function.update_apply]
      split_ifs <;> simp [cap,length_frame] <;> omega
    · exact ⟨fits_lv (by simp) (by simp),rfl,rfl,fun h => False.elim (h rfl)⟩

noncomputable def joint {τ : Type} (O : Fin 1 × W → StateT τ PMF W) (draw : W → PMF (W × W))
    (lens : List ℕ) (lim : ℕ) (q : Fin 1 × W) (u : Unit × τ) :=
  if q.2.length∈lens then (draw q.2).bind fun z => (O (0,z.1) u.2).map fun a =>
    (encodeTuple [a.1.take lim,z.2],((),a.2))
  else PMF.pure ([],u)

theorem runs {τ : Type} (O : Fin 1 × W → StateT τ PMF W) (M : Machine) (draw : W → PMF (W × W))
    (lens : List ℕ) (T lim : ℕ)
    (law : ∀ q, q.length≤T → M.run q = (draw q).map fun z => encodeTuple [z.1,z.2])
    (q : W) (hq : q.length≤T) :
    Relay.FwdRuns O (handler M lens T lim) (Inline.layout q [] [])
      (fun u => (joint O draw lens lim (0,q) ((),u)).map (fun a => (Inline.layout q a.1 [],a.2.2))) := by
  rw [layout_G]
  have base := fwdRuns_gR (Mc:=M) (h:=le_rfl) O (hypotheses M draw lens T lim law) q [] ⟨hq,rfl⟩
  convert base using 1 <;> try rfl
  funext u
  symm
  unfold gLaw
  have h1 : v1 T (first lens) q [] 40 = q := by rw [v1,firstLaw lens T q hq]; rfl
  rw [h1,law q hq,PMF.bind_map]
  have mid (x r : W) (hz : (x,r)∈(draw q).support) :
      v3 T (first lens) (second (width M lim) lim) q [] (encodeTuple [x,r]) =
        if q.length∈lens then ready r (MultiTapeTM.frame x ++ List.replicate lim true) else lv [] [] := by
    have hm : encodeTuple [x,r]∈ (M.run q).support := by
      rw [law q hq];exact (PMF.mem_support_map_iff ..).mpr ⟨_,hz,rfl⟩
    obtain ⟨hx,hr⟩ := fieldBounds M q x r hm
    unfold v3 v1
    rw [firstLaw lens T q hq,secondLaw (width M lim) lim _ q r x (by unfold width;omega) (by unfold width;omega)]
    simp
  by_cases valid : q.length∈lens
  · simp only [joint,valid,ite_true,PMF.map_bind]
    apply Probability.PMF.bind_congr_on_support
    rintro ⟨x,r⟩ hz
    have hm : encodeTuple [x,r] ∈ (M.run q).support := by
      rw [law q hq];exact (PMF.mem_support_map_iff ..).mpr ⟨_,hz,rfl⟩
    obtain ⟨hx,hr⟩ := fieldBounds M q x r hm
    simp only [Function.comp_apply]
    rw [mid x r hz]
    simp only [valid,decide_true,ite_true,ready,vQ,Function.update_of_ne,ne_eq,Fin.reduceEq,not_false_eq_true,
      Function.update_self,List.cons_ne_nil,ite_false,PMF.map_comp]
    rw [MultiTapeTM.unframe_frame_append]
    apply Probability.PMF.map_congr_on_support
    rintro ⟨a,s⟩ _
    change (G M q (run (finish (width M lim)) (Function.update (ready r (MultiTapeTM.frame x ++ List.replicate lim true)) 37 (a.take lim))),s) = _
    rw [finishLaw (width M lim) _ r (a.take lim) (by unfold width;omega) (by have := List.length_take_le lim a;unfold width;omega),← layout_G]
    rfl
  · simp only [joint,valid,ite_false,PMF.pure_map]
    rw [← PMF.bind_const (draw q) (PMF.pure (Inline.layout q [] [],u))]
    apply Probability.PMF.bind_congr_on_support
    rintro ⟨x,r⟩ hz
    have hm : encodeTuple [x,r] ∈ (M.run q).support := by
      rw [law q hq];exact (PMF.mem_support_map_iff ..).mpr ⟨_,hz,rfl⟩
    obtain ⟨hx,hr⟩ := fieldBounds M q x r hm
    simp only [Function.comp_apply,mid x r hz,valid,ite_false]
    simp [lv,layout_G]

end Foundations.SaltedForwardMachine
