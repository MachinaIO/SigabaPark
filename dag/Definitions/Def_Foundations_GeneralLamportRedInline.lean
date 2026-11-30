import Definitions.Def_Foundations_GeneralLamportRedHandlerLaw
import Definitions.Def_Foundations_Yao_AuthRedInstall
import Definitions.Def_Foundations_WinternitzRoutineU

/-! Install both channels of the fetched-input simulation. The hidden channel
returns the original public input, and the signing channel updates the compact
one-query log. Both routines have a fixed clock independent of the attacker. -/
namespace Foundations.GeneralLamport.Native.RedInline
open SigabaNeo SigabaNeo.Inline SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib Turing
open GlueP Yao.PrepWriter Cascade.PacketRoute ShamirRoot MRoutine GGMRoutine
open RedHandler (L pubLimit state tok ans)
abbrev W := List Bool

noncomputable def fetch (a : Config) :=
  seq (RedHandler.openState (L a) a) (route (L a) [1,2,3,4,5]
    (tuple [field (L a) 3,tuple [field (L a) 3,field (L a) 4,field (L a) 5]]))

theorem fetch_run (a : Config) (q pk xs t : W) (hq : q.length≤a.v+1)
    (hp : pk.length≤pubLimit a) (hx : xs.length≤a.ids.length*(2*a.p.outLen+1)) (ht : t.length≤a.v+1) :
    (fetch a).M.run (encodeTuple [q,state pk xs t])=PMF.pure (encodeTuple [pk,state pk xs t]) := by
  have h := RedHandler.openState_run (L a) a q (state pk xs t) (by
    simp [state,PRFMAC.length_three,PRFMAC.length_two,L];omega)
  have e : encodeTuple [[decide (Signature.IsMsg a.q q)],q]++state pk xs t =
      encodeTuple [[decide (Signature.IsMsg a.q q)],q,pk,xs,t] := by simp [state,encodeTuple_cons,encodeTuple_nil]
  rw [e] at h
  rw [fetch,followed _ _ _ _ h,route_run _ _ _ _ (by unfold Reserved;decide) (by decide) (by decide) rfl
    (by simp [encodeTuple_cons,encodeTuple_nil,L];omega)]
  have h₁ : pk.length≤L a := by unfold L;omega
  have h₂ : xs.length≤L a := by unfold L;omega
  have h₃ : t.length≤L a := by unfold L;omega
  simp [value_tuple,field,slice,env,port,ld,updApp,state,List.take_of_length_le,h₁,h₂,h₃]

noncomputable def localM (a : Config) (j : Option (Position.Idx a)) (o : Fin 2) :=
  if o=1 then (fetch a).M else (RedHandler.handler (L a) a (j.map Fin.val)).M


noncomputable def bank (a : Config) (j : Option (Position.Idx a)) :=
  max (localM a j 0).tapes (localM a j 1).tapes
theorem fits (a : Config) (j : Option (Position.Idx a)) (o : Fin 2) :
    (localM a j o).tapes≤bank a j := by
  fin_cases o
  · exact le_max_left _ _
  · exact le_max_right _ _
noncomputable def padded (a : Config) (j : Option (Position.Idx a)) (o : Fin 2) :=
  Yao.AuthRedInstall.reserve (localM a j o) (bank a j) (fits a j o)
noncomputable def H (a : Config) (j : Option (Position.Idx a)) (o : Fin 2) :
    Routine (42+(bank a j+bank a j+1+2)+3) := routM a.v (L a) (padded a j o) 0
noncomputable def clock (a : Config) (j : Option (Position.Idx a)) :=
  max (tT a.v (L a) (padded a j 0)) (tT a.v (L a) (padded a j 1))
theorem time_le (a : Config) (j : Option (Position.Idx a)) (o : Fin 2) :
    tT a.v (L a) (padded a j o)≤clock a j := by
  fin_cases o
  · exact le_max_left _ _
  · exact le_max_right _ _

noncomputable def machine (a : Config) (j : Option (Position.Idx a)) (A : Machine 1) :=
  (QFetchU.machine [] (pubLimit a) A).inlineOracleInit (H a j) [] (L a) (clock a j+0*2) (L a)

noncomputable def joint (a : Config) (j : Option (Position.Idx a)) (xs : Position.Idx a → W) (pk : W) :
    Fin 2 × W → StateT Log PMF W := fun q s =>
  if q.1=1 then PMF.pure (pk,s) else Position.withAnswer a (ans a j xs) (0,q.2) s

def enc (pk : W) (xs : List W) (log : Log) := state pk (encodeTuple xs) (tok log)

theorem local_run (a : Config) (j : Option (Position.Idx a)) (xs : Position.Idx a → W)
    (hw : ∀ i,(xs i).length=a.p.outLen) (pk : W) (hp : pk.length≤pubLimit a)
    (o : Fin 2) (q : W) (log : Log) (hi : Position.inv a log) :
    (padded a j o).run (encodeTuple [q.take (a.v+1),enc pk (List.ofFn xs) log])=
      (joint a j xs pk (o,q) log).map (fun r => encodeTuple [r.1,enc pk (List.ofFn xs) r.2]) := by
  rw [padded,Yao.AuthRedInstall.run_reserve]
  by_cases h : o=1
  · simp only [localM,joint,h,ite_true,PMF.pure_map,enc]
    apply fetch_run _ _ _ _ _ (List.length_take_le ..) hp _ (RedHandler.token_len a log hi)
    rw [Glue.length_encodeTuple_eq _ a.p.outLen (by simpa using hw),List.length_ofFn]
  · simpa only [localM,joint,h,ite_false,enc] using RedHandler.signing a j q pk xs log hp hw hi

theorem enc_le (a : Config) (pk : W) (hp : pk.length≤pubLimit a) (xs : Position.Idx a→W)
    (hw : ∀ i,(xs i).length=a.p.outLen) (s : Log) (hi : Position.inv a s) :
    (enc pk (List.ofFn xs) s).length≤L a := by
  have := RedHandler.token_len a s hi
  have hx : ∀ x∈List.ofFn xs,x.length=a.p.outLen := by simpa using hw
  simp [enc,state,PRFMAC.length_three,Glue.length_encodeTuple_eq _ _ hx,L]
  omega


theorem typed {σ : Type} (V B : ℕ) (M : Machine) (q es : W) (he : es.length≤B)
    (F : PMF (W × σ)) (E : σ → W)
    (law : M.run (encodeTuple [q.take (V+1),es])=F.map (fun z => encodeTuple [z.1,E z.2])) :
    (routM V B M 0).RunsIn (tT V B M) (layout q [] es) (F.map (fun z => layout q z.1 (E z.2))) := by
  have run := runsIn_routM V B M 0 q es he
  rw [law,PMF.map_comp] at run
  have key : F.map ((fun w => EtMR.G M q (Prog.run (stC (NN V B M))
      (Function.update (vA (q.take (V+1)) es) 41 w))) ∘
        fun z : W × σ => encodeTuple [z.1,E z.2]) = F.map (fun z => layout q z.1 (E z.2)) := by
    rw [← PMF.bind_pure_comp,← PMF.bind_pure_comp]
    apply Probability.PMF.bind_congr_on_support
    intro y hy
    have mem : encodeTuple [y.1,E y.2] ∈ (M.run (encodeTuple [q.take (V+1),es])).support := by
      rw [law];exact (PMF.mem_support_map_iff ..).mpr ⟨y,hy,rfl⟩
    have bound := MLoop.length_le_time_of_mem_run M _ _ mem
    rw [len_pair] at bound
    simp only [Function.comp_apply]
    rw [run_stC _ _ _ y.1 (E y.2) (by unfold NN;omega) (by unfold NN;omega),← EtMR.layout_G]
  rw [key] at run;exact run

set_option maxHeartbeats 1200000 in
theorem handles (a : Config) (j : Option (Position.Idx a)) (xs : Position.Idx a→W)
    (hw : ∀ i,(xs i).length=a.p.outLen) (pk : W) (hp : pk.length≤pubLimit a) (B : Machine 2) :
    HandlesP B (H a j) (joint a j xs pk) (enc pk (List.ofFn xs)) (Position.inv a) (clock a j) 0 (L a) where
  runs o q log _ hi := by
    have run := typed a.v (L a) (padded a j o) q (enc pk (List.ofFn xs) log) (enc_le a pk hp xs hw log hi)
      (joint a j xs pk (o,q) log) (enc pk (List.ofFn xs)) (local_run a j xs hw pk hp o q log hi)
    exact (run.mono (time_le a j o)).mono (Nat.le_add_right ..)
  inv o q log _ hi r hr := by
    by_cases h : o=1
    · simp [joint,h] at hr;subst r;exact ⟨hi,hp.trans (by unfold L;omega)⟩
    · simp only [joint,h,ite_false] at hr
      refine ⟨Position.inv_step a _ _ _ hi _ _ hr,?_⟩
      unfold Position.withAnswer at hr
      split_ifs at hr
      · rw [PMF.mem_support_pure_iff] at hr;subst r
        have hs := selected_width (mask (a.P q)) (List.ofFn xs) a.p.outLen (by simpa using hw)
        simp only [List.length_ofFn] at hs
        cases j with
        | none => exact hs.trans (by unfold L;omega)
        | some i => change (if i∈a.P q then [] else Position.answer a xs q).length≤_;split <;> first | exact Nat.zero_le _ | exact hs.trans (by unfold L;omega)
      · rw [PMF.mem_support_pure_iff] at hr;subst r;exact Nat.zero_le _

theorem run (a : Config) (j : Option (Position.Idx a)) (A : Machine 1) (xs : Position.Idx a→W)
    (hw : ∀ i,(xs i).length=a.p.outLen) (pk : W) (hp : pk.length≤pubLimit a) :
    (machine a j A).run (enc pk (List.ofFn xs) []) =
      (A.runWith (Position.withAnswer a (ans a j xs)) pk []).map
        (fun r => pairOut r.1 (enc pk (List.ofFn xs) r.2)) := by
  rw [machine,Machine.run_inlineOracleInitP _ _ [] _ _ _ _ _ _ _ (handles a j xs hw pk hp _)
    (enc_le a pk hp xs hw) [] ⟨by simp,by simp⟩ _ rfl]
  have fetchLaw : joint a j xs pk (Fin.last 1,[]) [] = PMF.pure (pk,[]) := rfl
  rw [QFetchU.machine_law [] (pubLimit a) _ A [] (by rw [fetchLaw];intro r hr;rw [PMF.mem_support_pure_iff] at hr;subst r;exact hp),
    fetchLaw,PMF.pure_bind]
  congr 2
  funext q s
  rcases q with ⟨o,q⟩
  fin_cases o
  rfl
end Foundations.GeneralLamport.Native.RedInline
