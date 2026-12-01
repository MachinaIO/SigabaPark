import Definitions.Def_Foundations_FSProverRoutes
import Definitions.Def_Foundations_FDHSingleCall
import Definitions.Def_Foundations_OPRFOneMorePairResult
import Definitions.Def_Foundations_FiatShamirROMProgramming

/-! Native single-hash port for the honest Fiat–Shamir prover. The prover
retains the witness and private commitment state locally; the external ROM
receives just the statement-and-commitment coordinate. -/
namespace Foundations.FSHonestProofPort
open SigabaNeo SigabaNeo.Tape.Prog Cslib ROM SigmaProtocol FiatShamirROMProgramming
open FSProverRoutes OPRFOneMorePairResult
set_option maxRecDepth 800
set_option maxHeartbeats 250000
abbrev W := List Bool
def encoded (p x y : W) := encodeTuple [p,x,y]
def saved (p x y st t : W) := encodeTuple [p,x,y,st,t]
noncomputable def second (raw : W) := (decodeTuple 1 raw).getD 0 []
def room (n : ℕ) := 200*(n+1)

theorem read_two (raw : W) : OPRFOneMorePairResult.read raw=((decodeTuple 2 raw).getD 0 [],(decodeTuple 2 raw).getD 1 []) := by
  classical
  by_cases h : ∃ xs : List W,xs.length=2 ∧ encodeTuple xs=raw
  · obtain ⟨xs,len,rfl⟩ := h
    obtain ⟨a,b,rfl⟩ := List.length_eq_two.mp len
    rw [reads,show 2=[a,b].length from rfl,decodeTuple_encodeTuple];rfl
  · simp [OPRFOneMorePairResult.read,decodeArgs,decodeTuple,h]

theorem read_one (raw : W) : OPRFOneMorePairResult.read (Turing.MultiTapeTM.frame []++raw)=([],second raw) := by
  classical
  by_cases h : ∃ xs : List W,xs.length=1 ∧ encodeTuple xs=raw
  · obtain ⟨xs,len,rfl⟩ := h
    obtain ⟨a,rfl⟩ := List.length_eq_one_iff.mp len
    change OPRFOneMorePairResult.read (encodeTuple [[],a])=_
    rw [reads,second,show 1=[a].length from rfl,decodeTuple_encodeTuple];rfl
  · have bad : ¬∃ xs : List W,xs.length=2 ∧ encodeTuple xs=Turing.MultiTapeTM.frame []++raw := by
      rintro ⟨xs,len,eq⟩
      obtain ⟨a,b,rfl⟩ := List.length_eq_two.mp len
      have ha := congrArg Turing.MultiTapeTM.unframe eq
      simp only [encodeTuple_cons,Turing.MultiTapeTM.unframe_frame_append] at ha
      subst a
      exact h ⟨[b],rfl,List.append_cancel_left (show Turing.MultiTapeTM.frame []++encodeTuple [b]=_ from eq)⟩
    change ¬∃ xs : List W,xs.length=2 ∧ encodeTuple xs=false::raw at bad
    simp [OPRFOneMorePairResult.read,decodeArgs,bad,second,decodeTuple,h]

noncomputable def pre (M : Machine) (N : ℕ) :=
  (beginCommit N).M.andThenLin ((Carry.onFirst (OPRFOneMorePairResult.machine M) N).andThenLin
    ((commitFlat N).M.andThenLin (address N).M))
noncomputable def post (M : Machine) (N : ℕ) :=
  (resumeFlat N).M.andThenLin ((beginResponse N).M.andThenLin ((Carry.onFirst M N).andThenLin
    ((checkResponse N).M.andThenLin ((Carry.onFirst (OPRFOneMorePairResult.clean N) N).andThenLin
      ((responseFlat N).M.andThenLin (finish N).M)))))

private theorem read_size (w : W) : (OPRFOneMorePairResult.read w).1.length≤w.length ∧ (OPRFOneMorePairResult.read w).2.length≤w.length := by
  unfold OPRFOneMorePairResult.read
  cases e : decodeArgs 2 w with
  | none => simp
  | some l =>
    obtain ⟨hl,ew⟩ := EtM.decodeArgs_some e
    obtain ⟨a,b,rfl⟩ := List.length_eq_two.mp hl
    subst w;simp [encodeTuple_cons,encodeTuple_nil] <;> omega

private theorem carry_next {α : Type} (M F : Machine) (N : ℕ) (word : W) (rest : List W)
    (μ : PMF α) (emit : α → W) (next : α → PMF W) (fit : (encodeTuple (word::rest)).length≤N)
    (source : M.run word=μ.map emit)
    (resume : ∀ a∈μ.support,F.run (encodeTuple (emit a::rest))=next a) :
    ((Carry.onFirst M N).andThenLin F).run (encodeTuple (word::rest))=μ.bind next := by
  rw [Machine.run_andThenLin,encodeTuple_cons,Carry.run_onFirst M N word (encodeTuple rest) fit,source,PMF.map_comp,PMF.bind_map]
  apply Probability.PMF.bind_congr_on_support
  intro a ha
  exact resume a ha

theorem pre_law (M : Machine) (n : ℕ) (p x y : W)
    (hm : M.time≤n) (hp : p.length≤n) (hx : x.length≤n) (hy : y.length≤n) :
    (pre M (room n)).run (encoded p x y) =
      (M.run (encoded p x y)).map fun raw =>
        encodeTuple [coordinate y (OPRFOneMorePairResult.read raw).1,saved p x y (OPRFOneMorePairResult.read raw).2 (OPRFOneMorePairResult.read raw).1] := by
  let w := encoded p x y
  let N := room n
  have fit : (encodeTuple [p,x,y]).length≤N := by simp [N,room,encodeTuple_cons,encodeTuple_nil];omega
  have fit2 : (encodeTuple [w,p,x,y]).length≤N := by simp [N,w,encoded,room,encodeTuple_cons,encodeTuple_nil];omega
  rw [pre,Machine.run_andThenLin,encoded,beginCommit_law _ _ _ _ fit,PMF.pure_bind,←PMF.bind_pure_comp]
  apply carry_next (OPRFOneMorePairResult.machine M) _ N w [p,x,y] (M.run w)
      (fun raw => encodeTuple [(OPRFOneMorePairResult.read raw).1,(OPRFOneMorePairResult.read raw).2]) _ fit2
  · rw [OPRFOneMorePairResult.law,effect,PMF.map_comp];rfl
  intro raw hr
  let t := (OPRFOneMorePairResult.read raw).1
  let st := (OPRFOneMorePairResult.read raw).2
  have a := MLoop.length_le_time_of_mem_run M w raw hr
  obtain ⟨h₁,h₂⟩ := read_size raw
  have ht : t.length≤n := h₁.trans (a.trans hm)
  have hs : st.length≤n := h₂.trans (a.trans hm)
  rw [Machine.run_andThenLin,commitFlat_law _ _ _ _ _ (by simp [N,room,encodeTuple_cons,encodeTuple_nil];omega),PMF.pure_bind]
  have he : encodeTuple [t,st]++encodeTuple [p,x,y]=encodeTuple [t,st,p,x,y] := by simp [encodeTuple_cons,encodeTuple_nil,List.append_assoc]
  rw [he,address_law _ _ _ _ _ _ (by simp [N,room,encodeTuple_cons,encodeTuple_nil];omega)]
  rfl

theorem post_law (M : Machine) (n : ℕ) (p x y st t c : W)
    (hm : M.time≤n) (hp : p.length≤n) (hx : x.length≤n) (hy : y.length≤n)
    (hs : st.length≤n) (ht : t.length≤n) (hc : c.length≤n) :
    (post M (room n)).run (encodeTuple [c,saved p x y st t])=
      (M.run (encodeTuple [p,x,y,st,c])).map (fun raw => encodeTuple [t,second raw]) := by
  let N := room n
  let w := encodeTuple [p,x,y,st,c]
  have a : (encodeTuple [c,saved p x y st t]).length≤N := by simp [N,room,saved,encodeTuple_cons,encodeTuple_nil];omega
  have b : (encodeTuple [c,p,x,y,st,t]).length≤N := by simp [N,room,encodeTuple_cons,encodeTuple_nil];omega
  have d : (encodeTuple [w,t]).length≤N := by simp [N,room,w,encodeTuple_cons,encodeTuple_nil];omega
  rw [post,Machine.run_andThenLin,resumeFlat_law _ _ _ a,PMF.pure_bind,Machine.run_andThenLin]
  change (((beginResponse N).M.run (encodeTuple [c,p,x,y,st,t])).bind _)=_
  rw [beginResponse_law _ _ _ _ _ _ _ b,PMF.pure_bind,←PMF.bind_pure_comp]
  apply carry_next M _ N w [t] (M.run w) id _ d (by rw [PMF.map_id])
  intro raw hr
  have hrn := (MLoop.length_le_time_of_mem_run M w raw hr).trans hm
  let v := Turing.MultiTapeTM.frame []++raw
  have hv : v.length≤n+1 := by simp [v];omega
  have hm₁ : (encodeTuple [raw,t]).length≤N := by simp [N,room,encodeTuple_cons,encodeTuple_nil];omega
  have hm₂ : (encodeTuple [v,t]).length≤N := by simp [N,room,encodeTuple_cons,encodeTuple_nil];omega
  have hz := (read_size v).2
  rw [show OPRFOneMorePairResult.read v=([],second raw) from read_one raw] at hz
  change (second raw).length≤v.length at hz
  simp only [id_eq,Function.comp_apply]
  rw [Machine.run_andThenLin,checkResponse_law _ _ _ hm₁,PMF.pure_bind]
  have source : (OPRFOneMorePairResult.clean N).run v=PMF.pure (encodeTuple [[],second raw]) := by
    rw [clean_run _ _ (by dsimp [N,room];omega),show OPRFOneMorePairResult.read v=([],second raw) from read_one raw]
  have carried := Carry.run_onFirst (OPRFOneMorePairResult.clean N) N v (encodeTuple [t]) hm₂
  rw [source,PMF.pure_map] at carried
  change (Carry.onFirst (OPRFOneMorePairResult.clean N) N).run (encodeTuple [v,t])=PMF.pure (encodeTuple [encodeTuple [[],second raw],t]) at carried
  rw [Machine.run_andThenLin,carried,PMF.pure_bind]
  rw [Machine.run_andThenLin,responseFlat_law _ _ _ (by simp [N,room,encodeTuple_cons,encodeTuple_nil];omega),PMF.pure_bind]
  have flat : encodeTuple [[],second raw]++encodeTuple [t]=encodeTuple [[],second raw,t] := by simp [encodeTuple_cons,encodeTuple_nil,List.append_assoc]
  rw [flat,finish_law _ _ _ _ (by simp [N,room,encodeTuple_cons,encodeTuple_nil];omega)]

noncomputable def machine (I : SigabaNeo.Impl SigmaProtocol.sig) (n : ℕ) :=
  let N := room n
  let P := OPRFOneMorePairResult.machine (pre (I.machine Alg.commit) N)
  FDHSingleCall.machine N n P.time (List.range (N+1)) P (post (I.machine Alg.respond) N)

theorem real {R : Relation} (h : ROM.Params) (p : SigmaProtocol.Params) (I : SigabaNeo.Impl SigmaProtocol.sig)
    (n : ℕ) (x : R.X) (y : R.Y) (s : ROM.State) (pw : (SigmaProtocol.paramsWord R p).length≤n)
    (hx : (R.encX x).length≤n) (hy : (R.encY y).length≤n) (cm : (I.machine Alg.commit).time≤n)
    (rs : (I.machine Alg.respond).time≤n)
    (challenge : ∀ ts∈(commit p I x y).support,∀ v∈(ROM.hash h false (coordinate (R.encY y) ts.1) s).support,v.1.length≤n) :
    (machine I n).runWith (fun q => ROM.hash h false q.2) (encoded (SigmaProtocol.paramsWord R p) (R.encX x) (R.encY y)) s=
      FiatShamirROMProgramming.real p I h x y s (R.encY y) := by
  let N := room n
  let w := encoded (SigmaProtocol.paramsWord R p) (R.encX x) (R.encY y)
  let M := pre (I.machine Alg.commit) N
  let P := OPRFOneMorePairResult.machine M
  let D := OPRFOneMorePairResult.effect M
  have fit : w.length≤N := by simp [N,room,w,encoded,encodeTuple_cons,encodeTuple_nil];omega
  have tags (v : W) (z : W × W) (hz : z∈(D v).support) : z.2.length≤P.time := by
    have he : encodeTuple [z.1,z.2]∈(P.run v).support := by
      rw [show P.run v=_ from OPRFOneMorePairResult.law M v];exact (PMF.mem_support_map_iff ..).mpr ⟨z,hz,rfl⟩
    have := MLoop.length_le_time_of_mem_run P v _ he
    simp [encodeTuple_cons,encodeTuple_nil] at this;omega
  have hd := OPRFOneMorePairResult.exact M w ((I.machine Alg.commit).run w)
    (fun a => coordinate (R.encY y) (OPRFOneMorePairResult.read a).1)
    (fun a => saved (SigmaProtocol.paramsWord R p) (R.encX x) (R.encY y) (OPRFOneMorePairResult.read a).2 (OPRFOneMorePairResult.read a).1)
    (pre_law _ n _ _ _ cm pw hx hy)
  rw [machine,FDHSingleCall.law _ _ _ _ P _ D (fun v _ => OPRFOneMorePairResult.law M v)
    (fun v _ z hz => tags v z hz) _ _ _ fit (List.mem_range.mpr (by omega)),show D w=_ from hd,PMF.bind_map]
  change _=FiatShamirROMProgramming.real p I h x y s (R.encY y)
  have cp : commit p I x y=((I.machine Alg.commit).run w).map OPRFOneMorePairResult.read := by
    simp only [commit,out2,SigabaNeo.Impl.run,PMF.map_comp,Function.comp_def]
    exact congrArg (fun f => PMF.map f _) (funext (fun a => (read_two a).symm))
  rw [FiatShamirROMProgramming.real,cp,PMF.bind_map]
  apply Probability.PMF.bind_congr_on_support
  intro raw hr
  have mem : OPRFOneMorePairResult.read raw∈(commit p I x y).support := by rw [cp];exact (PMF.mem_support_map_iff ..).mpr ⟨raw,hr,rfl⟩
  apply Probability.PMF.bind_congr_on_support
  intro v hv
  have hc := challenge _ mem _ hv
  have size := MLoop.length_le_time_of_mem_run (I.machine Alg.commit) w raw hr
  have bounds := read_size raw
  simp only [Function.comp_apply,List.take_of_length_le hc]
  rw [post_law _ n _ _ _ _ _ _ rs pw hx hy (by omega) (by omega) hc,PMF.map_comp]
  simp only [respond,out1,SigabaNeo.Impl.run,PMF.map_comp,Function.comp_def,second]
  rfl

theorem complete {R : Relation} (h : ROM.Params) (p : SigmaProtocol.Params) (I : SigabaNeo.Impl SigmaProtocol.sig)
    (n : ℕ) (x : R.X) (y : R.Y) (s : ROM.State) (pw : (SigmaProtocol.paramsWord R p).length≤n)
    (hx : (R.encX x).length≤n) (hy : (R.encY y).length≤n) (cm : (I.machine Alg.commit).time≤n)
    (rs : (I.machine Alg.respond).time≤n) (hlen : h.outLen≤n) (table : ∀ e∈s.table,e.2.length≤n) :
    (machine I n).runWith (fun q => ROM.hash h false q.2) (encoded (SigmaProtocol.paramsWord R p) (R.encX x) (R.encY y)) s=
      FiatShamirROMProgramming.real p I h x y s (R.encY y) := by
  apply real h p I n x y s pw hx hy cm rs
  intro ts _ v hv
  let a := coordinate (R.encY y) ts.1
  by_cases fit : a.length≤h.maxInput
  · cases eq : s.table.lookup a with
    | none =>
      rw [hash_fresh h false a s fit eq] at hv
      obtain ⟨c,hc,rfl⟩ := (PMF.mem_support_map_iff ..).mp hv
      exact (BitString.length_of_mem_support_uniformList hc).le.trans hlen
    | some c =>
      rw [hash_hit h false a c s fit eq,PMF.mem_support_pure_iff] at hv
      subst v
      obtain ⟨l,k,e,_⟩ := List.lookup_eq_some_iff.mp eq
      exact table (a,c) (e ▸ List.mem_append_right _ (List.mem_cons_self ..))
  · change v∈(ROM.hash h false a s).support at hv
    simp [ROM.hash,fit] at hv
    subst v;simp
end Foundations.FSHonestProofPort
