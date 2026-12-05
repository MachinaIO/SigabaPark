import Definitions.Def_Foundations_GeneralLamportRedTable
import Definitions.Def_Foundations_GeneralLamportNativeInversion

/-! Clocked preparation for a single-image inversion experiment. Fresh fair
bits form the full dummy table independently of the challenged image. Only
the public image at the designated coordinate is replaced. -/
namespace Foundations.GeneralLamport.Native.RedPlant
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib Turing GGMHM GlueP ElGamalM
open Yao.PrepWriter Cascade.PacketRoute ShamirRoot
abbrev W := List Bool
def count (a : Config) := a.ids.length*a.p.outLen

def sampleP (n w : ℕ) : Prog 42 := coinsL 1 37 n ⨾ frmL 41 (n+w) [1,0]
noncomputable def sample (a : Config) : Stage :=
  ⟨pM (sampleP (count a) a.p.outLen) a.p.outLen,
    KM*(a.p.outLen+(3*count a+1+(2*(5*(count a+a.p.outLen)+2)+1))+1)^2,by
      simpa [sampleP,pcount,pcount_coinsL,pcount_frmL] using cost_pM_le (sampleP (count a) a.p.outLen)
        (show (sampleP (count a) a.p.outLen).LoopFree from ⟨lf_coinsL ..,lf_frmL ..⟩) a.p.outLen⟩

theorem sample_run (a : Config) (y : W) (hy : y.length=a.p.outLen) :
    (sample a).M.run y=(uniformWord (count a)).map (fun z => encodeTuple [z,y]) := by
  rw [sample,run_pM_law _ (show (sampleP (count a) a.p.outLen).LoopFree from ⟨lf_coinsL ..,lf_frmL ..⟩) _ _ hy.le,
    sampleP,law_seq,law_coinsL (by decide) _ _ (by rfl),PMF.bind_map,PMF.map_bind,← PMF.bind_pure_comp]
  apply Probability.PMF.bind_congr_on_support
  intro z hz
  have h := BitString.length_of_mem_support_uniformList hz
  simp only [Function.comp_apply]
  rw [law_eq_run_of_coinFree _ (cf_frmL ..),PMF.pure_map]
  rw [run_frmL _ _ _ _ (by decide) (by decide) (by
    intro i hi;rcases List.mem_cons.mp hi with rfl|hi
    · simp [inputStore,h]
    · obtain rfl := List.mem_singleton.mp hi;simp [inputStore,hy])]
  simp [inputStore]

theorem uniform_flat (a : Config) :
    uniformWord (count a)=(Probability.PMF.uniformOfFintype (Hybrid.Table a)).map
      (fun t => (List.ofFn (Hybrid.words a t)).flatten) := by
  have e := Probability.PMF.uniformOfFintype_map_equiv (PRFOutputBlocks.flattenEquiv a.ids.length a.p.outLen)
  have H := congrArg (PMF.map PRF.funWord) e.symm
  rw [PMF.map_comp] at H
  exact H.trans (by congr 1;funext t;exact PRFOutputBlocks.flatten_eq ..)

noncomputable def publicTable (a : Config) :=
  seq (RedTable.frames a.p.outLen a.ids.length) (seq (RedTable.duplicate a) (seq (RedTable.enterS a) (RedTable.mapS a)))

theorem public_run (a : Config) (xs : List W) (hl : xs.length=a.ids.length)
    (hw : ∀ v∈xs,v.length=a.p.outLen) :
    (publicTable a).M.run xs.flatten=PMF.pure (encodeTuple [encodeTuple xs,encodeTuple (xs.map a.f)]) := by
  let es := encodeTuple xs
  have he : es.length=RedTable.width a := by simp [es,RedTable.width,Glue.length_encodeTuple_eq _ _ hw,hl]
  let lp : Lamport.Params := ⟨0,a.p.outLen,0⟩
  have h := LamportEntryU.mapper_run lp a.level a.g a.f a.computes a.images es xs a.ids.length (RedTable.width a) he hl hw
  rw [publicTable,followed _ _ _ _ (RedTable.frames_law _ _ _ hl hw),followed _ _ _ _ (RedTable.dup_run a es he),
    followed _ _ _ _ (enter_run _ es xs _ _ _ he hl hw)]
  exact h

noncomputable def unpack (a : Config) := route (RedHandler.L a) [1,2]
  (cat (framed (field (RedHandler.L a) 2)) (field (RedHandler.L a) 1))

theorem unpack_run (a : Config) (y es ys : W) (h : (encodeTuple [encodeTuple [es,ys],y]).length≤RedHandler.L a) :
    (unpack a).M.run (encodeTuple [encodeTuple [es,ys],y])=PMF.pure (encodeTuple [y,es,ys]) := by
  rw [unpack,route_run _ _ _ _ (by unfold Reserved;decide) (by decide) (by decide) rfl h]
  have hu := (field_len _ (encodeTuple [es,ys]) (by simp : encodeTuple [es,ys]∈[encodeTuple [es,ys],y])).trans h
  have hv := (field_len _ y (by simp : y∈[encodeTuple [es,ys],y])).trans h
  simp only [cat,framed,field,slice,ld,updApp,env,port,Function.update_self,List.drop_zero] at *
  simpa [cat,framed,field,slice,ld,updApp,env,port,List.take_of_length_le,hu,hv] using congrArg PMF.pure (encodeTuple_cons y [es,ys]).symm

def replace (w i N : ℕ) := cat (slice 3 0 (i*(2*w+1)))
  (cat (framed (field N 1)) (slice 3 ((i+1)*(2*w+1)) N))

theorem slice_set (w : ℕ) (xs : List W) (i : ℕ) (hi : i<xs.length) (hw : ∀ x∈xs,x.length=w) (y : W) :
    (encodeTuple xs).take (i*(2*w+1))++(MultiTapeTM.frame y++(encodeTuple xs).drop ((i+1)*(2*w+1)))=
      encodeTuple (xs.set i y) := by
  induction xs generalizing i with
  | nil => simp at hi
  | cons z zs ih =>
    have hz : (MultiTapeTM.frame z).length=2*w+1 := by rw [length_frame,hw z (.head ..)]
    cases i with
    | zero => simp [encodeTuple_cons,← hz]
    | succ i =>
      have he : i<zs.length := by simpa using hi
      have h₁ : (i+1)*(2*w+1)=(MultiTapeTM.frame z).length+i*(2*w+1) := by rw [hz,Nat.succ_mul,Nat.add_comm]
      have h₂ : (i+1+1)*(2*w+1)=(MultiTapeTM.frame z).length+(i+1)*(2*w+1) := by rw [hz,Nat.succ_mul (i+1),Nat.add_comm]
      simp only [encodeTuple_cons,h₁,List.take_length_add_append,List.set_cons_succ]
      rw [h₂,List.drop_length_add_append,List.append_assoc,ih _ he (fun t ht => hw t (.tail _ ht))]


noncomputable def place (a : Config) (j : Position.Idx a) :=
  let N := RedHandler.L a
  route N [1,2,3] (tuple [tuple [lit (Signature.paramsWord a.q),replace a.p.outLen j.val N],field N 2,lit []])

noncomputable def machine (a : Config) (j : Position.Idx a) :=
  seq (sample a) (seq (first (RedHandler.L a) (publicTable a)) (seq (unpack a) (place a j)))

theorem place_run (a : Config) (j : Position.Idx a) (y : W) (xs ys : List W)
    (hl : ys.length=a.ids.length) (hw : ∀ v∈ys,v.length=a.p.outLen)
    (h : (encodeTuple [y,encodeTuple xs,encodeTuple ys]).length≤RedHandler.L a) :
    (place a j).M.run (encodeTuple [y,encodeTuple xs,encodeTuple ys])=PMF.pure
      (RedHandler.state (encodeTuple [Signature.paramsWord a.q,encodeTuple (ys.set j y)]) (encodeTuple xs) []) := by
  rw [place,route_run _ _ _ _ (by unfold Reserved;decide) (by decide) (by decide) rfl h]
  have ha := (field_len _ y (by simp : y∈[y,encodeTuple xs,encodeTuple ys])).trans h
  have hb := (field_len _ (encodeTuple xs) (by simp : encodeTuple xs∈[y,encodeTuple xs,encodeTuple ys])).trans h
  have hc := (field_len _ (encodeTuple ys) (by simp : encodeTuple ys∈[y,encodeTuple xs,encodeTuple ys])).trans h
  have hd : ((encodeTuple ys).drop ((j.val+1)*(2*a.p.outLen+1))).length≤RedHandler.L a := by simp;omega
  have hi : j.val<ys.length := by rw [hl];exact j.isLt
  simp [value_tuple,RedHandler.state,replace,field,slice,env,port,ld,updApp,cat,framed,lit,
    List.take_of_length_le,ha,hb,hd,slice_set _ ys _ hi hw]
  all_goals rw [List.take_of_length_le hd,slice_set _ ys _ hi hw]

theorem machine_run (a : Config) (j : Position.Idx a) (y : W) (hy : y.length=a.p.outLen) :
    (machine a j).M.run y = (Probability.PMF.uniformOfFintype (Hybrid.Table a)).map (fun t =>
      let xs := Hybrid.words a t
      RedHandler.state (encodeTuple [Signature.paramsWord a.q,
        encodeTuple ((List.ofFn (a.f ∘ xs)).set j.val y)]) (encodeTuple (List.ofFn xs)) []) := by
  rw [machine,ShamirRoot.seq,Machine.run_andThenLin,sample_run _ _ hy,uniform_flat,PMF.map_comp,PMF.bind_map,
    ← PMF.bind_pure_comp]
  apply Probability.PMF.bind_congr_on_support
  intro t _
  let xs := List.ofFn (Hybrid.words a t)
  let ys := xs.map a.f
  have hl : xs.length=a.ids.length := by simp [xs]
  have hw : ∀ x∈xs,x.length=a.p.outLen := by
    intro x hx;obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hx;exact PRF.funWord_length _
  have hyw : ∀ v∈ys,v.length=a.p.outLen := by
    intro v hv;obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hv;exact a.images _ (hw _ hx)
  have he : (encodeTuple xs).length=RedTable.width a := by simp [RedTable.width,Glue.length_encodeTuple_eq _ _ hw,hl]
  have he' : (encodeTuple ys).length=RedTable.width a := by simp [RedTable.width,Glue.length_encodeTuple_eq _ _ hyw,ys,hl]
  have hf : xs.flatten.length≤RedTable.width a := by
    rw [List.length_flatten]
    have hall : xs.map List.length=List.replicate xs.length a.p.outLen := List.eq_replicate_iff.mpr
      ⟨by simp, by intro v hv;obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hv;exact hw _ hx⟩
    rw [hall,List.sum_replicate_nat,hl,RedTable.width];gcongr;omega
  have hn : 1≤a.ids.length := Nat.succ_le_of_lt (Nat.zero_lt_of_lt j.isLt)
  have wt : a.p.outLen≤a.ids.length*(2*a.p.outLen+1) := by nlinarith [Nat.mul_le_mul_right (2*a.p.outLen+1) hn]
  have u : (encodeTuple [xs.flatten,y]).length≤RedHandler.L a := by
    simp [PRFMAC.length_two,RedHandler.L,RedTable.width] at *;omega
  have v : (encodeTuple [encodeTuple [encodeTuple xs,encodeTuple ys],y]).length≤RedHandler.L a := by
    simp [PRFMAC.length_two,he,he',hy,RedTable.width,RedHandler.L];omega
  have k : (encodeTuple [y,encodeTuple xs,encodeTuple ys]).length≤RedHandler.L a := by
    simp [PRFMAC.length_three,he,he',hy,RedTable.width,RedHandler.L];omega
  simp only [Function.comp_apply]
  rw [followed _ _ _ _ (carried _ _ _ _ [y] u (public_run a xs hl hw)),followed _ _ _ _ (unpack_run _ _ _ _ v),
    place_run _ _ _ _ _ (by simp [ys,hl]) hyw k]
  simp [ys,xs,List.map_ofFn,Function.comp_def]

end Foundations.GeneralLamport.Native.RedPlant
