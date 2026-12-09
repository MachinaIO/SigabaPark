import Definitions.Def_Foundations_Yao_HybridRowSpec
import Definitions.Def_Foundations_Yao_HybridFinish
import Definitions.Def_Foundations_Yao_GarblePrep

/-! The shared row-machine loop and its serializer. The input queue contains
four routed jobs per gate. Its final result is the full consumed one-shot answer. -/
namespace Foundations.Yao.HybridBatch
open SigabaNeo Garbling Cslib Turing.MultiTapeTM HybridRowSpec

structure Env (p : Params) (ι κ : ℕ) where
  v : ℕ → Bool
  j : ℕ
  h : List Bool → List Bool
  σ : HR p ι κ
  F : List Bool → List Bool → List Bool

def mask {p : Params} {ι κ : ℕ} (e : Env p ι κ) (w : ℕ) (u : Bool) (z : List Bool) :=
  (maskS e.F e.v e.j e.h e.σ w u z).take (κ+1)
def plain {p : Params} {ι κ : ℕ} (e : Env p ι κ) := tokOf (rOf e.σ.1) (kOf e.σ.1)
def entry {p : Params} {ι κ : ℕ} (e : Env p ι κ) (pw : List Bool) (t : ℕ) (g : ℕ × ℕ) (a b : Bool) :
    MaskLoop.Job := (payload pw (job e.v e.j e.h e.σ t g a b),
      row ι p.inputs t g (rOf e.σ.1) (mask e) (plain e) (idl e.v e.j) a b)
def groups {p : Params} {ι κ : ℕ} (e : Env p ι κ) (pw : List Bool) : ℕ → GateList → List (List MaskLoop.Job)
  | _,[] => []
  | t,g::gs => let q := entry e pw t g
    [q false false,q false true,q true false,q true true] :: groups e pw (t+1) gs

theorem count_groups {p : Params} {ι κ : ℕ} (e : Env p ι κ) (pw : List Bool) (t : ℕ) (gs : GateList) :
    (groups e pw t gs).length = gs.length ∧ (groups e pw t gs).flatten.length = 4*gs.length := by
  induction gs generalizing t with
  | nil => simp [groups]
  | cons g gs ih => simp [groups,(ih (t+1)).1,(ih (t+1)).2];omega

theorem table_groups {p : Params} {ι κ : ℕ} (e : Env p ι κ) (pw : List Bool) (t : ℕ) (gs : GateList) :
    ((groups e pw t gs).map (List.map Prod.snd)).map encodeTuple =
      tables ι p.inputs (rOf e.σ.1) (mask e) (plain e) (idl e.v e.j) t gs := by
  induction gs generalizing t with
  | nil => rfl
  | cons g gs ih => exact congrArg (_ :: ·) (ih (t+1))

theorem group_size {p : Params} {ι κ : ℕ} (e : Env p ι κ) (pw : List Bool) (t : ℕ) (gs : GateList) :
    ∀ q ∈ groups e pw t gs, q.length = 4 := by
  induction gs generalizing t with
  | nil => simp [groups]
  | cons g gs ih => intro q h; rcases List.mem_cons.mp h with rfl|h; exact rfl; exact ih _ _ h

theorem framed (gs : List (List MaskLoop.Job)) : encodeTuple (gs.flatten.map Prod.snd) =
    ((gs.map (List.map Prod.snd)).map encodeTuple).flatten := by
  induction gs with
  | nil => rfl
  | cons q gs ih => simp only [List.flatten_cons,List.map_append,List.map_cons,GarblePrep.enc_append,ih]

theorem one {p : Params} {k ι κ : ℕ} (e : Env p ι κ) {G : Impl PRF.sig}
    (hc : PRFComputes (prfParams k κ ι) G e.F) (t : ℕ) (ht : t < p.gates) (g : ℕ × ℕ)
    (a b : Bool) (B : ℕ) (hw : (PRF.paramsWord (prfParams k κ ι)).length ≤ B) (hk : κ+2 ≤ B) (hi : ι+3 ≤ B) :
    let q := entry e (PRF.paramsWord (prfParams k κ ι)) t g a b
    (HybridRow.machine (G.machine PRF.Alg.eval) k κ ι).run q.1 = PMF.pure (frame q.2) ∧
      q.1.length ≤ 40*B+25 ∧ q.2.length ≤ κ+1 := by
  intro q
  refine ⟨HybridRowSpec.run hc e.v e.j e.h e.σ t ht g a b,?_,?_⟩
  · have hd (i : ℕ) : rd p.inputs t i < nW p := (rd_lt ..).trans (by unfold nW; omega)
    have ho : p.inputs+1+t < nW p := by unfold nW; omega
    let J := job e.v e.j e.h e.σ t g a b
    have h1 : J.ka.length = κ := length_kOf _ (hd _) _
    have h2 : J.kb.length = κ := length_kOf _ (hd _) _
    have h3 : J.za.length = ι+3 := length_pt ..
    have h4 : J.zb.length = ι+3 := length_pt ..
    have h5 := HybridRow.tag_le (fits e.v e.j e.h e.σ (rd p.inputs t g.1) (xor a (rOf e.σ.1 (rd p.inputs t g.1))) (pt ι t a b false))
    have h6 := HybridRow.tag_le (fits e.v e.j e.h e.σ (rd p.inputs t g.2) (xor b (rOf e.σ.1 (rd p.inputs t g.2))) (pt ι t a b true))
    change (HybridRow.tag J.a).length ≤ κ+1+1 at h5
    change (HybridRow.tag J.b).length ≤ κ+1+1 at h6
    have h7 : J.plain.length ≤ κ+1 := by dsimp [J,job]; split <;> simp [tokOf,length_kOf _ ho,length_zerosW]
    change (payload _ J).length ≤ _
    simp only [payload,SigabaNeo.Tape.Prog.encodeTuple_cons,SigabaNeo.Tape.Prog.encodeTuple_nil,
      List.length_append,length_frame,List.length_nil] at *
    omega
  · change (row ..).length ≤ _
    unfold row
    split <;> rw [length_xorW] <;> apply (min_le_left ..).trans
    · exact List.length_take_le ..
    · rw [length_xorW];exact (min_le_left ..).trans (List.length_take_le ..)

theorem all_ok {p : Params} {k ι κ : ℕ} (e : Env p ι κ) {G : Impl PRF.sig}
    (hc : PRFComputes (prfParams k κ ι) G e.F) (t : ℕ) (gs : GateList) (ht : t+gs.length ≤ p.gates)
    (B : ℕ) (hw : (PRF.paramsWord (prfParams k κ ι)).length ≤ B) (hk : κ+2 ≤ B) (hi : ι+3 ≤ B) :
    ∀ q ∈ (groups e (PRF.paramsWord (prfParams k κ ι)) t gs).flatten,
      (HybridRow.machine (G.machine PRF.Alg.eval) k κ ι).run q.1 = PMF.pure (frame q.2) ∧
      q.1.length ≤ 40*B+25 ∧ q.2.length ≤ κ+1 := by
  induction gs generalizing t with
  | nil => simp [groups]
  | cons g gs ih =>
    intro q h
    have ht' : t+(gs.length+1) ≤ p.gates := ht
    rcases List.mem_append.mp h with h|h
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at h
      rcases h with rfl|rfl|rfl|rfl <;> exact one e hc t (by omega) g _ _ B hw hk hi
    · exact ih (t+1) (by omega) q h

def budget (g B : ℕ) := (4*g)*(2*(40*B+25)+1)+(4*B+2)
noncomputable def machine (p : Params) (k κ ι B : ℕ) (M : Machine) :=
  MaskLoop.machine (HybridRow.machine M k κ ι) (HybridFinish.machine (κ+1) p.gates B)
    (budget p.gates B) (4*p.gates)

theorem run_machine {p : Params} {k κ ι : ℕ} (e : Env p ι κ) {G : Impl PRF.sig}
    (hc : PRFComputes (prfParams k κ ι) G e.F) (f : Circuit) (hf : IsCircuit p f) (B : ℕ)
    (hw : (PRF.paramsWord (prfParams k κ ι)).length ≤ B) (hk : κ+2 ≤ B) (hi : ι+3 ≤ B)
    (hC : (encCircuit f).length ≤ B)
    (hX : (encodeTuple ((List.range (p.inputs+1)).map fun w => plain e w (e.v w))).length ≤ B)
    (hT : (encodeTuple (tables ι p.inputs (rOf e.σ.1) (mask e) (plain e) (idl e.v e.j) 0 f.gates)).length ≤ B) :
    let toks := encodeTuple ((List.range (p.inputs+1)).map fun w => plain e w (e.v w))
    let gs := groups e (PRF.paramsWord (prfParams k κ ι)) 0 f.gates
    (machine p k κ ι B (G.machine PRF.Alg.eval)).run
      (encodeTuple (gs.flatten.map Prod.fst) ++ encodeTuple [encCircuit f,toks]) =
      PMF.pure (HandlerSeed.pack (stepView p ι κ e.F f e.v e.j e.h e.σ,true)) := by
  intro toks gs
  let rs := gs.map (List.map Prod.snd)
  have he := all_ok e hc 0 f.gates (by simp [hf.1]) B hw hk hi
  have hcg := count_groups e (PRF.paramsWord (prfParams k κ ι)) 0 f.gates
  have hn : gs.flatten.length = 4*p.gates := hcg.2.trans (by rw [hf.1])
  have hr : rs.length = p.gates := by simp [rs,gs,hcg.1,hf.1]
  have hts : rs.map encodeTuple = _ := table_groups e (PRF.paramsWord (prfParams k κ ι)) 0 f.gates
  have hg : ∀ ws ∈ rs, ws.length = 4 ∧ ∀ w ∈ ws, w.length ≤ κ+1 := by
    intro ws hm
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hm
    refine ⟨(List.length_map ..).trans (group_size _ _ _ _ q hq),?_⟩
    intro w hw
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hw
    exact (he r (List.mem_flatten.mpr ⟨q,hq,hr⟩)).2.2
  have hbudget : MaskLoop.budget gs.flatten ≤ gs.flatten.length*(2*(40*B+25)+1) := by
    unfold MaskLoop.budget
    apply (List.sum_le_length_nsmul _ (2*(40*B+25)+1) ?_).trans (le_of_eq ?_)
    · intro z hz
      obtain ⟨r,hm,rfl⟩ := List.mem_map.mp hz
      have hh := (he r hm).2
      simp only [length_frame];apply max_le <;> omega
    · simp only [List.length_map,nsmul_eq_mul,Nat.cast_id]
  have ha : (encodeTuple [encCircuit f,toks]).length ≤ 4*B+2 := by change toks.length ≤ B at hX; rw [PRFMAC.length_two];omega
  have hl := MaskLoop.run_machine_acc (HybridRow.machine (G.machine PRF.Alg.eval) k κ ι)
    (HybridFinish.machine (κ+1) p.gates B) (budget p.gates B) gs.flatten (encodeTuple [encCircuit f,toks])
    (fun r hr => (he r hr).1) (by rw [hn] at hbudget;exact Nat.add_le_add hbudget ha)
  rw [hn,framed] at hl
  apply hl.trans
  have post := HybridFinish.run_machine (κ+1) B (encCircuit f) toks rs hg hC hX (hts ▸ hT)
  rw [hr] at post
  rw [← stepView_take_masks]
  change (HybridFinish.machine _ _ _).run (encodeTuple [encCircuit f,toks] ++ (rs.map encodeTuple).flatten) =
    PMF.pure (HandlerSeed.pack (encodeTuple [encodeTuple [encCircuit f,encodeTuple (tables ι p.inputs (rOf e.σ.1)
      (mask e) (plain e) (idl e.v e.j) 0 f.gates)],toks],true))
  simpa only [hts] using post

def fieldBound (p : Params) (k κ ι : ℕ) :=
  stepReplyBound p κ + (PRF.paramsWord (prfParams k κ ι)).length + κ + ι + 5

def seedEnv (p : Params) (ι κ : ℕ) (F : List Bool → List Bool → List Bool)
    (j : ℕ) (f : Circuit) (x bank seed : List Bool) : Env p ι κ :=
  let d := OneShotSeed.decode p ι κ seed
  ⟨val f x,j,OneShotLocal.read (HostBatch.points ι p.gates) bank,(d.1,HybridCoins.extendRF d.2),F⟩

def queue {p : Params} {ι κ : ℕ} (e : Env p ι κ) (k : ℕ) (f : Circuit) :=
  let gs := groups e (PRF.paramsWord (prfParams k κ ι)) 0 f.gates
  encodeTuple (gs.flatten.map Prod.fst) ++ encodeTuple [encCircuit f,
    encodeTuple ((List.range (p.inputs+1)).map fun w => plain e w (e.v w))]

/-- A routed successful query has the full seeded-kernel output, using a public
bound independent of the query, host, coins and keys. -/
theorem result_of_queue {p : Params} {k ι κ : ℕ} {F : List Bool → List Bool → List Bool}
    {G : Impl PRF.sig} (hc : PRFComputes (prfParams k κ ι) G F) (j : ℕ) (b : Bool)
    (q bank seed : List Bool) (f : Circuit) (x : List Bool) (hq : OneShotParse.parse p b q = some (f,x)) :
    (machine p k κ ι (fieldBound p k κ ι) (G.machine PRF.Alg.eval)).run
      (queue (seedEnv p ι κ F j f x bank seed) k f) =
      PMF.pure (HandlerSeed.pack (OneShotSeed.result p ι κ F j b false q bank seed)) := by
  let e := seedEnv p ι κ F j f x bank seed
  have hf := (OneShotParse.parse_valid hq).1
  have hh := stepView_length_le p ι κ F f hf e.v j e.h e.σ
  rw [← stepView_take_masks] at hh
  unfold viewW garbledF at hh
  simp only [PRFMAC.length_two] at hh
  change 2*(2*(encCircuit f).length + 2*(encodeTuple (tables ι p.inputs (rOf e.σ.1)
    (mask e) (plain e) (idl e.v e.j) 0 f.gates)).length+2)+2*(encodeTuple
    ((List.range (p.inputs+1)).map fun w => plain e w (e.v w))).length+2 ≤ stepReplyBound p κ at hh
  have h := run_machine e hc f hf (fieldBound p k κ ι) (by unfold fieldBound;omega)
    (by unfold fieldBound;omega) (by unfold fieldBound;omega) (by unfold fieldBound;omega)
    (by unfold fieldBound;omega) (by unfold fieldBound;omega)
  simpa only [queue,e,seedEnv,OneShotSeed.result,Bool.false_eq_true,ite_false,hq] using h

end Foundations.Yao.HybridBatch
