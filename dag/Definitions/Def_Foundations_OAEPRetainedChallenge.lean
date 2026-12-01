import Definitions.Def_Foundations_OAEPChallengeReadHit

/-! Guarded OAEP and OAEP+ challenge comparisons with a message-independent
ideal experiment. The right mask stays programmed. Only reads of the hidden
seed mask or checksum can distinguish the remaining continuation. -/
namespace Foundations.OAEPRetainedChallenge
open SigabaNeo Cslib Cslib.Probability Cslib.Interactive ROM OAEPJournalInterpreter OAEPChallengeReadHit
open scoped ENNReal
abbrev Sample := Word × Word × Word

noncomputable def draws (p : ROM.Params) (h : ℕ) {γ : Type} (μ : PMF γ) : PMF (Word × γ × Word) :=
  (uniformWord h).bind fun r => μ.bind fun a => (uniformWord p.outLen).map fun b => (r,a,b)

theorem push {γ : Type} (p : ROM.Params) (h : ℕ) (μ : PMF γ) (f : γ → Word) :
    (draws p h μ).map (fun c => (c.1,f c.2.1,c.2.2))=draws p h (μ.map f) := by
  simp [draws,PMF.map_bind,PMF.map_comp,PMF.bind_map,Function.comp_def]

def keep (plus : Bool) (s : ROM.State) (c : Sample) :=
  OAEPMaskRisk.put true (if plus then false::c.2.1 else c.2.1) c.2.2 s
def word (plus : Bool) (h z : ℕ) (c : Sample) :=
  let t := OTP.xorWord c.1 (c.2.2.take h)
  if plus then c.2.1++t else OAEPData.word h z (t,c.2.1)

noncomputable def ideal {α : Type} (plus : Bool) (p : ROM.Params) (h z : ℕ)
    (s : ROM.State) (next : Word → Script α) :=
  (draws p h (uniformWord z)).bind fun c =>
    (lazyRun p (next (word plus h z c)) (keep plus s c)).map Prod.fst

noncomputable def risk {α : Type} (plus : Bool) (p : ROM.Params) (h z : ℕ)
    (s : ROM.State) (next : Word → Script α) (targets : Word → Set Word) :=
  ∑' c,draws p h (uniformWord z) c *
    (ProbOracleComp.runWith (handler p (keep plus s c)) (next (word plus h z c)) empty).toOuterMeasure
      {v | hit (targets c.1) v.2}

private theorem remove {α γ : Type} (plus : Bool) (p : ROM.Params) (h z : ℕ) (μ : PMF γ)
    (f : γ → Word) (law : μ.map f=uniformWord z) (s : ROM.State) (next : Word → Script α)
    (plant : Word × γ × Word → ROM.State) (targets : Word → Set Word)
    (same : ∀ c x,x∉targets c.1 → (keep plus s (c.1,f c.2.1,c.2.2)).table.lookup x=(plant c).table.lookup x) :
    let π := fun c : Word × γ × Word => (c.1,f c.2.1,c.2.2)
    CloseTo ((draws p h μ).bind fun c => (lazyRun p (next (word plus h z (π c))) (plant c)).map Prod.fst)
      (ideal plus p h z s next) (risk plus p h z s next targets) := by
  intro π
  have eq : (draws p h μ).map π=draws p h (uniformWord z) := (push p h μ f).trans (by rw [law])
  rw [ideal,risk,←eq,PMF.bind_map,Probability.PMF.tsum_map_mul]
  apply CloseTo.bind_right_tsum;intro c _
  exact events p _ _ _ (same c) _

theorem guarded {α : Type} (h z : ℕ) (d : Word) (hd : d.length=z) (s : ROM.State)
    (next : Word → Script α) :
    let p := OAEPMaskingROM.params h z
    let real := (uniformWord h).bind fun r => (OAEPMaskingROM.pad h z r d s).bind
      fun a => (lazyRun p (next (OAEPData.word h z a.1)) a.2).map Prod.fst
    CloseTo real (ideal false p h z s next) ((s.table.length*(1/2^h:ℝ≥0∞)+s.table.length*(1/2^z:ℝ≥0∞))+
      risk false p h z s next (fun r => {false::r})) := by
  intro p real
  let f := fun g : Word => OTP.xorWord d (g.take z)
  let raw := uniformWord p.outLen
  have proj : raw.map (List.take z)=uniformWord z := BitString.uniformList_take (le_max_right ..)
  have uniform : raw.map f=uniformWord z := by
    rw [←OAEPFreshChallenge.shift z d hd,←proj,PMF.map_comp];rfl
  let planted := fun c : Sample => OAEPMaskRisk.put true (f c.2.1) c.2.2
    (OAEPMaskRisk.put false c.1 c.2.1 s)
  let observe := fun a : OAEPMaskingROM.Pair × ROM.State =>
    (lazyRun p (next (OAEPData.word h z a.1)) a.2).map Prod.fst
  apply (OAEPMaskRisk.adaptive h z d s hd observe).trans
  have cmp := remove false p h z raw f uniform s next planted (fun r => {false::r}) (by
    intro c x hx
    change x≠false::c.1 at hx
    simp [keep,planted,OAEPMaskRisk.put,record,program,List.lookup,beq_eq_false_iff_ne.mpr hx])
  simpa [draws,raw,OAEPMaskRisk.write,OAEPMaskRisk.tail,PMF.bind_map,PMF.bind_bind,
    Function.comp_def,word,planted,f,observe,p] using cmp

theorem plus {α : Type} (w : OAEPPlusROM.Widths) (m : Word) (hm : m.length=w.msg) (s : ROM.State)
    (next : Word → Script α) :
    let p := OAEPPlusROM.params w
    let n := w.msg+w.tag
    let real := (uniformWord w.seed).bind fun r => (OAEPPlusROM.pad w m r s).bind
      fun a => (lazyRun p (next a.1) a.2).map Prod.fst
    CloseTo real (ideal true p w.seed n s next) ((s.table.length*(1/2^w.seed:ℝ≥0∞)+s.table.length*(1/2^n:ℝ≥0∞))+
      risk true p w.seed n s next (fun r => {false::false::r,false::true::(r++m)})) := by
  intro p n real
  let f := OAEPPlusMaskRisk.left w m
  let planted := fun c : Word × (Word × Word) × Word => OAEPMaskRisk.put true (false::f c.2.1) c.2.2
    (OAEPPlusFreshChallenge.put false true (c.1++m) c.2.1.2
      (OAEPPlusFreshChallenge.put false false c.1 c.2.1.1 s))
  let observe := fun a : Word × ROM.State => (lazyRun p (next a.1) a.2).map Prod.fst
  apply (OAEPPlusMaskRisk.adaptive w m s hm observe).trans
  have cmp := remove true p w.seed n (OAEPPlusMaskRisk.coins w) f (OAEPPlusMaskRisk.left_uniform w m hm)
    s next planted (fun r => {false::false::r,false::true::(r++m)}) (by
      intro c x hx
      simp only [Set.mem_insert_iff,Set.mem_singleton_iff,not_or] at hx
      simp [keep,planted,OAEPMaskRisk.put,OAEPPlusFreshChallenge.put,record,program,List.lookup,
        beq_eq_false_iff_ne.mpr hx.1,beq_eq_false_iff_ne.mpr hx.2])
  change CloseTo ((uniformWord w.seed).bind fun r => (OAEPPlusMaskRisk.coins w).bind fun gt =>
    OAEPPlusMaskRisk.rest true w m r s observe gt) _ _
  simpa [draws,OAEPPlusMaskRisk.rest,OAEPMaskRisk.write,PMF.bind_map,PMF.bind_bind,
    Function.comp_def,word,planted,f,observe,p,n] using cmp
end Foundations.OAEPRetainedChallenge
