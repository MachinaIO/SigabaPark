import Definitions.Def_Foundations_OAEPPadScript

/-! # Quantitative programming at an adaptive OAEP mask address
For the second guarded OAEP call the address is the tag followed by the
masked data block. Its projection is uniform even though the same raw
reply is retained in the previous table entry. Distinct port tags make
that new entry irrelevant to the conflict test. -/
namespace Foundations.OAEPMaskRisk
open SigabaNeo Cslib Cslib.Probability Cslib.Interactive ROM OAEPMaskingROM
open scoped ENNReal

private theorem missing (st : ROM.State) (k : Word) (h : k∉st.table.map Prod.fst) :
    st.table.lookup k=none := by
  generalize st.table=xs at h ⊢
  induction xs with
  | nil => rfl
  | cons kv xs ih =>
    simp only [List.map_cons,List.mem_cons,not_or] at h
    rw [List.lookup_cons,beq_false_of_ne h.1];exact ih h.2

theorem address {α β : Type} (μ : PMF α) (w : ℕ) (project : α → Word)
    (uniform : μ.map project=uniformWord w) (st : ROM.State) (tag : Bool)
    (f g : α → PMF β) (agree : ∀ a∈μ.support,st.table.lookup (tag::project a)=none → f a=g a) :
    CloseTo (μ.bind f) (μ.bind g) ((st.table.length:ℝ≥0∞)*(1/2^w)) := by
  let keys := (st.table.map (fun kv => kv.1.tail)).toFinset
  apply (CloseTo.bind_of_eq_on μ f g (project ⁻¹' (keys : Set Word)) ?_).mono
  · rw [←PMF.toOuterMeasure_map_apply,uniform]
    apply (BitString.toOuterMeasure_uniformList_finset_le ..).trans
    have hcard : keys.card≤st.table.length :=
      (List.toFinset_card_le _).trans_eq (List.length_map ..)
    gcongr
  · intro a ha fresh
    apply agree a ha (missing _ _ ?_)
    intro mem
    obtain ⟨kv,hkv,eq⟩ := List.mem_map.mp mem
    exact fresh (List.mem_toFinset.mpr (List.mem_map.mpr ⟨kv,hkv,by simp [eq]⟩))

def put (tag : Bool) (key raw : Word) (st : ROM.State) :=
  program (record false st (tag::key)) (tag::key) raw

noncomputable def write (p : ROM.Params) (tag : Bool) (n : ℕ) (key : Word) (st : ROM.State) :=
  (uniformWord p.outLen).map fun raw => (raw.take n,put tag key raw st)

theorem fresh_eq (p : ROM.Params) (tag : Bool) (n : ℕ) (key : Word) (st : ROM.State)
    (cap : (tag::key).length≤p.maxInput) (miss : st.table.lookup (tag::key)=none) :
    call p tag n key st=write p tag n key st := by
  unfold call code write put
  rw [hash_fresh _ _ _ _ cap miss,PMF.map_comp];rfl

noncomputable def tail {α : Type} (force : Bool) (h z : ℕ) (r d : Word)
    (next : Pair × ROM.State → PMF α) (a : Word × ROM.State) :=
  let v := OTP.xorWord d a.1
  let p := params h z
  let kernel := if force then write p true h v a.2 else call p true h v a.2
  kernel.bind fun b => next ((OTP.xorWord r b.1,v),b.2)

theorem tail_risk {α : Type} (h z : ℕ) (r d : Word) (st : ROM.State) (hd : d.length=z)
    (next : Pair × ROM.State → PMF α) :
    CloseTo ((write (params h z) false z r st).bind (tail false h z r d next))
      ((write (params h z) false z r st).bind (tail true h z r d next))
      ((st.table.length:ℝ≥0∞)*(1/2^z)) := by
  let p := params h z
  let project := fun raw : Word => OTP.xorWord d (raw.take z)
  have uniform : (uniformWord p.outLen).map project=uniformWord z := by
    have cut : (uniformWord p.outLen).map (List.take z)=uniformWord z :=
      BitString.uniformList_take (le_max_right ..)
    rw [←OAEPFreshChallenge.shift z d hd,←cut,PMF.map_comp];rfl
  simp only [write,PMF.bind_map]
  apply address _ z project uniform st true
  intro raw _ miss
  let v := project raw
  have fresh : (put false r raw st).table.lookup (true::v)=none := by
    simpa [put,program,record,List.lookup,v] using miss
  have cap : (true::v).length≤p.maxInput := by simp [v,project,hd,p,params]
  simp [tail,Function.comp_def,fresh_eq p true h v _ cap fresh,v,project,p]

theorem adaptive {α : Type} (h z : ℕ) (d : Word) (st : ROM.State) (hd : d.length=z)
    (next : Pair × ROM.State → PMF α) :
    CloseTo ((uniformWord h).bind fun r => (pad h z r d st).bind next)
      ((uniformWord h).bind fun r =>
        (write (params h z) false z r st).bind (tail true h z r d next))
      ((st.table.length:ℝ≥0∞)*(1/2^h)+(st.table.length:ℝ≥0∞)*(1/2^z)) := by
  let mid := fun r => (write (params h z) false z r st).bind (tail false h z r d next)
  apply CloseTo.trans (ν := (uniformWord h).bind mid)
  · apply address _ h id (PMF.map_id _) st false
    intro r hr miss
    have hl := BitString.length_of_mem_support_uniformList hr
    have cap : (false::r).length≤(params h z).maxInput := by simp [params,hl]
    change (((call _ false z r st).bind fun a => (call _ true h (OTP.xorWord d a.1) a.2).bind
      fun b => PMF.pure ((OTP.xorWord r b.1,OTP.xorWord d a.1),b.2)).bind next)=_
    simp [fresh_eq _ false z r st cap miss,PMF.bind_bind,mid];rfl
  · apply CloseTo.bind_right
    intro r _;exact tail_risk _ _ _ _ _ hd next

end Foundations.OAEPMaskRisk
