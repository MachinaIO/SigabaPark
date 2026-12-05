import Definitions.Def_Foundations_Impl_GenericThresholdSig_SecurityTrace

/-! # Extract a fresh ordinary forgery from a successful threshold forgery -/
namespace Foundations.GenericThresholdSig.SecurityTrace
open SigabaNeo SigabaNeo.Tape.Prog Turing
open Threshold (IsIndexSet share)

def rows (n t B : ℕ) (w : Word) : List (ℕ × Word) :=
  ((ShareTape.parts n t (VerifyTape.iw w)).map List.length).zip (VerifyTape.shares t B w)
def extract (n t B j : ℕ) (w : Word) : Option Word :=
  ((rows n t B w).find? (fun kv => kv.1 == j)).map Prod.snd

theorem rows_valid (n t B : ℕ) (J : Finset ℕ) (ws : List Word) (hj : IsIndexSet n t J)
    (hl : ws.length=t) (hb : ∀ x ∈ ws, x.length ≤ B) :
    rows n t B (signature J ws) = (J.sort (· ≤ ·)).zip ws := by
  let js := J.sort (· ≤ ·)
  have hn : (js.map unary).length=t := by simp [js,hj.2]
  have h := ShareTape.parts_valid n (js.map unary) (by
    intro x hx; obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hx
    simpa [unary] using (Finset.mem_Icc.mp (hj.1 (show i ∈ J by simpa [js] using hi))).2)
  rw [hn] at h
  have ei : VerifyTape.iw (signature J ws) = encFinset J := by simp [VerifyTape.iw,signature,encodeTuple_cons]
  have ev : VerifyTape.vw (signature J ws) = encodeTuple ws := by simp [VerifyTape.vw,signature,encodeTuple_cons]
  rw [rows,VerifyTape.shares,ei,ev]
  change ((ShareTape.parts n t (encodeTuple (js.map unary))).map List.length).zip (ShareTape.parts B t (encodeTuple ws)) = _
  rw [h,← hl,ShareTape.parts_valid _ _ hb]
  simp [List.map_map,Function.comp_def,unary,js]

theorem honest_extract (p : ThresholdSig.Params) (b : Signature.Params) (S : Impl Signature.sig)
    (B : ℕ) (pk m w : Word) (L : Finset ℕ) (hL : IsIndexSet p.n (p.t-1) L)
    (hw : valid b S p.n p.t B pk m w) :
    ∃ j ∈ Finset.Icc 1 p.n, j ∉ L ∧ ∃ v, extract p.n p.t B j w = some v ∧ ok b S (share p.n pk j) m v := by
  classical
  obtain ⟨J,ws,hJ,hl,hb,rfl,hbad⟩ := hw
  have hns : ¬ J ⊆ L := by
    intro hs; have h := Finset.card_le_card hs; rw [hJ.2,hL.2] at h; have := p.t_pos; omega
  obtain ⟨j,hj,hn⟩ := Finset.not_subset.mp hns
  let zs := (J.sort (· ≤ ·)).zip ws
  have hz : ∃ z ∈ zs, z.1=j := by
    have hm : j ∈ J.sort (· ≤ ·) := by simpa using hj
    obtain ⟨i,hi,he⟩ := List.getElem_of_mem hm
    have hi' : i < ws.length := by simpa [hl,← hJ.2] using hi
    have hs : i < zs.length := by simp only [zs,List.length_zip,lt_min_iff];exact ⟨hi,hi'⟩
    exact ⟨zs[i],List.getElem_mem _,by simpa [zs,List.getElem_zip] using he⟩
  let f := fun z : ℕ × Word => z.1 == j
  cases hf : zs.find? f with
  | none =>
    have hnone := List.find?_eq_none.mp hf
    obtain ⟨z,hz,he⟩ := hz
    exact False.elim (hnone z hz (by simp [f,he]))
  | some z =>
    have hp : z.1 = j := by simpa [f] using List.find?_some hf
    have hz := List.mem_of_find?_eq_some hf
    refine ⟨j,hJ.1 hj,hn,z.2,?_,?_⟩
    · rw [extract,rows_valid _ _ _ _ _ hJ hl hb];change (zs.find? f).map Prod.snd = _;rw [hf];rfl
    · by_contra h
      have mbr : j ∈ bad b S p.n pk m J ws := Finset.mem_image.mpr ⟨z,List.mem_toFinset.mpr
        (List.mem_filter.mpr ⟨hz,by simpa [hp] using h⟩),hp⟩
      simp [hbad] at mbr

abbrev Observed := ThresholdSig.Outcome × St
def good (p : ThresholdSig.Params) (b : Signature.Params) (S : Impl Signature.sig) (B j : ℕ)
    (r : Observed) : Prop :=
  ∃ K m w v, r.2.1.keys=some K ∧ r.1.1=some (m,w) ∧ m ∉ r.1.2.1 ∧ ThresholdSig.IsMsg p m ∧
    j ∉ r.2.2 ∧ extract p.n p.t B j w = some v ∧ ok b S (share p.n K.1 j) m v

theorem good_base_win (p : ThresholdSig.Params) (b : Signature.Params) (S : Impl Signature.sig)
    (B j : ℕ) (r : Observed) (hmsg : b.msgLens=p.msgLens) (h : good p b S B j r)
    (log : List (Word × Word)) (hl : log.map Prod.fst = r.1.2.1) :
    ∃ K m w v, r.2.1.keys=some K ∧ r.1.1=some (m,w) ∧ j ∉ r.2.2 ∧ extract p.n p.t B j w = some v ∧
      ∀ a ∈ (Signature.verify b S (share p.n K.1 j) m v).support, Signature.Wins b (some (m,v),log,a) := by
  obtain ⟨K,m,w,v,hk,hw,hfresh,hm,hj,he,hv⟩ := h
  refine ⟨K,m,w,v,hk,hw,hj,he,fun a ha => ⟨?_,hv a ha,hl ▸ hfresh⟩⟩
  simpa [Signature.IsMsg,ThresholdSig.IsMsg,hmsg] using hm

theorem win_has_index (p : ThresholdSig.Params) (b : Signature.Params) (S : Impl Signature.sig)
    (I : Impl ThresholdSig.sig) (B : ℕ) (law : Laws p b S I B) (A : Machine 2) (r : Observed)
    (hr : r ∈ (experiment p I A).support) (hw : ThresholdSig.Wins p r.1) :
    ∃ j ∈ Finset.Icc 1 p.n, good p b S B j r := by
  classical
  obtain ⟨⟨out,s⟩,hs,h⟩ := (PMF.mem_support_bind_iff ..).mp hr
  obtain ⟨o,ho,rfl⟩ := (PMF.mem_support_map_iff ..).mp h
  have inv := reachable_run p I A (out,s) hs
  unfold finish at ho
  split at ho
  · next K m w hk _ =>
      obtain ⟨a,ha,rfl⟩ := (PMF.mem_support_map_iff ..).mp ho
      obtain ⟨hm,ha',hf⟩ := hw
      change a = [true] at ha'; subst a
      have hK := inv K hk
      rw [law.verify _ hK.1 _ _ hm] at ha
      have hv : valid b S p.n p.t B K.1 m w := by simpa using ha
      obtain ⟨j,hj,hn,v,he,hv'⟩ := honest_extract p b S B _ _ _ _ hK.2 hv
      exact ⟨j,hj,K,m,w,v,hk,rfl,hf,hm,hn,he,hv'⟩
  · obtain rfl := (PMF.mem_support_pure_iff ..).mp ho
    exact False.elim hw

end Foundations.GenericThresholdSig.SecurityTrace
