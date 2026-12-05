import Definitions.Def_Foundations_SAEPFreshChallenge
/-! # Marginal OAEP+ challenge law
The three mask inputs have different prefixes in the committed oracle.
For a fixed message and fixed seed, the two left components and the
right component jointly form a uniform padded word. -/
namespace Foundations.OAEPPlusFreshChallenge
open SigabaNeo Cslib ROM OAEPPlusROM
def put (a b : Bool) (x y : Word) (s : ROM.State) :=
  program (record false s (a::b::x)) (a::b::x) y
theorem assign (w : Widths) (a b : Bool) (n : ℕ) (x : Word) (s : ROM.State)
    (ok : (a::b::x).length≤(params w).maxInput) (miss : s.table.lookup (a::b::x)=none) :
    call w a b n x s=(uniformWord (params w).outLen).map fun raw => (raw.take n,put a b x raw s) := by
  unfold call OAEPMaskingROM.call OAEPMaskingROM.code
  rw [hash_fresh _ _ _ _ ok miss,PMF.map_comp];rfl

theorem pad (w : Widths) (m r : Word) (hm : m.length=w.msg) (hr : r.length=w.seed) :
    (OAEPPlusROM.pad w m r empty).map Prod.fst = uniformWord (w.msg+w.tag+w.seed) := by
  let p := params w
  let raw := uniformWord p.outLen
  have one := assign w false false w.msg r empty (by simp [params,hr] <;> omega) rfl
  have two (g : Word) := assign w false true w.tag (r++m) (put false false r g empty)
    (by simp [params,hr,hm] <;> omega) (by simp [put,program,record,empty,List.lookup])
  have three (g t : Word) (_ht : t.length=p.outLen) :=
    assign w true false w.seed (OTP.xorWord m (g.take w.msg)++t.take w.tag)
      (put false true (r++m) t (put false false r g empty))
      (by simp [params,hm] <;> omega) (by simp [put,program,record,empty,List.lookup])
  have shift (n : ℕ) (x : Word) (hn : n≤p.outLen) (hx : x.length=n) :
      raw.map (fun y => OTP.xorWord x (y.take n))=uniformWord n := by
    have proj : raw.map (List.take n)=uniformWord n := BitString.uniformList_take hn
    rw [← OAEPFreshChallenge.shift n x hx,←proj,PMF.map_comp];rfl
  let tree := fun g t h : Word => (OTP.xorWord m (g.take w.msg)++t.take w.tag)++OTP.xorWord r (h.take w.seed)
  have form : (OAEPPlusROM.pad w m r empty).map Prod.fst =
      raw.bind fun g => raw.bind fun t => raw.map (tree g t) := by
    change (((call w false false w.msg r empty).bind fun a =>
      (call w false true w.tag (r++m) a.2).bind fun b =>
      (call w true false w.seed (OTP.xorWord m a.1++b.1) b.2).bind fun c =>
      PMF.pure ((OTP.xorWord m a.1++b.1)++OTP.xorWord r c.1,c.2)).map Prod.fst)=_
    rw [one,PMF.bind_map,PMF.map_bind]
    apply Probability.PMF.bind_congr_on_support
    intro g _
    simp only [Function.comp_apply,two,PMF.bind_map,PMF.map_bind]
    apply Probability.PMF.bind_congr_on_support
    intro t ht
    simp only [Function.comp_apply,three g t (BitString.length_of_mem_support_uniformList ht),
      PMF.map,Function.comp_def,PMF.bind_bind,PMF.pure_bind,tree]
    rfl
  rw [form]
  have g := shift w.msg m (by simp [p,params] <;> omega) hm
  have t : raw.map (List.take w.tag)=uniformWord w.tag := BitString.uniformList_take (by simp [p,params] <;> omega)
  have h := shift w.seed r (by simp [p,params] <;> omega) hr
  change _=BitString.uniformList ((w.msg+w.tag)+w.seed)
  rw [BitString.uniformList_add,BitString.uniformList_add w.msg w.tag,PMF.bind_bind]
  change _=(uniformWord w.msg).bind fun x => ((uniformWord w.tag).map (x++·)).bind
    fun y => (uniformWord w.seed).map (y++·)
  rw [←g,←t,←h]
  simp [PMF.bind_map,Function.comp_def,PMF.map_comp,tree]

end Foundations.OAEPPlusFreshChallenge
