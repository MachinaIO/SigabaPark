import Definitions.Def_Foundations_Cascade_PacketKernels

/-! # Updating a lazy random node during packet resumption

The machine scans a child cache, samples one word and appends an entry on a
miss. A hit returns the cached word, zero-extended to the key width, and the
original table. The sample on a hit is discarded.
-/
namespace Foundations.Cascade.ChildPacket
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib Turing GlueP GGMHM GGM
open Yao.PrepWriter PacketRoute CacheLookup RedLookup LazyChildren

abbrev Word := List Bool

def zeros (k : ℕ) : List Bool := List.replicate k false
def pad (k : ℕ) (v : Word) := (v ++ zeros k).take k

theorem pad_eq (k : ℕ) (v : Word) : pad k v=PRF.funWord (PRF.wordFun k v) := by
  apply List.ext_getElem
  · simp [pad,zeros,PRF.funWord]
  · intro i h h'
    have hi : i<k := by simpa [PRF.funWord] using h'
    by_cases hv : i<v.length
    · simp [pad,PRF.funWord,PRF.wordFun,List.getElem?_eq_getElem hv,List.getElem_append_left hv]
    · simp [pad,zeros,PRF.funWord,PRF.wordFun,show v[i]?=none from List.getElem?_eq_none (Nat.le_of_not_gt hv),
        List.getElem_append_right (Nat.le_of_not_gt hv)]

def output (N : ℕ) : Writer :=
  let x := field N 10
  let c := field N 24
  let r := field N 38
  let record := tuple [x,lit [false],r]
  blank 18 (tuple [r,cat c (framed record)]) (tuple [field N 25,c])

def prog (k B t N : ℕ) : Prog 42 :=
  .prim (.copy 24 12) ⨾ scanL B t ⨾ NumberKit.emitW 20 (zeros k) ⨾ mvL 25 20 k ⨾ (output N).code 0

def rendered (z : Word × Cell) := encodeTuple [z.1,(payload z.2).2]

def sample (k : ℕ) (x : Word) (c : GGM.Table) (r : Word) : Word × Cell :=
  match GGM.look c x with
  | some v => (pad k v,Sum.inl c)
  | none => (r,Sum.inl (c++[(x,r)]))

theorem sample_eq (p : PRF.Params) (F : Word → Word → Word) (V : Word → Word)
    (x : Word) (c : GGM.Table) :
    (uniformWord p.keyLen).map (sample p.keyLen x c) = LazyChildren.read p F V x (.inl c) := by
  change (uniformWord _).map (fun r => sample _ _ _ r)=_
  cases hl : GGM.look c x <;> simp [sample,LazyChildren.read,hl,pad_eq]
  exact PMF.map_const ..

theorem run_prog (k B t N : ℕ) (x r : Word) (c : GGM.Table)
    (ht : c.length≤t) (he : ∀ e∈children c,EntOK B e)
    (hx : x.length≤N) (hk : k≤N) (hr : r.length=k) (hc : (tableWord (children c)).length≤N) :
    run (prog k B t N) (Function.update (ld [10,12] [x,tableWord (children c)]) 38 r) 41 =
      rendered (sample k x c r) := by
  let s := Function.update (ld ([10,12] : List (Fin 42)) [x,tableWord (children c)]) (38 : Fin 42) r
  let u := Prim.apply (.copy (24 : Fin 42) 12) s
  let v := scanEff u (children c)
  have H (j : Fin 42) (h : j≠12 ∧ j≠18 ∧ j≠19 ∧ j≠20 ∧ j≠21 ∧ j≠22 ∧ j≠23) : v j=u j :=
    scanEff_other _ _ _ h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2.1 h.2.2.2.2.2.1 h.2.2.2.2.2.2
  have h10 : v 10=x := (H 10 (by decide)).trans rfl
  have h24 : v 24=tableWord (children c) := (H 24 (by decide)).trans rfl
  have h25 : v 25=[] := (H 25 (by decide)).trans rfl
  have h38 : v 38=r := (H 38 (by decide)).trans rfl
  have h40 : v 40=[] := (H 40 (by decide)).trans rfl
  have h41 : v 41=[] := (H 41 (by decide)).trans rfl
  have hl : lookV (children c) (u 10)=(GGM.look c x).map (false,·) := by
    change lookV (children c) x=_
    simp [GGM.look,lookV,children,List.find?_map,Function.comp_def,Option.map_map]
  have hh := scanEff_lookup (children c) u (by rfl)
  rw [hl] at hh
  change (v 18,v 19,v 20)=_ at hh
  change run (prog k B t N) s 41=_
  rw [prog,run_seq,run_prim,run_seq,run_scanL B t (children c) u (by simpa [children] using ht)
    rfl rfl rfl rfl rfl rfl rfl he,run_seq,NumberKit.run_emitW,run_seq,run_mvL (by decide)]
  change run ((output N).code 0) (Function.update (Function.update (Function.update v 20 (v 20++zeros k)) 25
      (v 25++((v 20++zeros k).take k))) 20 ((v 20++zeros k).drop k)) 41=_
  rw [(output N).run_code _ _ (by simp [h40]),Yao.QueryBytes.enc_zero]
  have hr' : r.length≤N := hr ▸ hk
  cases h : GGM.look c x with
  | none =>
    rw [h] at hh
    change (v 18,v 19,v 20)=([],[],[]) at hh
    simp only [Prod.mk.injEq] at hh
    have hhC : (encodeTuple (List.map (encE ∘ fun e : Word × Word => (e.1,false,e.2)) c)).length≤N := by simpa [tableWord,children] using hc
    simp (config:={decide:=true}) [List.take_of_length_le hhC,output,blank,value_tuple,field,slice,env,port,put,h41,hh.1,h38,h10,h24,
      List.take_of_length_le hr',List.take_of_length_le hx,List.take_of_length_le hc,cat,framed,lit,
      rendered,sample,h,payload,children,tableWord,encE,encodeTuple_append',encodeTuple_single]
  | some y =>
    rw [h] at hh
    change (v 18,v 19,v 20)=([true],[false],y) at hh
    simp only [Prod.mk.injEq] at hh
    have hp : (pad k y).length≤N := (List.length_take_le k _).trans hk
    simp (config:={decide:=true}) [output,blank,value_tuple,field,slice,env,port,put,h41,hh.1,hh.2.2,h24,h25,
      show List.take N (List.take k (y++zeros k))=pad k y from List.take_of_length_le hp,List.take_of_length_le hc,rendered,sample,h,payload]

theorem shape (k B t N : ℕ) : (prog k B t N).LoopFree ∧ (prog k B t N).CoinFree := by
  refine ⟨⟨trivial,lf_scanL ..,DHM.lf_emitW ..,lf_mvL ..,(output _).lf _⟩,?_⟩
  have a := cf_scanL B t
  have b := NumberKit.coinFree_emitW (20 : Fin 42) (zeros k)
  have c := cf_mvL (25 : Fin 42) 20 k
  have d := (output N).cf 0
  simp_all [prog,CoinFree,coinFreeB]

noncomputable def machine (k B t N : ℕ) := parseCM [10,12] k (prog k B t N) (N+1) N

theorem run_machine (p : PRF.Params) (B t N : ℕ) (x : Word) (c : GGM.Table)
    (ht : c.length≤t) (he : ∀ e∈children c,EntOK B e)
    (hk : p.keyLen≤N) (hi : (encodeTuple [x,tableWord (children c)]).length≤N) :
    (machine p.keyLen B t N).run (encodeTuple [x,tableWord (children c)]) =
      (LazyChildren.read p (fun _ _ => []) (fun _ => []) x (.inl c)).map rendered := by
  have hn := hi
  rw [PRFMAC.length_two] at hn
  rw [machine,run_parseCM _ (by unfold Reserved;decide) _ _ (shape ..).1 (shape ..).2 _ _ _ rfl
    (by simp only [List.mem_cons,List.not_mem_nil,or_false];rintro v (rfl|rfl) <;> omega) hi,← sample_eq,PMF.map_comp]
  apply Probability.PMF.map_congr_on_support
  intro r hr
  exact run_prog _ _ _ _ x r c ht he (by omega) hk (BitString.length_of_mem_support_uniformList hr) (by omega)

theorem cost_machine (k B t N : ℕ) : (machine k B t N).cost ≤ KM*
    (N+2*(8*(N+1)+2)+3*k+(t*(32*B+25)+3*k+2*(output N).bound+7)+3)^2 := by
  apply (cost_parseCM_le _ _ (shape ..).1 _ _).trans
  apply Nat.mul_le_mul_left
  apply Nat.pow_le_pow_left
  have hh := (output N).count 0
  simp [prog,pcount,pcount_scanL,DHM.pcount_emitW,zeros,pcount_mvL] at *
  omega

end Foundations.Cascade.ChildPacket
