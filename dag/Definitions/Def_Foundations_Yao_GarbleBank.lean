import Definitions.Def_Foundations_Yao_GarblePack

/-! Convert the garbler's fair-coin stream into the framed wire-pair bank.
The stream begins with all permutation bits, followed by two keys per wire. -/

namespace Foundations.Yao.GarbleBank

open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib Turing MultiTapeTM
open Foundations.GlueP Foundations.ElGamalM GGMHM Garbling

abbrev Record := Bool × List Bool × List Bool

def records {p : Params} {κ : ℕ} (ρ : Rand p κ) : List Record :=
  List.ofFn fun i : Fin (nW p) => (ρ.1 i,List.ofFn (ρ.2 i false),List.ofFn (ρ.2 i true))

def bits (rs : List Record) := rs.map Prod.fst
def keys (rs : List Record) := rs.flatMap fun r => r.2.1 ++ r.2.2
def pair (r : Record) := encodeTuple [r.1 :: r.2.1,(!r.1) :: r.2.2]

theorem records_good {p : Params} {κ : ℕ} (ρ : Rand p κ) : ∀ r ∈ records ρ,
    r.2.1.length = κ ∧ r.2.2.length = κ := by
  intro r h
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp h
  simp

theorem map_records {p : Params} {κ : ℕ} (ρ : Rand p κ) :
    (records ρ).map pair = GarblePack.pairBank ρ := by
  apply List.ext_getElem
  · simp [records,GarblePack.pairBank]
  · intro i h₁ h₂
    have hi : i < nW p := by simpa [records] using h₁
    simp [records,GarblePack.pairBank,pair,pairW,tokOf,rOf,kOf,hi]

theorem coin_layout {p : Params} {κ : ℕ} (f : Fin (coinCount p κ) → Bool) :
    List.ofFn f = bits (records (coinEquiv p κ f)) ++ keys (records (coinEquiv p κ f)) := by
  rw [show List.ofFn f = _ from @List.ofFn_add _ (nW p) (nW p*(κ+κ)) f]
  congr 1
  · simp only [bits,records,List.map_ofFn]; rfl
  · rw [List.ofFn_mul]
    unfold keys records
    rw [List.flatMap_def,List.map_ofFn]
    congr 1
    apply congrArg List.ofFn
    funext i
    rw [List.ofFn_add]
    congr 1 <;> apply congrArg List.ofFn <;> funext j <;>
      change f _ = f _ <;> congr 1 <;> apply Fin.ext <;> dsimp [finProdFinEquiv] <;> ring

theorem seed_layout (p : Params) (κ : ℕ) (seed : List Bool) (hs : seed.length = coinCount p κ) :
    seed = bits (records (readCoins p κ seed)) ++ keys (records (readCoins p κ seed)) := by
  have hf : PRF.funWord (PRF.wordFun (coinCount p κ) seed) = seed := by
    rw [← hs,PRF.funWord_wordFun]
  exact hf.symm.trans (coin_layout _)

def startBits : Prog 42 := .ifBit 2
  (.prim (.snoc 4 true) ⨾ .prim (.snoc 5 false))
  (.prim (.snoc 4 false) ⨾ .prim (.snoc 5 true))

def one (κ : ℕ) : Prog 42 := startBits ⨾ .prim (.tail 2) ⨾ mvL 4 3 κ ⨾ mvL 5 3 κ ⨾
  frmL 6 (κ+1) [4,5] ⨾ frmN 8 6 (Select.pairLen (κ+1))

theorem run_one (κ : ℕ) (r : Record) (bs ks : List Bool) (s : Store 42)
    (ha : r.2.1.length = κ) (hb : r.2.2.length = κ)
    (h₂ : s 2 = r.1 :: bs) (h₃ : s 3 = r.2.1 ++ r.2.2 ++ ks) (h4 : s 4 = []) (h5 : s 5 = []) (h6 : s 6 = []) :
    run (one κ) s = Function.update (Function.update (Function.update s 2 bs) 3 ks)
      8 (s 8 ++ frame (pair r)) := by
  let t := Function.update (Function.update s (4 : Fin 42) [r.1]) 5 [!r.1]
  have hs : run startBits s = t := by cases h : r.1 <;> simp [startBits,run_ifBit,h₂,h,run_seq,run_prim,Prim.apply,t,h4,h5]
  let u := Function.update t (2 : Fin 42) bs
  let v := Function.update (Function.update u (4 : Fin 42) (r.1::r.2.1)) 3 (r.2.2++ks)
  let w := Function.update (Function.update v (5 : Fin 42) ((!r.1)::r.2.2)) 3 ks
  have ht : Prim.apply (.tail 2) t = u := by simp [Prim.apply,t,u,h₂]
  have hm : run (mvL 4 3 κ) u = v := by
    rw [run_mvL (by decide)]; simp [v,u,t,h₃,List.append_assoc,← ha]
  have hm' : run (mvL 5 3 κ) v = w := by
    rw [run_mvL (by decide)]; simp [w,v,u,t,← hb]
  have hf := run_frmL_full 6 (κ+1) [4,5] w (by decide) (by decide) (by
    intro i hi; simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
    rcases hi with rfl | rfl <;> simp [w,v,u,t,ha,hb])
  let z := Function.update (clrL w [4,5]) (6 : Fin 42) (pair r)
  have hfrm : run (frmL 6 (κ+1) [4,5]) w = z := by
    rw [hf]; simp [z,pair,w,v,u,t,h6]
  have hp : (pair r).length = Select.pairLen (κ+1) := by
    simp [pair,Select.pairLen,PRFMAC.length_two,ha,hb]
  rw [one,run_seq,hs,run_seq,run_prim,ht,run_seq,hm,run_seq,hm',run_seq,hfrm,
    run_frmN (by decide) _ _ (by simp [z,hp])]
  funext q
  by_cases h : q = 8
  · subst q; simp [z,clrL,w,v,u,t]
  by_cases h' : q = 6
  · subst q; simp [h6]
  by_cases h'' : q = 5
  · subst q; simp [z,clrL,h5]
  by_cases h₄ : q = 4
  · subst q; simp [z,clrL,h4]
  by_cases hₜ : q = 3
  · subst q; simp [z,clrL,w]
  by_cases h₂' : q = 2
  · subst q; simp [z,clrL,w,v,u]
  · simp [z,clrL,w,v,u,t,h,h',h'',h₄,hₜ,h₂']

def rows (κ m : ℕ) : Prog 42 := rep 8 (one κ) m

theorem run_rows (κ : ℕ) (rs : List Record) (s : Store 42)
    (hg : ∀ r ∈ rs, r.2.1.length = κ ∧ r.2.2.length = κ)
    (h₂ : s 2 = bits rs) (h₃ : s 3 = keys rs) (h4 : s 4 = []) (h5 : s 5 = []) (h6 : s 6 = []) :
    run (rows κ rs.length) s = Function.update (Function.update (Function.update s 2 []) 3 [])
      8 (s 8 ++ encodeTuple (rs.map pair)) := by
  induction rs generalizing s with
  | nil =>
    have he : s 2 = [] := h₂
    have he' : s 3 = [] := h₃
    simp only [rows,List.length_nil,rep,run_nop,List.map_nil,Prog.encodeTuple_nil,List.append_nil]
    rw [show Function.update s 2 [] = s by rw [← he,Function.update_eq_self],
      show Function.update s 3 [] = s by rw [← he',Function.update_eq_self],Function.update_eq_self]
  | cons r rs ih =>
    have h := run_one κ r (bits rs) (keys rs) s (hg _ (by simp)).1 (hg _ (by simp)).2 h₂ h₃ h4 h5 h6
    change run (one κ ⨾ rows κ rs.length) s = _
    rw [run_seq,h,ih _ (fun r hr => hg _ (by simp [hr])) (by simp) (by simp)
      (by simp [h4]) (by simp [h5]) (by simp [h6])]
    funext q
    by_cases h : q = 8
    · subst q; simp [Prog.encodeTuple_cons,List.append_assoc]
    by_cases h' : q = 3
    · subst q; simp
    by_cases h'' : q = 2
    · subst q; simp
    · simp [h,h',h'']

def bankSize (p : Params) (κ : ℕ) := nW p*(2*Select.pairLen (κ+1)+1)
def bound (p : Params) (κ : ℕ) := circuitBound p + coinCount p κ + bankSize p κ

def core (p : Params) (κ : ℕ) : Prog 42 :=
  mvL 2 3 (nW p) ⨾ rows κ (nW p) ⨾ frmL 41 (bound p κ) [1,8]

theorem lf_core (p : Params) (κ : ℕ) : (core p κ).LoopFree := by
  have ho : (one κ).LoopFree :=
    ⟨⟨⟨trivial,trivial⟩,⟨trivial,trivial⟩⟩,trivial,lf_mvL ..,lf_mvL ..,lf_frmL ..,lf_frmN ..⟩
  exact ⟨lf_mvL ..,lf_rep _ ho _,lf_frmL ..⟩

theorem cf_core (p : Params) (κ : ℕ) : (core p κ).CoinFree := by
  have ha := cf_mvL (4 : Fin 42) 3 κ
  have hb := cf_mvL (5 : Fin 42) 3 κ
  have hf := cf_frmL (6 : Fin 42) (κ+1) [4,5]
  have hp := cf_frmN (8 : Fin 42) 6 (Select.pairLen (κ+1))
  have ho : (one κ).CoinFree := by
    simp only [Prog.CoinFree] at *
    simp [one,startBits,Prog.coinFreeB,ha,hb,hf,hp]
  have hs := cf_mvL (2 : Fin 42) 3 (nW p)
  have hr := cf_rep 8 ho (nW p)
  have he := cf_frmL (41 : Fin 42) (bound p κ) [1,8]
  simp only [Prog.CoinFree] at *
  simp [core,rows,Prog.coinFreeB,hs,hr,he]

noncomputable def machine (p : Params) (κ : ℕ) :=
  parseM [1,3] (core p κ) (bound p κ+1) (4*bound p κ+2)

theorem run_machine (p : Params) (κ : ℕ) (f : Circuit) (hf : IsCircuit p f) (seed : List Bool)
    (hs : seed.length = coinCount p κ) :
    (machine p κ).run (encodeTuple [encCircuit f,seed]) =
      PMF.pure (encodeTuple [encCircuit f,encodeTuple (GarblePack.pairBank (readCoins p κ seed))]) := by
  let ρ := readCoins p κ seed
  let rs := records ρ
  let s := ld ([1,3] : List (Fin 42)) [encCircuit f,seed]
  let t := Function.update (Function.update s (2 : Fin 42) (bits rs)) 3 (keys rs)
  have hbs : (bits rs).length = nW p := by simp [bits,rs,records]
  have hrs : rs.length = nW p := by simp [rs,records]
  have hl := seed_layout p κ seed hs
  change seed = bits rs ++ keys rs at hl
  have hmove : run (mvL 2 3 (nW p)) s = t := by
    rw [run_mvL (by decide)]; simp [s,t,ld,updApp,hl,← hbs]
  have hrows := run_rows κ rs t (records_good ρ) (by simp [t]) (by simp [t])
    (by simp [t,s,ld,updApp]) (by simp [t,s,ld,updApp]) (by simp [t,s,ld,updApp])
  rw [hrs,map_records] at hrows
  have hbc := Glue.length_encodeTuple_eq (GarblePack.pairBank ρ) _ (GarblePack.bankWidths ρ)
  have hbank : (encodeTuple (GarblePack.pairBank ρ)).length = bankSize p κ := by
    simpa [GarblePack.pairBank,bankSize] using hbc
  have hc := encCircuit_le f hf
  rw [machine,run_parseM _ (by unfold Reserved; decide) _ (lf_core ..) (cf_core ..) _ _ _ rfl (by
    intro a h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl <;> unfold bound <;> omega) (by rw [PRFMAC.length_two];unfold bound;omega)]
  change PMF.pure (run (core p κ) s 41) = _
  rw [core,run_seq,hmove,run_seq,hrows,run_frmL_full _ _ _ _ (by decide) (by decide) (by
    intro a ha; simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
    rcases ha with rfl | rfl <;> simp [t,s,ld,updApp,hbank,bound] <;> omega)]
  simp [t,s,ld,updApp,ρ]

theorem count_core (p : Params) (κ : ℕ) : pcount (core p κ) =
    (2*nW p+1) + (nW p*(5+1+(2*κ+1)+(2*κ+1)+(2*(5*(κ+1)+2)+1)+(5*Select.pairLen (κ+1)+2))+1)
    + (2*(5*bound p κ+2)+1) := by
  simp only [core,rows,one,startBits,pcount,pcount_rep,pcount_mvL,pcount_frmL,pcount_frmN,List.length_cons,List.length_nil]
  ring

theorem cost_machine (p : Params) (κ : ℕ) : (machine p κ).cost ≤
    KM*(4*bound p κ+2+2*(8*(bound p κ+1)+2)+pcount (core p κ)+2)^2 :=
  cost_parseM_le [1,3] (lf_core ..) _ _

end Foundations.Yao.GarbleBank
