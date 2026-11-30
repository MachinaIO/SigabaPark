import Definitions.Def_Foundations_Yao_HybridXor
import Definitions.Def_Foundations_Yao_GarbleJob

/-! Each hybrid row uses a normalized real PRF mask unless its slot is
overridden by an ideal or host mask. A tagged empty mask overrides correctly. -/
namespace Foundations.Yao.HybridRow
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib Turing MultiTapeTM Garbling GlueP ElGamalM GGMHM

def tag : Option (List Bool) → List Bool | none => [] | some w => true::w
def select (d a : Fin 42) : Prog 42 :=
  .ifBlank a (nop d) (.prim (.copy d a) ⨾ .prim (.tail d))

theorem run_select (d a : Fin 42) (s : Store 42) (alt : Option (List Bool)) (he : s a = tag alt) :
    run (select d a) s = Function.update s d (alt.getD (s d)) := by
  cases alt <;> simp [select,run_ifBlank,run_seq,run_prim,Prim.apply,he,tag]

def fields : List (Fin 42) := [4,5,3,1,2]
def core (l : ℕ) := select 1 4 ⨾ select 2 5 ⨾ HybridXor.zip 1 2 7 l ⨾
  HybridXor.zip 7 3 8 l ⨾ frmN 41 8 l
noncomputable def finish (l : ℕ) := parseM fields (core l) (l+2) (10*(l+1)+5)

theorem cert (l : ℕ) : (core l).LoopFree ∧ (core l).CoinFree ∧ pcount (core l) = 31*l+12 := by
  obtain ⟨ha,hb,hc⟩ := HybridXor.shape_zip 1 2 7 l
  obtain ⟨hd,he,hf⟩ := HybridXor.shape_zip 7 3 8 l
  have h := cf_frmN (41 : Fin 42) 8 l
  refine ⟨⟨⟨trivial,trivial,trivial⟩,⟨trivial,trivial,trivial⟩,ha,hd,lf_frmN ..⟩,?_,?_⟩
  · simp_all [core,select,Prog.nop,CoinFree,coinFreeB]
  · simp [core,select,Prog.nop,pcount,hc,hf,pcount_frmN];ring

def FitsAlt (l : ℕ) (a : Option (List Bool)) := ∀ w ∈ a, w.length ≤ l

theorem tag_le {l : ℕ} {a : Option (List Bool)} (ha : FitsAlt l a) : (tag a).length ≤ l+1 := by
  cases a with
  | none => simp [tag]
  | some v => simpa [tag] using ha v rfl

theorem get_le {l : ℕ} {a : Option (List Bool)} (ha : FitsAlt l a) (r : List Bool) (hr : r.length ≤ l) :
    (a.getD r).length ≤ l := by
  cases a with
  | none => exact hr
  | some v => exact ha v rfl

theorem run_finish (l : ℕ) (a b : Option (List Bool)) (plain ra rb : List Bool)
    (ha : FitsAlt l a) (hb : FitsAlt l b) (hp : plain.length ≤ l) (hra : ra.length ≤ l)
    (hrb : rb.length ≤ l) : (finish l).run (encodeTuple [tag a,tag b,plain,ra,rb]) =
    PMF.pure (frame (xorW (xorW (a.getD ra) (b.getD rb)) plain)) := by
  let s := ld fields [tag a,tag b,plain,ra,rb]
  let t := Function.update (Function.update s (1 : Fin 42) (a.getD ra)) 2 (b.getD rb)
  let u := run (HybridXor.zip 1 2 7 l) t
  let v := run (HybridXor.zip 7 3 8 l) u
  have htagA := tag_le ha
  have htagB := tag_le hb
  have ht (w : List Bool) (hw : w ∈ [tag a,tag b,plain,ra,rb]) : w.length ≤ l+1 := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hw
    rcases hw with rfl|rfl|rfl|rfl|rfl <;> omega
  rw [finish,run_parseM _ (by unfold Reserved fields; decide) _ (cert l).1 (cert l).2.1 _ _ _ rfl
    (by intro w hw; have := ht w hw;omega) (by
      have hh := Glue.length_encodeTuple_le _ _ ht
      simp only [List.length_cons,List.length_nil] at hh; omega)]
  change PMF.pure (run (core l) s 41) = _
  have hs₁ := run_select 1 4 s a (by simp [s,fields,ld,updApp])
  have hs₂ := run_select 2 5 (Function.update s (1 : Fin 42) (a.getD ra)) b (by simp [s,fields,ld,updApp])
  have ht₁ : s 1 = ra := by simp [s,fields,ld,updApp]
  have ht₂ : s 2 = rb := by simp [s,fields,ld,updApp]
  simp only [ht₁] at hs₁
  simp only [Function.update_of_ne (by decide : (2 : Fin 42) ≠ 1),ht₂] at hs₂
  rw [core,run_seq,hs₁,run_seq,hs₂]
  change PMF.pure (run (frmN 41 8 l) v 41) = _
  have h₁ := HybridXor.run_zip 1 2 7 (by decide) (by decide) (by decide) l t (by simp [t,get_le ha ra hra])
  have h₇ : u 7 = xorW (a.getD ra) (b.getD rb) := by simpa [u,t,s,fields,ld,updApp] using h₁.1
  have h₃ : u 3 = plain := by simpa [u,t,s,fields,ld,updApp] using h₁.2 3 (by decide) (by decide) (by decide)
  have h₈ : u 8 = [] := by simpa [u,t,s,fields,ld,updApp] using h₁.2 8 (by decide) (by decide) (by decide)
  have h₄₁ : u 41 = [] := by simpa [u,t,s,fields,ld,updApp] using h₁.2 41 (by decide) (by decide) (by decide)
  have hlen : (u 7).length ≤ l := by rw [h₇,length_xorW];exact (min_le_left ..).trans (get_le ha ra hra)
  have h₂ := HybridXor.run_zip 7 3 8 (by decide) (by decide) (by decide) l u hlen
  have hv : v 8 = xorW (xorW (a.getD ra) (b.getD rb)) plain := by simpa [v,h₈,h₇,h₃] using h₂.1
  have hv41 : v 41 = [] := (h₂.2 41 (by decide) (by decide) (by decide)).trans h₄₁
  rw [run_frmN (by decide : (41 : Fin 42) ≠ 8) _ _ (by rw [hv,length_xorW];exact (min_le_right ..).trans hp)]
  simp [hv,hv41]

def budget (k κ ι : ℕ) := 2*MaskLoop.callBound k κ ι + 3*(2*(κ+2)+1)
noncomputable def machine (M : Machine) (k κ ι : ℕ) :=
  MaskLoop.machine (RealMasks.call M (κ+1)) (finish (κ+1)) (budget k κ ι) 2

theorem run_machine {k κ ι : ℕ} {g : Impl PRF.sig} {F : List Bool → List Bool → List Bool}
    (hc : PRFComputes (prfParams k κ ι) g F) (ka kb za zb : List Bool)
    (a b : Option (List Bool)) (plain : List Bool) (ha : FitsAlt (κ+1) a) (hb : FitsAlt (κ+1) b)
    (hp : plain.length ≤ κ+1) (hka : ka.length = κ) (hkb : kb.length = κ)
    (hza : za.length = ι+3) (hzb : zb.length = ι+3) :
    let pw := PRF.paramsWord (prfParams k κ ι)
    let mask := fun k z => (F k z).take (κ+1)
    (machine (g.machine PRF.Alg.eval) k κ ι).run (encodeTuple [encodeTuple [pw,ka,za],
      encodeTuple [pw,kb,zb],tag a,tag b,plain]) =
      PMF.pure (frame (xorW (xorW (a.getD (mask ka za)) (b.getD (mask kb zb))) plain)) := by
  intro pw mask
  let jobs := [MaskLoop.job pw mask (ka,za),MaskLoop.job pw mask (kb,zb)]
  let acc := encodeTuple [tag a,tag b,plain]
  have hta := tag_le ha
  have htb := tag_le hb
  have hacc : acc.length ≤ 3*(2*(κ+2)+1) := by unfold acc;rw [PRFMAC.length_three];omega
  have he := MaskLoop.run_machine_acc (RealMasks.call (g.machine PRF.Alg.eval) (κ+1)) (finish (κ+1))
    (budget k κ ι) jobs acc (by
      intro t ht; simp only [jobs,List.mem_cons,List.not_mem_nil,or_false] at ht
      rcases ht with rfl|rfl
      · exact RealMasks.run_call hc _ _ hka hza _
      · exact RealMasks.run_call hc _ _ hkb hzb _) (by
      simp [jobs,mask,MaskLoop.job,MaskLoop.budget,MaskLoop.callBound,PRFMAC.length_three,pw,
        hka,hkb,hza,hzb,budget,MultiTapeTM.length_frame]
      omega)
  simpa [jobs,acc,MaskLoop.job,machine,Prog.encodeTuple_cons,Prog.encodeTuple_nil,List.append_assoc] using
    he.trans (by simpa [jobs,acc,MaskLoop.job,Prog.encodeTuple_cons,Prog.encodeTuple_nil,List.append_assoc] using (run_finish (κ+1) a b plain (mask ka za) (mask kb zb) ha hb hp (List.length_take_le ..) (List.length_take_le ..)))

def finishBound (l : ℕ) := KM*((10*(l+1)+5)+5*(8*(l+2)+2)+(31*l+12)+2)^2

theorem cost_finish (l : ℕ) : (finish l).cost ≤ finishBound l := by
  simpa only [finish,finishBound,fields,List.length_cons,List.length_nil,(cert l).2.2] using
    cost_parseM_le fields (cert l).1 (l+2) (10*(l+1)+5)

theorem cost_machine (M : Machine) (k κ ι : ℕ) :
    let l := κ+1
    let B := budget k κ ι
    let norm := KM*(M.time+(13*M.time+9)+(2*l+1)+(5*l+2)+3)^2
    (machine M k κ ι).cost ≤ KL*(B+2+(MaskLoop.rotateClock B+
      6*(MaskLoop.rotateProg.size+4)*3^4*3^0*Machine.entryBits 4 (MaskLoop.rotateProg.size+4) 0)
      + finishBound l+1)^8 * (500000*M.cost*norm)^6 := by
  dsimp only
  apply (MaskLoop.cost_machine_le ..).trans
  apply Nat.mul_le_mul
  · gcongr
    exact cost_finish _
  · apply Nat.pow_le_pow_left
    apply (Machine.cost_andThenLin_le_mul ..).trans
    gcongr
    exact RealMasks.cost_normalize .. 

end Foundations.Yao.HybridRow
