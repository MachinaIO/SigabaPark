import Definitions.Def_Foundations_LamportKeysU
import Definitions.Def_Foundations_LamportResidueU

/-!
# Uniform preparation of the Lamport public-key loop

The auxiliary tuple carries the challenge, the position, its complement, and
all key frames. The two unary fields have constant combined length. Thus the
same compiled traversal works on every sample, including the zero-bit case.
-/
namespace Foundations.LamportPrepU
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib Turing
open Foundations.Lamport Foundations.LamportResidueU Foundations.GlueP Foundations.GGMHM
open Foundations.ElGamalM

def aux (q j : ℕ) (y : List Bool) (xs : List (List Bool)) :=
  encodeTuple [y,digits j,digits (q-1-j),encodeTuple xs]

theorem aux_length (q j n : ℕ) (y : List Bool) (xs : List (List Bool)) (hj : j < q)
    (hy : y.length=n) (hxs : xs.length=q) (hw : ∀ x∈xs,x.length=n) :
    (aux q j y xs).length = 2*n + 2*(q-1) + 2*(q*(2*n+1)) + 4 := by
  simp [aux,PRFMAC.length_four,digits,hy,Glue.length_encodeTuple_eq xs n hw,hxs]
  omega

def B (pw : List Bool) (n q : ℕ) := 16*(pw.length+n+q+q*(2*n+1)+1)

def formatP (pw : List Bool) (n q : ℕ) : Prog 42 :=
  .prim (.copy 3 41) ⨾ frmL 2 (B pw n q) [0,31,32,41] ⨾ LamportMap.nextP n ⨾
    putW 6 pw ⨾ frmL 7 (B pw n q) [6,5] ⨾ frmL 41 (B pw n q) [7,2,3,4]

def prepared (s : Store 42) (q j : ℕ) (xs : List (List Bool)) :=
  Function.update (regs (input s []) q j) 41 (encodeTuple xs)

theorem format_run (pw y : List Bool) (n q j : ℕ) (xs : List (List Bool))
    (hj : j < q) (hy : y.length=n) (hxs : xs.length=q) (hw : ∀ x∈xs,x.length=n) :
    run (formatP pw n q) (prepared (inputStore 0 y) q j xs) 41 =
      LamportMap.state pw (aux q j y xs) xs [] := by
  let s := prepared (inputStore 0 y) q j xs
  let cap := B pw n q
  have lx := Glue.length_encodeTuple_eq xs n hw
  rw [hxs] at lx
  have la := aux_length q j n y xs hj hy hxs hw
  have ht : (encodeTuple xs.tail).length ≤ (encodeTuple xs).length := by
    cases xs <;> simp [encodeTuple_cons,encodeTuple_nil]
  have hh : (xs.headD []).length ≤ n := by
    cases xs with
    | nil => simp
    | cons x xs => simp [hw x (by simp)]
  have hh' : (xs.head?.getD []).length ≤ n := by cases xs <;> simpa using hh
  let s1 := Function.update s 3 (encodeTuple xs)
  have h1 : run (.prim (.copy 3 41)) s = s1 := rfl
  let s2 := Function.update (clrL s1 [0,31,32,41]) 2 (aux q j y xs)
  have h2 : run (frmL 2 cap [0,31,32,41]) s1 = s2 := by
    rw [run_frmL_full _ _ _ _ (by decide) (by decide) (by
      intro z hz
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
      rcases hz with rfl | rfl | rfl | rfl <;>
        simp [s1,s,prepared,regs,input,inputStore,cap,B,digits,hy,lx] <;> omega)]
    simp [s2,s1,s,prepared,regs,input,inputStore,aux]
  have h3 := LamportMap.next_run n xs s2 (by simp [s2,s1,clrL])
    (by simp [s2,s1,s,prepared,regs,input,inputStore,clrL])
    (by simp [s2,s1,s,prepared,regs,input,inputStore,clrL]) hw
  let s3 := Function.update (Function.update (Function.update s2 5 (xs.headD [])) 3
    (encodeTuple xs.tail)) 6 pw
  let s4 := Function.update (clrL s3 [6,5]) 7 (encodeTuple [pw,xs.headD []])
  have h4 : run (frmL 7 cap [6,5]) s3 = s4 := by
    rw [run_frmL_full _ _ _ _ (by decide) (by decide) (by
      intro z hz
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
      rcases hz with rfl | rfl <;> simp [s3,cap,B] <;> omega)]
    simp [s4,s3,s2,s1,s,prepared,regs,input,inputStore,clrL]
  change run (formatP pw n q) s 41 = _
  rw [formatP,run_seq,h1,run_seq,h2,run_seq,h3,run_seq,run_putW]
  change run (frmL 41 cap [7,2,3,4]) (run (frmL 7 cap [6,5]) s3) 41 = _
  rw [h4,run_frmL _ _ _ _ (by decide) (by decide) (by
    intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl <;>
      simp [s4,s3,s2,s1,s,prepared,regs,input,inputStore,clrL,cap,B,PRFMAC.length_two,la] <;> omega)]
  simp [LamportMap.state,s4,s3,s2,s1,s,prepared,regs,input,inputStore,clrL,encodeTuple_nil]

theorem lf_format (pw : List Bool) (n q : ℕ) : (formatP pw n q).LoopFree :=
  ⟨trivial,lf_frmL ..,⟨trivial,lf_rdN ..⟩,loopFree_putW ..,lf_frmL ..,lf_frmL ..⟩

theorem cf_format (pw : List Bool) (n q : ℕ) : (formatP pw n q).CoinFree := by
  have h1 := cf_frmL 2 (B pw n q) [0,31,32,41]
  have h2 := cf_rdN (5 : Fin 42) 3 39 (n+1)
  have h3 := coinFree_putW (6 : Fin 42) pw
  have h4 := cf_frmL 7 (B pw n q) [6,5]
  have h5 := cf_frmL 41 (B pw n q) [7,2,3,4]
  simp only [Prog.CoinFree] at *
  simp [formatP,LamportMap.nextP,Prog.coinFreeB,Prog.nop,h1,h2,h3,h4,h5]

def prog (pw : List Bool) (n q t : ℕ) : Prog 42 :=
  sample q t ⨾ LamportKeysU.keys n q ⨾ formatP pw n q

theorem lf_prog (pw : List Bool) (n q t : ℕ) : (prog pw n q t).LoopFree :=
  ⟨⟨lf_coinsL ..,loopFree_putW ..,lf_scan ..⟩,LamportKeysU.lf ..,lf_format ..⟩

noncomputable def machine (pw : List Bool) (n q t : ℕ) : Machine := pM (prog pw n q t) n

theorem machine_run (pw y : List Bool) (n q t : ℕ) (hq : 0 < q) (hy : y.length=n) :
    (machine pw n q t).run y = (NumberKit.expSampler q t).bind fun j =>
      (uniformWords n q).map (fun xs => LamportMap.state pw (aux q j y xs) xs []) := by
  rw [machine,run_pM_law _ (lf_prog ..) _ _ hy.le,prog,law_seq,
    law_sample _ _ _ hq (by rfl) (by rfl) (by rfl),PMF.map_bind,PMF.bind_map]
  apply Probability.PMF.bind_congr_on_support
  intro j hj
  have hj' := DHM.DHImpl.mem_support_expSampler hq hj
  simp only [Function.comp_apply,law_seq]
  rw [LamportKeysU.law_keys _ _ _ (by rfl) (by rfl),PMF.map_bind,PMF.bind_map,← PMF.bind_pure_comp]
  apply Probability.PMF.bind_congr_on_support
  intro xs hxs
  obtain ⟨hl,hw⟩ := mem_support_uniformWords hxs
  simp only [Function.comp_apply,law_eq_run_of_coinFree _ (cf_format ..),PMF.pure_map]
  exact congrArg PMF.pure (format_run pw y n q j xs hj' hy hl hw)

def sampleCost (pw : List Bool) (n q t : ℕ) :=
  KM*(n+(3*t+1)+(q+1)+(t*(q*(q+6)+4)+1)+(q*(8*n+3)+1)+
    1 + (4*(5*B pw n q+2)+1) + (8*(n+1)+4)+(pw.length+1)+
    (2*(5*B pw n q+2)+1)+(4*(5*B pw n q+2)+1)+1)^2

theorem machine_cost (pw : List Bool) (n q t : ℕ) (hq : 0 < q) :
    (machine pw n q t).cost ≤ sampleCost pw n q t := by
  apply (cost_pM_le _ (lf_prog pw n q t) n).trans
  unfold sampleCost
  apply Nat.mul_le_mul_left
  apply Nat.pow_le_pow_left
  have h := scan_count q 0 t hq
  simp only [prog,sample,formatP,LamportMap.nextP,pcount,Prog.nop,pcount_putW,pcount_frmL,
    pcount_coinsL,LamportKeysU.count,pcount_rdN,List.length_cons,List.length_nil,digits,List.length_replicate]
  omega

def mapBound (pw : List Bool) (n q : ℕ) :=
  20*(pw.length + (2*n+2*(q-1)+2*(q*(2*n+1))+4) + (q+1)*(2*n+1)+1)

noncomputable def withPublic (G : Machine) (pw : List Bool) (n q t : ℕ) :=
  (machine pw n q t).andThenLin (LamportMap.allMachine G pw n (mapBound pw n q) q)

theorem public_run (p : Params) (k t : ℕ) (g : Impl IterOneWay.sig) (f : List Bool → List Bool)
    (hf : Computes (owParams k p.len) g f) (hfl : ∀ x : List Bool,x.length=p.len → (f x).length=p.len)
    (q : ℕ) (hq : 0<q) (y : List Bool) (hy : y.length=p.len) :
    (withPublic (g.machine IterOneWay.Alg.eval) (owPw p k) p.len q t).run y =
      (NumberKit.expSampler q t).bind fun j => (uniformWords p.len q).map fun xs =>
        encodeTuple [aux q j y xs,encodeTuple (xs.map f)] := by
  rw [withPublic,Machine.run_andThenLin,machine_run _ _ _ _ _ hq hy,PMF.bind_bind]
  apply Probability.PMF.bind_congr_on_support
  intro j hj
  have hj' := DHM.DHImpl.mem_support_expSampler hq hj
  rw [PMF.bind_map,← PMF.bind_pure_comp]
  apply Probability.PMF.bind_congr_on_support
  intro xs hxs
  obtain ⟨hl,hw⟩ := mem_support_uniformWords hxs
  have h := LamportMap.all_run p k g f hf hfl (aux q j y xs) xs hw
  simpa only [Function.comp_apply,LamportMap.bound,aux_length q j _ y xs hj' hy hl hw,hl,mapBound] using h

theorem public_cost (G : Machine) (pw : List Bool) (n q t : ℕ) (hq : 0<q) :
    let N := mapBound pw n q
    (withPublic G pw n q t).cost ≤ 500000*sampleCost pw n q t *
      ((KM*(N+4*(8*(N+1)+2)+((q+1)+(2*(5*(N+1)+2)+1))+2)^2+
        GGMHM.KL*(N+q+LamportMap.stepCost pw n N+LamportMap.finCost N+1)^8)*G.cost^6) := by
  apply (Machine.cost_andThenLin_le_mul ..).trans
  exact Nat.mul_le_mul (Nat.mul_le_mul_left _ (machine_cost pw n q t hq)) (LamportMap.all_cost ..)

end Foundations.LamportPrepU
