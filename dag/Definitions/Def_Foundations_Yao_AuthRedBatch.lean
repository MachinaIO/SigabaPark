import Definitions.Def_Foundations_Yao_AuthRedTest
import Definitions.Def_Foundations_Yao_AuthRedSeed

/-! The terminal check uses one shared PRF machine for all positions. A padded
candidate gives one job per position, but its PRF result counts only when its
eligibility bit is set. Off-wire key matches go directly into the accumulator. -/
namespace Foundations.Yao.AuthRedBatch
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Garbling GlueP GGMHM ElGamalM Turing Cslib

abbrev W := List Bool
noncomputable def candidate (p : Params) (Y : W) (i : ℕ) := (tokAt p Y i).tail
noncomputable def eligible (p : Params) (κ j : ℕ) (f : Circuit) (Y : W) (i : ℕ) :=
  decide (outW f i = j ∧ (candidate p Y i).length = κ)
def pad (κ : ℕ) (a : W) := if a.length = κ then a else List.replicate κ false

theorem pad_length (κ : ℕ) (a : W) : (pad κ a).length = κ := by simp [pad];split <;> simp_all

noncomputable def off (p : Params) {κ : ℕ} (j : ℕ) (f : Circuit) (x : W) (ρ : Rand p κ) (Y : W) (i : ℕ) :=
  decide (outW f i ≠ j) && decide (candidate p Y i = kOf ρ (outW f i) (!val f x (outW f i)))

def fold (ref : W) : List (Bool × W) → Bool → Bool
  | [],a => a
  | (b,w)::xs,a => fold ref xs (a || (b && decide (w = ref)))

theorem fold_eq (ref : W) (xs : List (Bool × W)) (a : Bool) :
    fold ref xs a = true ↔ a = true ∨ ∃ t ∈ xs, t.1 = true ∧ t.2 = ref := by
  induction xs generalizing a with
  | nil => simp [fold]
  | cons t xs ih =>
    rcases t with ⟨b,w⟩
    simp [fold,ih,or_assoc]

def set : Prog 42 := .prim (.clear 4) ⨾ .prim (.snoc 4 true)
def step (n : ℕ) : Prog 42 := rdN 5 0 3 (n+1) ⨾ .prim (.eq 5 2 6) ⨾
  .ifBit 1 (.ifBit 6 set (nop 4)) (nop 4) ⨾ .prim (.clear 5) ⨾ .prim (.tail 1)
def scan (m n : ℕ) : Prog 42 := iter 0 (step n) m ⨾ .prim (.copy 41 4)
def program (m n : ℕ) : Prog 42 := rdL 0 3 (m+n+3) [4,1,2] ⨾ scan m n

noncomputable def finish (m n : ℕ) := pM (program m n) ((2*m+2*n+7)+m*(2*n+1))

theorem run_scan (n : ℕ) (ref : W) (xs : List (Bool × W)) (a : Bool) (s : Store 42)
    (hs0 : s 0 = encodeTuple (xs.map Prod.snd)) (hs1 : s 1 = xs.map Prod.fst)
    (hs2 : s 2 = ref) (hs3 : s 3 = []) (hs4 : s 4 = [a]) (hs5 : s 5 = [])
    (hl : ∀ t ∈ xs, t.2.length ≤ n) :
    Prog.run (scan xs.length n) s 41 = [fold ref xs a] := by
  induction xs generalizing a s with
  | nil => simp [scan,iter,run_seq,run_prim,Prim.apply,hs4,fold]
  | cons t xs ih =>
    rcases t with ⟨b,w⟩
    have hread := run_rdN (o := (5 : Fin 42)) (x := 0) (d := 3) (by decide) (by decide) (by decide)
      w (encodeTuple (xs.map Prod.snd)) (n+1) s (by simpa [encodeTuple_cons] using hs0) hs3
      (by have hh : w.length ≤ n := hl (b,w) (by simp);omega)
    let v := Prog.run (step n) s
    have hv : v 0 = encodeTuple (xs.map Prod.snd) ∧ v 1 = xs.map Prod.fst ∧ v 2 = ref ∧
        v 3 = [] ∧ v 4 = [a || (b && decide (w=ref))] ∧ v 5 = [] := by
      cases b <;> cases a <;> by_cases eq : w = ref <;>
        simp [v,step,run_seq,hread,run_ifBit,run_prim,Prim.apply,set,hs1,hs2,hs3,hs4,hs5,hd,eq]
    exact ih _ v hv.1 hv.2.1 hv.2.2.1 hv.2.2.2.1 hv.2.2.2.2.1 hv.2.2.2.2.2
      (fun t ht => hl t (by simp [ht]))

def work (m n : ℕ) := 3*(8*(m+n+3)+2)+1 + (m*((8*(n+1)+2)+1+6+1+1)+1+1)

theorem cert (m n : ℕ) : (program m n).LoopFree ∧ (program m n).CoinFree ∧ pcount (program m n) = work m n := by
  have hc := cf_rdN (5 : Fin 42) 0 3 (n+1)
  have hstep : (step n).LoopFree := ⟨lf_rdN ..,trivial,⟨⟨⟨trivial,trivial⟩,trivial⟩,trivial⟩,trivial,trivial⟩
  have cfstep : (step n).CoinFree := by simp_all [step,set,nop,CoinFree,coinFreeB]
  have hr := cf_rdL (0 : Fin 42) 3 (m+n+3) [4,1,2]
  have hi := coinFree_iter 0 _ cfstep m
  refine ⟨⟨lf_rdL ..,loopFree_iter _ _ hstep _,trivial⟩,?_,?_⟩
  · simp_all [program,scan,CoinFree,coinFreeB]
  · simp [program,work,scan,step,set,nop,pcount,pcount_rdL,pcount_rdN,pcount_iter]

def acc (a : Bool) (flags : List Bool) (ref : W) := encodeTuple [[a],flags,ref]

theorem run_finish (n : ℕ) (ref : W) (xs : List (Bool × W)) (a : Bool)
    (hr : ref.length ≤ n+1) (hl : ∀ t ∈ xs, t.2.length ≤ n) :
    (finish xs.length n).run (acc a (xs.map Prod.fst) ref ++ encodeTuple (xs.map Prod.snd)) =
      PMF.pure [fold ref xs a] := by
  let tailW := encodeTuple (xs.map Prod.snd)
  let initial := inputStore (0 : Fin 42) (acc a (xs.map Prod.fst) ref ++ tailW)
  have ht := Glue.length_encodeTuple_le (xs.map Prod.snd) n (by
    intro w hw;obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hw;exact hl t ht)
  simp only [List.length_map] at ht
  have hd := run_rdL (x := (0 : Fin 42)) (d := 3) (by decide) (xs.length+n+3) [4,1,2]
    [[a],xs.map Prod.fst,ref] tailW initial rfl (by decide) (by decide) (by
      intro w hw; simp only [List.mem_cons,List.not_mem_nil,or_false] at hw
      rcases hw with rfl|rfl|rfl <;> (try simp only [List.length_singleton,List.length_map]) <;> omega)
    (by simp [initial,inputStore,acc]) (by simp [initial,inputStore])
  unfold finish
  rw [run_pM _ (cert ..).1 (cert ..).2.1 _ _ (by
    simp only [acc,List.length_append,PRFMAC.length_three,List.length_singleton,List.length_map];omega),
    program,run_seq]
  change PMF.pure (Prog.run (scan xs.length n) (Prog.run (rdL 0 3 (xs.length+n+3) [4,1,2]) initial) 41) = _
  rw [hd]
  apply congrArg PMF.pure
  apply run_scan n ref xs a _ _ _ _ _ _ _ hl <;> simp [initial,inputStore,updApp,tailW]

theorem cost_finish (m n : ℕ) : (finish m n).cost ≤ KM*(((2*m+2*n+7)+m*(2*n+1))+work m n+1)^2 := by
  simpa only [finish,(cert m n).2.2] using cost_pM_le _ (cert m n).1 _


def budget (m k κ ι n : ℕ) := m*(MaskLoop.callBound k κ ι + 4*n+3) + 2*m+2*n+7

noncomputable def machine (m k κ ι : ℕ) (M : Machine) :=
  MaskLoop.machine (RealMasks.call M M.time) (finish m M.time) (budget m k κ ι M.time) m

noncomputable def request (p : Params) (k κ ι : ℕ) (Y : W) (i : ℕ) :=
  encodeTuple [PRF.paramsWord (prfParams k κ ι),pad κ (candidate p Y i),zStar p ι]

noncomputable def queue (p : Params) (k κ ι j : ℕ) (f : Circuit) (x : W) (ρ : Rand p κ)
    (Y ref : W) :=
  let is := List.range p.outputs
  encodeTuple (is.map (request p k κ ι Y)) ++ acc (is.any (off p j f x ρ Y))
    (is.map (eligible p κ j f Y)) ref

theorem output_bound {k κ ι : ℕ} {G : Impl PRF.sig} {F : W → W → W}
    (hc : PRFComputes (prfParams k κ ι) G F) (a z : W) (ha : a.length = κ) (hz : z.length = ι+3) :
    (F a z).length ≤ (G.machine PRF.Alg.eval).time := by
  have he := hc a z ha hz
  rw [show PRF.eval (prfParams k κ ι) G a z = _ from Glue.out1_eq_map G PRF.Alg.eval rfl _ _] at he
  have hs : F a z ∈ (PMF.pure (F a z)).support := by simp
  rw [← he,PMF.mem_support_map_iff] at hs
  obtain ⟨raw,hr,heq⟩ := hs
  exact heq ▸ (length_dec1_le _).trans (MLoop.length_le_time_of_mem_run _ _ _ hr)

theorem run_machine {k κ ι : ℕ} {G : Impl PRF.sig} {F : W → W → W}
    (hc : PRFComputes (prfParams k κ ι) G F) (p : Params) (j : ℕ) (f : Circuit) (x : W)
    (ρ : Rand p κ) (Y : W) (h : W → W) :
    let n := (G.machine PRF.Alg.eval).time
    (machine p.outputs k κ ι (G.machine PRF.Alg.eval)).run
      (queue p k κ ι j f x ρ Y ((h (zStar p ι)).take (n+1))) =
      PMF.pure (bitW (AuthRedSeed.event p ι κ F j h) (Y,some (f,x,ρ))) := by
  intro n
  let z := zStar p ι
  let ref := (h z).take (n+1)
  let key := fun i => pad κ (candidate p Y i)
  let ys := List.range p.outputs
  let mask := fun i => F (key i) z
  let job := fun i => (request p k κ ι Y i,mask i)
  let row := fun i => (eligible p κ j f Y i,mask i)
  let a := ys.any (off p j f x ρ Y)
  let flags := ys.map (eligible p κ j f Y)
  have hk (i : ℕ) : (key i).length = κ := pad_length .. 
  have hz : z.length = ι+3 := length_pt ..
  have hm (i : ℕ) : (mask i).length ≤ n := output_bound hc _ _ (hk i) hz
  have h1 (i : ℕ) : (RealMasks.call (G.machine PRF.Alg.eval) n).run (job i).1 =
      PMF.pure (MultiTapeTM.frame (job i).2) := by
    simpa [job,request,key,z,mask,List.take_of_length_le (hm i)] using
      RealMasks.run_call hc (key i) z (hk i) hz n
  have hb : MaskLoop.budget (ys.map job) ≤ p.outputs*(MaskLoop.callBound k κ ι+4*n+3) := by
    unfold MaskLoop.budget
    refine (List.sum_le_length_nsmul _ (MaskLoop.callBound k κ ι+4*n+3) ?_).trans (le_of_eq ?_)
    · intro b hb
      obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hb
      obtain ⟨i,_,rfl⟩ := List.mem_map.mp hq
      have hr : (request p k κ ι Y i).length = 2*(PRF.paramsWord (prfParams k κ ι)).length +
          2*κ+2*(ι+3)+3 := by rw [request,PRFMAC.length_three,pad_length,show (zStar p ι).length = ι+3 from hz]
      have hF := hm i
      simp only [job,MultiTapeTM.length_frame,hr,MaskLoop.callBound]
      omega
    · simp [ys,nsmul_eq_mul]
  have hacc : (acc a flags ref).length ≤ 2*p.outputs+2*n+7 := by
    have hr : ref.length ≤ n+1 := List.length_take_le ..
    simp only [acc,PRFMAC.length_three,List.length_singleton,flags,List.length_map,ys,List.length_range]
    omega
  have step := MaskLoop.run_machine_acc (RealMasks.call (G.machine PRF.Alg.eval) n)
    (finish p.outputs n) (budget p.outputs k κ ι n) (ys.map job) (acc a flags ref)
    (by intro q hq;obtain ⟨i,_,rfl⟩ := List.mem_map.mp hq;exact h1 i)
    (by unfold budget;omega)
  have hv := run_finish n ref (ys.map row) a (List.length_take_le ..) (by
    intro q hq;obtain ⟨i,_,rfl⟩ := List.mem_map.mp hq;exact hm i)
  simp only [List.length_map,ys,List.length_range,List.map_map,Function.comp_def,job,row] at step hv
  change (MaskLoop.machine _ (finish p.outputs n) _ p.outputs).run _ = _
  refine step.trans (hv.trans (congrArg PMF.pure ?_))
  have he : fold ref (ys.map row) a = true ↔ AuthRedSeed.event p ι κ F j h (Y,some (f,x,ρ)) := by
    rw [fold_eq]
    simp only [a,List.any_eq_true,ys,List.mem_range,List.mem_map,off,Bool.and_eq_true,
      decide_eq_true_eq,AuthRedSeed.event,Option.some.injEq,exists_eq_left',row,eligible,
      ForgeAt,TestAt,candidate]
    constructor
    · rintro (⟨i,hi,hj,hh⟩|⟨_,⟨i,hi,rfl⟩,hh,he⟩)
      · exact ⟨i,hi,Or.inl ⟨hj,of_decide_eq_true hh⟩⟩
      · have hh' : outW f i = j ∧ (candidate p Y i).length = κ := of_decide_eq_true hh
        have hm' := (AuthRedTest.eq_prefix (hm i)).mp he
        exact ⟨i,hi,Or.inr ⟨hh'.1,hh'.2,by change F (candidate p Y i) z = h z; simpa [mask,key,pad,hh'.2] using hm'⟩⟩
    · rintro ⟨i,hi,hh|hh⟩
      · exact Or.inl ⟨i,hi,hh.1,decide_eq_true hh.2⟩
      · have hh' : (candidate p Y i).length = κ := hh.2.1
        refine Or.inr ⟨row i,⟨i,hi,rfl⟩,?_,(AuthRedTest.eq_prefix (hm i)).mpr ?_⟩
        · exact decide_eq_true ⟨hh.1,hh'⟩
        · have e : F (candidate p Y i) z = h z := hh.2.2
          simpa [mask,key,pad,hh'] using e
  unfold bitW
  split <;> rename_i e
  · exact congrArg (fun b => [b]) (he.mpr e)
  · cases hbit : fold ref (ys.map row) a with
    | false => rfl
    | true => exact (e (he.mp hbit)).elim

theorem cost_machine (m k κ ι : ℕ) (M : Machine) :
    let n := M.time
    let B := budget m k κ ι n
    (machine m k κ ι M).cost ≤ KL*(B+m+(MaskLoop.rotateClock B+
      6*(MaskLoop.rotateProg.size+4)*3^4*3^0*Machine.entryBits 4 (MaskLoop.rotateProg.size+4) 0)
      + KM*(((2*m+2*n+7)+m*(2*n+1))+work m n+1)^2+1)^8*
        (500000*M.cost*(KM*(n+(13*n+9)+(2*n+1)+(5*n+2)+3)^2))^6 := by
  apply (MaskLoop.cost_machine_le ..).trans
  gcongr
  · exact cost_finish ..
  · exact (Machine.cost_andThenLin_le_mul ..).trans (Nat.mul_le_mul_left _ (RealMasks.cost_normalize ..))

end Foundations.Yao.AuthRedBatch
