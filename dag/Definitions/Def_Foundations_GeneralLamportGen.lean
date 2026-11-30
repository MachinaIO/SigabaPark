import Definitions.Def_Foundations_GeneralLamportSign

/-! Single-seed general Lamport key generation. The seed is sampled once,
saved while its PRF entries are evaluated, and returned as the secret key.
Only the coordinatewise one-way images are placed in the public key. -/
namespace Foundations.GeneralLamport.Native
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib Turing GlueP GGMHM ElGamalM

def sampleP (k : ℕ) : Prog 42 :=
  coinsL 1 37 k ⨾ .prim (.copy 2 1) ⨾ frmL 41 k [1,2]
noncomputable def sample (k L : ℕ) := pM (sampleP k) L

theorem sample_run (k L : ℕ) (u : W) (hu : u.length≤L) :
    (sample k L).run u=(uniformWord k).map (fun s => encodeTuple [s,s]) := by
  rw [sample,run_pM_law _ (show (sampleP k).LoopFree from ⟨lf_coinsL ..,trivial,lf_frmL ..⟩) _ _ hu,
    sampleP,law_seq,law_coinsL (by decide) _ _ (by rfl),PMF.bind_map,PMF.map_bind,← PMF.bind_pure_comp]
  apply Probability.PMF.bind_congr_on_support
  intro s hs
  have h := BitString.length_of_mem_support_uniformList hs
  simp only [Function.comp_apply,law_seq,law_eq_run_of_coinFree _ (show (Prog.prim (.copy (2 : Fin 42) 1)).CoinFree from rfl),
    run_prim,PMF.pure_bind,law_eq_run_of_coinFree _ (cf_frmL ..),PMF.pure_map]
  rw [run_frmL _ _ _ _ (by decide) (by decide) (by
    intro i hi;simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
    rcases hi with rfl|rfl <;> simp [Prim.apply,inputStore,h])]
  simp [Prim.apply,inputStore]

def sampleCost (k L : ℕ) := KM*(L+(3*k+1+(1+(2*(5*k+2)+1)))+1)^2
theorem sample_cost (k L : ℕ) : (sample k L).cost ≤ sampleCost k L := by
  apply (cost_pM_le _ (show (sampleP k).LoopFree from ⟨lf_coinsL ..,trivial,lf_frmL ..⟩) L).trans
  simp [sampleP,sampleCost,pcount,pcount_coinsL,pcount_frmL]

noncomputable def enter (pw : W) (w n k : ℕ) :=
  let L := pairBound (n*(2*w+1)) k
  parseM [3,2] (LamportEntryU.entry pw w (LamportEntryU.cap pw w n k)) (L+1) L

theorem enter_run (pw s : W) (vs : List W) (w n k : ℕ) (hs : s.length=k) (hl : vs.length=n)
    (hw : ∀ x∈vs,x.length=w) : (enter pw w n k).run (encodeTuple [encodeTuple vs,s]) =
      PMF.pure (LamportMap.state pw s vs []) := by
  have hx := Glue.length_encodeTuple_eq vs w hw
  rw [hl] at hx
  rw [enter,run_parseM _ (by unfold Reserved;decide) _ (LamportEntryU.lf ..) (LamportEntryU.cf ..) _ _ _ rfl
    (by intro x h;rcases List.mem_cons.mp h with rfl|h
        · unfold pairBound;omega
        · obtain rfl := List.mem_singleton.mp h;unfold pairBound;omega)
    (by rw [PRFMAC.length_two,hx,hs,pairBound];omega)]
  congr 1
  apply LamportEntryU.entry_run pw s vs w n k _ hs hl hw <;> rfl

def enterCost (pw : W) (w n k : ℕ) :=
  let L := pairBound (n*(2*w+1)) k
  let b := LamportEntryU.cap pw w n k
  KM*(L+2*(8*(L+1)+2)+((8*(w+1)+4)+(pw.length+1)+(2*(5*b+2)+1)+(4*(5*b+2)+1))+2)^2

theorem enter_cost (pw : W) (w n k : ℕ) : (enter pw w n k).cost ≤ enterCost pw w n k := by
  simpa [enter,enterCost,LamportEntryU.count] using cost_parseM_le [3,2]
    (LamportEntryU.lf pw w (LamportEntryU.cap pw w n k))
    (pairBound (n*(2*w+1)) k+1) (pairBound (n*(2*w+1)) k)

def owWord (level w : ℕ) := IterOneWay.paramsWord (Lamport.owParams level w)
noncomputable def generator (L level : ℕ) (p : PRF.Params) (I : Impl PRF.sig) (ids : List W) (G : Machine) :=
  let pw := owWord level p.outLen
  let n := ids.length
  (sample p.keyLen L).andThenLin ((Carry.onFirst (expand p I ids) (pairBound p.keyLen p.keyLen)).andThenLin
    ((enter pw p.outLen n p.keyLen).andThenLin ((LamportEntryU.mapper G pw p.outLen n p.keyLen).andThenLin
      (LamportGenU.swapM (pairBound (n*(2*p.outLen+1)) p.keyLen)))))

theorem generator_run (L level : ℕ) (p : PRF.Params) (I : Impl PRF.sig) (ids : List W)
    (g : Impl IterOneWay.sig) (f : W → W) (F : W → W → W)
    (hf : Lamport.Computes (Lamport.owParams level p.outLen) g f)
    (hfl : ∀ x : W,x.length=p.outLen → (f x).length=p.outLen)
    (hi : ∀ x∈ids,x.length=p.inLen)
    (hF : ∀ k : W,k.length=p.keyLen → ∀ x∈ids,PRF.eval p I k x=PMF.pure (F k x))
    (hw : ∀ k : W,k.length=p.keyLen → ∀ x∈ids,(F k x).length=p.outLen)
    (u : W) (hu : u.length≤L) :
    (generator L level p I ids (g.machine IterOneWay.Alg.eval)).run u =
      (uniformWord p.keyLen).map fun k => encodeTuple [encodeTuple ((ids.map (F k)).map f),k] := by
  rw [generator,Machine.run_andThenLin,sample_run _ _ _ hu,PMF.bind_map,← PMF.bind_pure_comp]
  apply Probability.PMF.bind_congr_on_support
  intro k hk
  have h := BitString.length_of_mem_support_uniformList hk
  let vs := ids.map (F k)
  have hl : vs.length=ids.length := List.length_map _
  have hvs : ∀ x∈vs,x.length=p.outLen := by simpa [vs] using hw k h
  have hys : ∀ x∈vs.map f,x.length=p.outLen := by
    intro x hx;obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hx;exact hfl y (hvs y hy)
  have hy := Glue.length_encodeTuple_eq (vs.map f) p.outLen hys
  rw [List.length_map,hl] at hy
  simp only [Function.comp_apply]
  rw [Machine.run_andThenLin,encodeTuple_cons,Carry.run_onFirst _ _ _ _ (by simp [encodeTuple_single,h,pairBound];omega),
    expand_run _ _ F _ _ h hi (hF k h) (hw k h),PMF.pure_map,PMF.pure_bind]
  change ((enter _ _ _ _).andThenLin _).run (encodeTuple [encodeTuple vs,k])=_
  rw [Machine.run_andThenLin,enter_run _ _ _ _ _ _ h hl hvs,PMF.pure_bind,Machine.run_andThenLin]
  let lp : Lamport.Params := ⟨0,p.outLen,0⟩
  rw [show owWord level p.outLen=Lamport.owPw lp level from rfl,
    LamportEntryU.mapper_run lp level g f hf hfl k vs _ _ h hl hvs,PMF.pure_bind,
    LamportGenU.swap_run _ _ _ (by rw [PRFMAC.length_two,hy,h,pairBound];omega)]

end Foundations.GeneralLamport.Native
