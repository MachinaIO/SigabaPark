import Definitions.Def_Foundations_PKE_HybridMappedPhases
import Definitions.Def_Foundations_PKE_HybridDecRoutine

/-! # Routing encryption requests on the shared handler tapes

The admission flag and schedule survive the local parser. Its validity flag
selects rejection, a prepared input for the local encryption machine, or the
original query framed for the host.
-/

namespace Foundations.PKE.HybridRelay
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Turing ElGamalM EtMR

def encStart (W n : ℕ) : Prog 42 :=
  admission false W n ⨾ .prim (.copy 34 29) ⨾ keepP [2,34,39] ⨾
    .prim (.copy 32 2) ⨾ rdN 31 32 33 W ⨾ keepP [2,31,34,39] ⨾
    .prim (.copy (ep 1) 2) ⨾ .prim (.copy (ep 2) 39)

def startView (st q sch : List Bool) (ok : Bool) : Store 42 := fun i =>
  if i = 2 ∨ i = ep 1 then st else if i = 39 ∨ i = ep 2 then q else
    if i = 31 then sch else if i = 34 then EtMM.flagW ok else []

theorem run_encStart (W n j : ℕ) (s : Private) (q : List Bool)
    (ha : (schedule j s.2.length).length < W) (hl : (encodeTuple s.2).length < W)
    (he : ∀ c ∈ s.2, c.length < W) :
    (encStart W n).run (Function.update (lv [] (stateWord j s)) 39 q) =
    startView (stateWord j s) q (schedule j s.2.length) (decide (s.2.length < n)) := by
  let v := Function.update (lv [] (stateWord j s)) 39 q
  let z := (admission false W n).run v
  have hz := admission_result false W n j s v (by simp [v,lv]) (by simp [v,lv]) (by simp [v,lv])
    (by simp [v,lv]) (by simp [v,lv]) ha hl he
  have hf : z 29 = EtMM.flagW (decide (s.2.length < n)) := by simpa [z,EtMM.flagW] using hz
  have h2 : z 2 = stateWord j s := (admission_keeps W n false v 2 (by simp)).trans (by simp [v,lv])
  have h39 : z 39 = q := (admission_keeps W n false v 39 (by simp)).trans (by simp [v])
  let u := (keepP [2,34,39]).run (Function.update z 34 (z 29))
  have hu2 : u 2 = stateWord j s := by simp [u,run_keepP,h2]
  have hut : u 2 = MultiTapeTM.frame (schedule j s.2.length) ++
      (MultiTapeTM.frame (encodeTuple s.2) ++ MultiTapeTM.frame s.1) := by
    simp [hu2,stateWord,encodeTuple_cons,encodeTuple_nil]
  simp only [encStart, run_seq,run_prim,Prim.apply]
  change Function.update (Function.update _ (ep 1) _) (ep 2) _ = _
  rw [run_rdN (o := (31 : Fin 42)) (x := 32) (d := 33) (by decide) (by decide) (by decide)
    _ _ W (Function.update u 32 (u 2)) (by simpa using hut) (by simp [u,run_keepP]) ha]
  funext i
  simp only [Function.update_apply,run_keepP,List.mem_cons,List.not_mem_nil,or_false]
  by_cases h8 : i = ep 1 <;> by_cases h9 : i = ep 2 <;> by_cases h2i : i = 2 <;>
    by_cases h31 : i = 31 <;> by_cases h34 : i = 34 <;> by_cases h39i : i = 39 <;>
    simp_all [startView,ep,localReg,u,run_keepP,Function.update_apply]

def finishLocal : Prog 42 :=
  .prim (.copy 40 (ep 3)) ⨾ .prim (.clear 28) ⨾ .prim (.snoc 28 true) ⨾ keepP [2,28,40]

def finishFwd (W lim : ℕ) : Prog 42 :=
  .prim (.clear 29) ⨾ .prim (.snoc 29 true) ⨾ frmN 36 39 W ⨾
    NumberKit.emitW 36 (List.replicate lim true) ⨾ keepP [2,29,36]

def encFinish (W lim : ℕ) : Prog 42 :=
  .ifBlank 34 (keepP [2]) (.ifBlank (ep 5) (keepP [2])
    (.ifBlank 31 finishLocal (.ifBit 31 finishLocal (finishFwd W lim))))

noncomputable def encPrep (p : Params) (W n lim : ℕ) : Prog 42 :=
  encStart W n ⨾ .ifBit 31 (Prog.map ep (prepare p true W)) (Prog.map ep (prepare p false W)) ⨾
    encFinish W lim

/-- Local execution uses 40 for its input. The forwarded path uses 36 for its framed request. -/
def localView (st I : List Bool) : Store 42 := Function.update (Function.update (lv [] st) 28 [true]) 40 I

private theorem run_local (v : Store 42) (st I : List Bool) (hs : v 2 = st) (hI : v (ep 3) = I) :
    finishLocal.run v = localView st I := by
  simp only [finishLocal,run_seq,run_prim,Prim.apply]
  funext i
  rw [run_keepP]
  by_cases h2 : i = 2 <;> by_cases h28 : i = 28 <;> by_cases h40 : i = 40 <;>
    simp [h2,h28,h40,localView,Function.update_apply,hs,hI,lv]

private theorem run_fwd (v : Store 42) (st q : List Bool) (W lim : ℕ) (hs : v 2 = st)
    (hq : v 39 = q) (h36 : v 36 = []) (hw : q.length ≤ W) :
    (finishFwd W lim).run v = decView true st q lim := by
  simp only [finishFwd,run_seq,run_prim,Prim.apply]
  rw [run_frmN (o := (36 : Fin 42)) (a := 39) (by decide) W _ (by simpa [hq] using hw),
    NumberKit.run_emitW]
  funext i
  rw [run_keepP]
  by_cases h2 : i = 2 <;> by_cases h29 : i = 29 <;> by_cases hi : i = 36 <;>
    simp [h2,h29,hi,decView,Function.update_apply,hs,hq,h36,lv]

private theorem run_reject (v : Store 42) (st : List Bool) (hs : v 2 = st) :
    (keepP [2]).run v = lv [] st := by
  funext i; by_cases h : i = 2 <;> simp [run_keepP,lv,h,hs]

theorem run_encPrep (p : Params) (W n j lim : ℕ) (s : Private) (q : List Bool)
    (ha : (schedule j s.2.length).length < W) (hl : (encodeTuple s.2).length < W)
    (he : ∀ c ∈ s.2, c.length < W) (hw : q.length ≤ W) :
    let st := stateWord j s
    let f := (prepare p (decide (s.2.length < j)) W).run (ElGamalE.sIn st q)
    (encPrep p W n lim).run (Function.update (lv [] st) 39 q) =
      if s.2.length < n ∧ f 5 ≠ [] then
        if s.2.length = j then decView true st q lim else localView st (f 3)
      else lv [] st := by
  dsimp only
  let st := stateWord j s
  let a := schedule j s.2.length
  let v := startView st q a (decide (s.2.length < n))
  let right := decide (s.2.length < j)
  let P := prepare p right W
  let u := (Prog.map ep P).run v
  have hv : v ∘ ep = ElGamalE.sIn st q := by
    funext i; fin_cases i <;> simp [v,startView,Function.comp_def,ep,localReg,ElGamalE.sIn]
  have hout (i : Fin 23) : u (ep i) = P.run (ElGamalE.sIn st q) i := by
    rw [show u (ep i) = P.run (v ∘ ep) i from mapped_read (localReg_inj _) _ _ _,hv]
  have keep (i : Fin 42) (hi : i.val < 7 ∨ 30 ≤ i.val) : u i = v i := by
    unfold u; rw [run_map (localReg_inj _),extend_apply_of_not_mem]
    intro k hk; have h := congrArg Fin.val hk; simp only [ep,localReg] at h; omega
  have h2 : u 2 = st := by rw [keep 2 (by decide)]; simp [v,startView]
  have h39 : u 39 = q := by rw [keep 39 (by decide)]; simp [v,startView,ep,localReg]
  have h36 : u 36 = [] := by rw [keep 36 (by decide)]; simp [v,startView,ep,localReg]
  have h34 : u 34 = EtMM.flagW (decide (s.2.length < n)) := by
    rw [keep 34 (by decide)]; simp [v,startView,ep,localReg]
  have h31 : v 31 = a := by simp [v,startView,ep,localReg]
  have h31' : u 31 = a := (keep 31 (by decide)).trans h31
  have hh := schedule_head j s.2.length
  change a.head? = _ at hh
  have hbit : hd a = right := by
    rw [hd,List.headD_eq_head?_getD,hh]; by_cases h : s.2.length < j <;> simp [right,h]
    split <;> rfl
  simp only [encPrep,run_seq,run_encStart W n j s q ha hl he,run_ifBit]
  change (encFinish W lim).run (if hd (v 31) then _ else _) = _
  rw [h31,hbit]
  have hh' : (if right then (Prog.map ep (prepare p true W)).run v
      else (Prog.map ep (prepare p false W)).run v) = u := by
    unfold u P; cases right <;> rfl
  rw [hh']
  simp only [encFinish,run_ifBlank,run_ifBit,h34,h31',hbit,hout,EtMM.flagW]
  change (if (if decide (s.2.length < n) then [true] else []) = [] then _ else _) =
    if s.2.length < n ∧ P.run (ElGamalE.sIn st q) 5 ≠ [] then
      if s.2.length = j then decView true st q lim else localView st (P.run (ElGamalE.sIn st q) 3)
    else lv [] st
  by_cases hn : s.2.length < n
  · by_cases hf : P.run (ElGamalE.sIn st q) 5 = []
    · simpa [hn,hf,P,right,st] using run_reject u st h2
    · by_cases hj : s.2.length = j
      · have hne : a ≠ [] := by intro heq; simp [heq,hj] at hh
        have hr : right = false := by simp [right,hj]
        simp only [hn,hf,not_false_eq_true,and_self,decide_true,ite_true,List.cons_ne_nil,ite_false,hj,hne,hr,Bool.false_eq_true,run_fwd u st q W lim h2 h39 h36 hw]
        simp [show j < n from hj ▸ hn,hf]
      · by_cases hl' : s.2.length < j
        · have hr : right = true := by simp [right,hl']
          simp [hn,hf,hj,hr,run_local u st _ h2 (hout 3)]
        · have heq : a = [] := List.head?_eq_none_iff.mp (by simpa [hl',hj] using hh)
          simp [hn,hf,hj,heq,run_local u st _ h2 (hout 3)]
  · simp [hn,run_reject u st h2]


theorem encPrep_lf (p : Params) (W n lim : ℕ) : (encPrep p W n lim).LoopFree := by
  have localLF : finishLocal.LoopFree := ⟨trivial,trivial,trivial,lf_keepP _⟩
  have fwdLF : (finishFwd W lim).LoopFree := ⟨trivial,trivial,lf_frmN ..,DHM.lf_emitW ..,lf_keepP _⟩
  exact ⟨⟨admission_lf ..,trivial,lf_keepP _,trivial,lf_rdN ..,lf_keepP _,trivial,trivial⟩,
    ⟨mapped_lf _ _ (ElGamalE.lf_progA ..),mapped_lf _ _ (ElGamalE.lf_progA ..)⟩,
    lf_keepP _,lf_keepP _,localLF,localLF,fwdLF⟩

theorem encPrep_cf (p : Params) (W n lim : ℕ) : (encPrep p W n lim).CoinFree := by
  have c1 : (encStart W n).CoinFree :=
    cf_seq2 (admission_cf ..) (cf_seq2 rfl (cf_seq2 (cf_keepP _) (cf_seq2 rfl
      (cf_seq2 (cf_rdN ..) (cf_seq2 (cf_keepP _) (cf_seq2 rfl rfl))))))
  have c2 (b : Bool) : (Prog.map ep (prepare p b W)).CoinFree :=
    coinFree_mapP _ (ElGamalE.cf_progA ..)
  have c3 : finishLocal.CoinFree := cf_seq2 rfl (cf_seq2 rfl (cf_seq2 rfl (cf_keepP _)))
  have c4 : (finishFwd W lim).CoinFree := cf_seq2 rfl (cf_seq2 rfl (cf_seq2 (cf_frmN ..)
    (cf_seq2 (NumberKit.coinFree_emitW ..) (cf_keepP _))))
  exact cf_seq2 c1 (cf_seq2 (cf_ifBit' (c2 true) (c2 false)) (cf_ifBlank' (cf_keepP _)
    (cf_ifBlank' (cf_keepP _) (cf_ifBlank' c3 (cf_ifBit' c3 c4)))))

theorem encPrep_count (p : Params) (W n lim : ℕ) : pcount (encPrep p W n lim) ≤
    n * (8 * W + 9) + 160 * W + 4 * (paramsWord p).length + lim +
    2 * lookCount (ElGamalE.tblL p.msgLens) [] + 650 := by
  have k1 := pcount_keepP [2,34,39]
  have k2 := pcount_keepP [2,31,34,39]
  have k3 := pcount_keepP [2,28,40]
  have k4 := pcount_keepP [2,29,36]
  have k5 := pcount_keepP [2]
  simp only [encPrep,encStart,encFinish,finishLocal,finishFwd,pcount,admission_count,pcount_rdN,
    pcount_frmN,DHM.pcount_emitW,List.length_replicate,mapped_count,prepare,ElGamalE.pcount_progA,
    length_frame]
  omega

end Foundations.PKE.HybridRelay
