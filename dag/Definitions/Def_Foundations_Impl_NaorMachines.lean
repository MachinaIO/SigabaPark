import Definitions.Def_Foundations_Impl_NaorHiding

/-! # Tape programs for Naor commitment
The deterministic PRG is a tape subroutine. It reads tape 2, replaces tape 3
with its output and preserves the caller's other tapes. The verifier reconstructs
the entire commitment/opening encoding and compares it to the bounded input. -/

namespace Foundations.NaorCommitment.Tapes
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib Turing MultiTapeTM
open Foundations.NumberKit Foundations.DHM

structure Generator (k n : ℕ) where
  fn : List Bool → List Bool
  body : Prog 9
  lf : body.LoopFree
  cf : body.CoinFree
  wf : body.WF
  width : ∀ s, s.length = k → (fn s).length = n
  eval : ∀ s : Store 9, (s 2).length = k → run body s = Function.update s 3 (fn (s 2))

def maskP : Prog 9 := .ifBit 5 (.prim (.carry OTP.xorOp 3 4)) (Prog.nop 3)

def emitPair (k n : ℕ) : Prog 9 :=
  frameMoveN 1 3 n ⨾ .prim (.snoc 1 false) ⨾ frameMoveN 1 2 k ⨾ .prim (.snoc 1 false)

def front (pw n : ℕ) : Prog 9 :=
  dropN 0 (2*pw+1) ⨾ unframeN 4 0 n ⨾ unframeN 5 0 1

def commitP {k n} (g : Generator k n) (pw : ℕ) : Prog 9 :=
  front pw n ⨾ coinsP 2 8 k ⨾ g.body ⨾ maskP ⨾ emitPair k n

/-- Reads the data bits of a frame of known width, padding missing bits with zero. -/
def readSeed : ℕ → Prog 9
  | 0 => Prog.nop 2
  | k+1 => .prim (.tail 0) ⨾ .ifBit 0 (.prim (.snoc 2 true)) (.prim (.snoc 2 false)) ⨾
            .prim (.tail 0) ⨾ readSeed k

def extract : ℕ → List Bool → List Bool
  | 0, _ => []
  | k+1, w => w.tail.headD false :: extract k w.tail.tail

@[simp] theorem extract_length (k : ℕ) (w : List Bool) : (extract k w).length = k := by
  induction k generalizing w <;> simp [extract, *]

theorem extract_frame (u rest : List Bool) : extract u.length (frame u ++ rest) = u := by
  induction u with
  | nil => rfl
  | cons b t ih => simpa [extract,frame,frameBody] using congrArg (List.cons b) ih

theorem run_read (k : ℕ) (s : Store 9) : run (readSeed k) s =
    Function.update (Function.update s 0 ((s 0).drop (2*k))) 2 (s 2 ++ extract k (s 0)) := by
  induction k generalizing s with
  | zero => simp [readSeed,extract]
  | succ k ih =>
    simp only [readSeed,run_seq,run_ifBit,run_prim,Prim.apply,ih,extract]
    cases he : hd (s 0).tail <;>
      simp [he,hd,Function.update_apply,List.drop_succ_cons,
        List.drop_drop,Nat.mul_add,List.append_assoc,show 1+1+2*k = 2*k+2 by omega] <;>
      funext z <;> by_cases h0 : z = 0 <;> by_cases h2 : z = 2 <;>
      simp_all [hd,List.drop_drop,Function.update_apply,List.append_assoc,Nat.add_comm] <;> omega

def verifyP {k n} (g : Generator k n) (pw : ℕ) : Prog 9 :=
  front pw n ⨾ .prim (.copy 6 0) ⨾ dropN 0 (2*n+1) ⨾ readSeed k ⨾
    g.body ⨾ maskP ⨾ emitPair k n ⨾ .prim (.eq 1 6 7) ⨾ .prim (.clear 1) ⨾
    .ifBit 7 (emitW 1 (encodeTuple [[true]])) (Prog.nop 1)

theorem prefix_run (pw r : List Bool) (b : Bool) (t : List Bool) (s : Store 9)
    (h : s 0 = frame pw ++ (frame r ++ (frame [b] ++ t))) :
    run (front pw.length r.length) s =
    Function.update (Function.update (Function.update s 4 (s 4 ++ r)) 5 (s 5 ++ [b])) 0 t := by
  simp only [front,run_seq,run_dropN]
  have ep := Prog.length_frame pw
  rw [run_unframeN (by decide : (4:Fin 9) ≠ 0) r (frame [b] ++ t) _ (by simp only [Function.update_self,h,← ep,List.drop_left]),
      show 1 = [b].length from rfl,run_unframeN (by decide : (5:Fin 9) ≠ 0) [b] t _ (by simp)]
  funext i
  by_cases h0 : i=0 <;> by_cases h4 : i=4 <;> by_cases h5 : i=5 <;>
    simp_all [Function.update_apply]

theorem mask_run (s : Store 9) (b : Bool) (hb : s 5 = [b]) :
    run maskP s = Function.update s 3 (mask (s 4) b (s 3)) := by
  cases b <;> simp [maskP,run_ifBit,hb,hd,mask,run_prim,Prim.apply,OTP.xorWord]

theorem emit_run (s : Store 9) :
    run (emitPair (s 2).length (s 3).length) s 1 = s 1 ++ encodeTuple [s 3,s 2] := by
  simp [emitPair,run_seq,run_frameMoveN (by decide : (1:Fin 9) ≠ 3),
    run_frameMoveN (by decide : (1:Fin 9) ≠ 2),run_prim,Prim.apply,
    encodeTuple_cons,encodeTuple_nil,frame_eq,List.append_assoc,Function.update_apply]

def remCap (n k : ℕ) := 2*n+2*k+2
def frontLen (pw n : ℕ) := (2*pw+1)+(2*n+1)+3

theorem pair_len (c s : List Bool) : (encodeTuple [c,s]).length = remCap c.length s.length := by
  simp [remCap,encodeTuple_cons,encodeTuple_nil,Prog.length_frame]
  omega

theorem front_len (pw r : List Bool) (b : Bool) :
    (frame pw ++ (frame r ++ frame [b])).length = frontLen pw.length r.length := by
  simp [frontLen,Prog.length_frame,Nat.add_assoc]

theorem take_eq_full {a : ℕ} {x y : List Bool} (hy : y.length = a) :
    x.take (a+1) = y ↔ x = y := by
  constructor
  · intro h
    have he := congrArg List.length h
    simp [hy] at he
    rwa [List.take_of_length_le (by omega)] at h
  · rintro rfl
    exact List.take_of_length_le (by omega)

/-- All opening and commitment lengths are allowed on adversarial verification inputs. -/
theorem check_word {k n} (g : Generator k n) (r c s : List Bool) (b : Bool) :
    let x := (encodeTuple [c,s]).take (remCap n k+1)
    let u := extract k (x.drop (2*n+1))
    x = encodeTuple [mask r b (g.fn u),u] ↔ s.length = k ∧ c = value g.fn r b s := by
  dsimp only
  let x := (encodeTuple [c,s]).take (remCap n k+1)
  let u := extract k (x.drop (2*n+1))
  have hu : u.length = k := extract_length _ _
  have hw : (mask r b (g.fn u)).length = n := by cases b <;> simp [mask,g.width u hu]
  rw [take_eq_full (by rw [pair_len,show (mask r b (g.fn u)).length = n from hw,hu])]
  constructor
  · intro he
    have hi := encodeTuple_injective he
    change [c,s] = [mask r b (g.fn u),u] at hi
    simp only [List.cons.injEq,and_true] at hi
    exact ⟨by rw [hi.2,hu],
      by rw [hi.1,hi.2]; rfl⟩
  · rintro ⟨hs,hc⟩
    have hc' : c.length = n := by rw [hc]; cases b <;> simp [value,g.width s hs]
    have hl : (encodeTuple [c,s]).length ≤ remCap n k+1 := by rw [pair_len,hc',hs]; omega
    have he : u = s := by
      dsimp [u,x]
      rw [List.take_of_length_le hl]
      simp only [encodeTuple_cons,encodeTuple_nil,List.append_nil]
      rw [← show (frame c).length = 2*n+1 by simp [Prog.length_frame,hc'],
        List.drop_left,← hs]
      simpa using extract_frame s []
    change encodeTuple [c,s] = encodeTuple [mask r b (g.fn u),u]
    rw [he,hc]
    rfl

private theorem read_lf (k : ℕ) : (readSeed k).LoopFree := by
  induction k with
  | zero => trivial
  | succ k ih => exact ⟨trivial,⟨trivial,trivial⟩,trivial,ih⟩

private theorem read_wf (k : ℕ) : (readSeed k).WF := by
  induction k with
  | zero => trivial
  | succ k ih => exact ⟨trivial,⟨trivial,trivial⟩,trivial,ih⟩

private theorem read_cf (k : ℕ) : (readSeed k).CoinFree := by
  induction k with
  | zero => rfl
  | succ k ih => simpa [readSeed,CoinFree,coinFreeB] using ih

private theorem read_count (k : ℕ) : pcount (readSeed k) = 5*k+1 := by
  induction k with
  | zero => rfl
  | succ k ih => simp [readSeed,pcount,ih]; omega

private theorem front_wf (p n : ℕ) : (front p n).WF :=
  ⟨wf_dropN _ _,wf_unframeN _ _ _,wf_unframeN _ _ _⟩
private theorem front_cf (p n : ℕ) : (front p n).CoinFree := by
  simpa [front,CoinFree,coinFreeB] using And.intro (coinFree_dropN (0:Fin 9) (2*p+1))
    (And.intro (cf_unframeN (4:Fin 9) 0 n) (cf_unframeN (5:Fin 9) 0 1))
private theorem emit_wf (k n : ℕ) : (emitPair k n).WF :=
  ⟨wf_frameMoveN _ _ _,trivial,wf_frameMoveN _ _ _,trivial⟩
private theorem emit_cf (k n : ℕ) : (emitPair k n).CoinFree := by
  simpa [emitPair,CoinFree,coinFreeB] using
    And.intro (coinFree_frameMoveN (1:Fin 9) 3 n) (coinFree_frameMoveN (1:Fin 9) 2 k)
private theorem tail_cf {k n} (g : Generator k n) : (g.body ⨾ maskP ⨾ emitPair k n).CoinFree := by
  simpa [CoinFree,coinFreeB,maskP,Prog.nop] using And.intro g.cf (emit_cf k n)
private theorem commit_wf {k n} (g : Generator k n) (pw : ℕ) : (commitP g pw).WF :=
  ⟨front_wf _ _,wf_coinsP _ _ _,g.wf,⟨trivial,trivial⟩,emit_wf _ _⟩
private theorem verify_wf {k n} (g : Generator k n) (pw : ℕ) : (verifyP g pw).WF :=
  ⟨front_wf _ _,trivial,wf_dropN _ _,read_wf _,g.wf,⟨trivial,trivial⟩,emit_wf _ _,
    trivial,trivial,⟨wf_emitW _ _,trivial⟩⟩
private theorem verify_cf {k n} (g : Generator k n) (pw : ℕ) : (verifyP g pw).CoinFree := by
  simpa [verifyP,CoinFree,coinFreeB,maskP,emitW,Prog.nop] using
    And.intro (front_cf pw n) (And.intro (coinFree_dropN (0:Fin 9) (2*n+1))
      (And.intro (read_cf k) (And.intro g.cf (And.intro (emit_cf k n)
        (coinFree_emitW (1:Fin 9) (encodeTuple [[true]]))))))

noncomputable def commitM {k n} (g : Generator k n) (p : ℕ) :=
  (XProg.prog (commitP g p)).toMachineB 0 1 (frontLen p n)
noncomputable def verifyM {k n} (g : Generator k n) (p : ℕ) :=
  (XProg.prog (verifyP g p)).toMachineB 0 1 (frontLen p n + remCap n k)

private theorem tail_run {k n} (g : Generator k n) (s : Store 9) (u r : List Bool) (b : Bool)
    (h2 : s 2 = u) (h4 : s 4 = r) (h5 : s 5 = [b]) (hu : u.length = k) :
    run (g.body ⨾ maskP ⨾ emitPair k n) s 1 = s 1 ++ encodeTuple [value g.fn r b u,u] := by
  have hgu := g.width u hu
  rw [run_seq,g.eval s (by rw [h2,hu]),run_seq,mask_run _ b (by simp [h5])]
  let t := Function.update (Function.update s 3 (g.fn (s 2))) 3 (mask (s 4) b (g.fn (s 2)))
  have h₁ : t 1 = s 1 := by simp [t]
  have h₂ : t 2 = u := by simp [t,h2]
  have h₃ : t 3 = value g.fn r b u := by simp [t,h2,h4,mask,value]
  have h₃l : (t 3).length = n := by rw [h₃]; cases b <;> simp [value,hgu]
  change run (emitPair k n) t 1 = _
  have e := emit_run t
  rw [(congrArg List.length h₂).trans hu,h₃l,h₁,h₂,h₃] at e
  exact e

theorem commit_run {k n} (g : Generator k n) (pw r : List Bool) (b : Bool) (hr : r.length = n) :
    (commitM g pw.length).run (encodeTuple [pw,r,[b]]) =
      (uniformWord k).map (fun u => encodeTuple [value g.fn r b u,u]) := by
  subst n
  let w := encodeTuple [pw,r,[b]]
  let s := inputStore (0:Fin 9) w
  let t := run (front pw.length r.length) s
  have ht := prefix_run pw r b [] s (by simp [s,inputStore,w,encodeTuple_cons,encodeTuple_nil])
  have tf (i : Fin 9) := congrFun ht i
  have hl : w.length = frontLen pw.length r.length := by
    simpa [w,encodeTuple_cons,encodeTuple_nil] using front_len pw r b
  rw [commitM,XProg.run_toMachineB (.prog (commitP g pw.length)) (commit_wf g pw.length) ]
  change ((commitP g pw.length).law (inputStore 0 (w.take _))).map _ = _
  rw [List.take_of_length_le (by omega)]
  change ((commitP g pw.length).law s).map _ = _
  rw [commitP,law_seq,law_eq_run_of_coinFree _ (front_cf _ _),PMF.pure_bind]
  change ((coinsP 2 8 k ⨾ g.body ⨾ maskP ⨾ emitPair k r.length).law t).map _ = _
  rw [law_seq,law_coinsP (by decide) _ t (by simpa [t,s,inputStore] using tf 8),
    PMF.bind_map,PMF.map_bind]
  rw [← PMF.bind_pure_comp]
  apply Probability.PMF.bind_congr_on_support
  intro u hu
  simp only [Function.comp_apply]
  rw [law_eq_run_of_coinFree _ (tail_cf g),PMF.pure_map]
  congr 1
  have hz : t 2 = [] := by simpa [t,s,inputStore] using tf 2
  rw [tail_run g _ u r b (by simp [hz]) (by simpa [t,s,inputStore] using tf 4)
    (by simpa [t,s,inputStore] using tf 5) (BitString.length_of_mem_support_uniformList hu)]
  have h1 : t 1 = [] := by simpa [t,s,inputStore] using tf 1
  simp [h1]

private theorem emit_preserves (s : Store 9) (k n : ℕ) : run (emitPair k n) s 6 = s 6 := by
  have keep (i : Fin 9) (hi : i ≠ 6) (m : ℕ) (a : Store 9) :
      run (frameMoveN 1 i m) a 6 = a 6 := by
    induction m generalizing a with
    | zero => simp [frameMoveN]
    | succ m ih => simp [frameMoveN,run_seq,ih,run_prim,Prim.apply,Ne.symm hi]
  simp [emitPair,run_seq,run_prim,Prim.apply,keep 2 (by decide),keep 3 (by decide)]

theorem verify_run {k n} (g : Generator k n) (pw r c u : List Bool) (b : Bool) (hr : r.length = n) :
    (verifyM g pw.length).run (encodeTuple [pw,r,[b],c,u]) = PMF.pure
      (if u.length = k ∧ c = value g.fn r b u then encodeTuple [[true]] else []) := by
  subst n
  let rem := (encodeTuple [c,u]).take (remCap r.length k+1)
  let s := inputStore (0:Fin 9) (frame pw ++ (frame r ++ (frame [b] ++ rem)))
  have ht : (encodeTuple [pw,r,[b],c,u]).take (frontLen pw.length r.length + remCap r.length k + 1) = s 0 := by
    let f := frame pw ++ (frame r ++ frame [b])
    have hf : f.length = frontLen pw.length r.length := front_len pw r b
    have hf' : encodeTuple [pw,r,[b],c,u] = f ++ encodeTuple [c,u] := by
      simp [f,encodeTuple_cons,List.append_assoc]
    have hs' : s 0 = f ++ rem := by simp [s,inputStore,f,List.append_assoc]
    rw [hf',hs']
    rw [Nat.add_assoc,← hf,List.take_append, List.take_of_length_le (by omega), Nat.add_sub_cancel_left]
  have hfront := prefix_run pw r b rem s (by simp [s,inputStore])
  let v := extract k (rem.drop (2*r.length+1))
  let init := Function.update (Function.update (Function.update s 4 (s 4 ++ r)) 5 (s 5 ++ [b])) 0 rem
  let copied := Function.update init 6 rem
  let t := run (readSeed k) (Function.update copied 0 (rem.drop (2*r.length+1)))
  have t_eq := run_read k (Function.update copied 0 (rem.drop (2*r.length+1)))
  have ht2 : t 2 = v := by simp [t_eq,t,run_read,v,copied,init,s,inputStore]
  have ht4 : t 4 = r := by simp [t,run_read,copied,init,s,inputStore]
  have ht5 : t 5 = [b] := by simp [t,run_read,copied,init,s,inputStore]
  have ht6 : t 6 = rem := by simp [t,run_read,copied]
  have ht1 : t 1 = [] := by simp [t,run_read,copied,init,s,inputStore]
  have hv : v.length = k := extract_length _ _
  let e := run (emitPair k r.length) (run maskP (run g.body t))
  have he1 : e 1 = encodeTuple [value g.fn r b v,v] := by
    simpa only [run_seq,ht1,List.nil_append] using tail_run g t v r b ht2 ht4 ht5 hv
  have he6 : e 6 = rem := by
    unfold e
    rw [emit_preserves,g.eval t (by rw [ht2,hv]),mask_run _ b (by simpa using ht5)]
    simpa using ht6
  have hc := check_word g r c u b
  change rem = encodeTuple [value g.fn r b v,v] ↔ _ at hc
  rw [verifyM,XProg.run_toMachineB (.prog (verifyP g pw.length)) (verify_wf g pw.length),ht]
  change ((verifyP g pw.length).law s).map _ = _
  rw [law_eq_run_of_coinFree _ (verify_cf g _),PMF.pure_map]
  congr 1
  simp only [verifyP,run_seq,hfront,run_prim,Prim.apply,run_dropN]
  change run (.ifBit 7 (emitW 1 (encodeTuple [[true]])) (Prog.nop 1))
    (Function.update (Function.update e 7 [decide (e 1 = e 6)]) 1 []) 1 = _
  by_cases hp : u.length = k ∧ c = value g.fn r b u
  · have eqv := (hc.mpr hp).symm
    simp [hp,he1,he6,eqv,run_ifBit,hd,run_emitW]
  · have neq : encodeTuple [value g.fn r b v,v] ≠ rem := fun x => hp (hc.mp x.symm)
    simp [hp,he1,he6,neq,run_ifBit,hd]

noncomputable def impl {k n} (g : Generator k n) (sec : ℕ) : Impl Commitment.sig where
  machine i := if i = Commitment.Alg.setup then CRCombiner.setupM n else
    if i = Commitment.Alg.commit then commitM g (Commitment.paramsWord (params sec)).length
    else verifyM g (Commitment.paramsWord (params sec)).length
  deterministic i hi := by
    split
    · rename_i h
      subst i
      contradiction
    · split
      · rename_i h; subst i; contradiction
      · exact XProg.deterministic_toMachineB (.prog (verifyP g (Commitment.paramsWord (params sec)).length)) (verify_cf g (Commitment.paramsWord (params sec)).length) _ _ _

private theorem empty_decoding : decodeTuple 1 [] = [[]] := by
  unfold decodeTuple
  split_ifs with h
  · exfalso
    obtain ⟨xs, hl, he⟩ := h
    obtain ⟨a, rfl⟩ := List.length_eq_one_iff.mp hl
    have := congrArg List.length he
    rw [Prog.encodeTuple_single, Prog.length_frame] at this
    simp at this
  · rfl

theorem laws {k n} (g : Generator k n) (sec : ℕ) : Laws sec k n g.fn (impl g sec) where
  width := g.width
  setup := by
    simp only [Commitment.setup,out1,Impl.run,impl,ite_true,CRCombiner.setup_run,PMF.map_comp]
    conv_rhs => rw [← PMF.map_id (uniformWord n)]
    congr 1
    funext r
    change (decodeTuple 1 (encodeTuple [r])).getD 0 [] = r
    rw [show 1 = [r].length from rfl,decodeTuple_encodeTuple]
    rfl
  commit r b hr := by
    simp only [Commitment.commit,out2,Impl.run,impl,show Commitment.Alg.commit ≠ Commitment.Alg.setup by decide,
      ite_false,ite_true,commit_run g _ r b hr,PMF.map_comp]
    congr 1
    funext u
    change ((decodeTuple 2 (encodeTuple [value g.fn r b u,u])).getD 0 [],
      (decodeTuple 2 (encodeTuple [value g.fn r b u,u])).getD 1 []) = _
    rw [show 2 = [value g.fn r b u,u].length from rfl,decodeTuple_encodeTuple]
    rfl
  verify r c u b hr := by
    simp only [Commitment.verify,out1,Impl.run,impl,show Commitment.Alg.verify ≠ Commitment.Alg.setup by decide,
      show Commitment.Alg.verify ≠ Commitment.Alg.commit by decide,ite_false,verify_run g _ r c u b hr,
      PMF.pure_map]
    by_cases h : u.length = k ∧ c = value g.fn r b u
    · simp only [h,ite_true,decide_true]
      change PMF.pure (decide ((decodeTuple [[true]].length (encodeTuple [[true]])).getD 0 [] = encBit true)) = _
      rw [decodeTuple_encodeTuple]
      rfl
    · simp only [h,ite_false,decide_false]
      change PMF.pure (decide ((decodeTuple 1 []).getD 0 [] = encBit true)) = _
      rw [empty_decoding]
      rfl

private theorem front_lf (p n : ℕ) : (front p n).LoopFree :=
  ⟨lf_dropN _ _,lf_unframeN _ _ _,lf_unframeN _ _ _⟩
private theorem emit_lf (k n : ℕ) : (emitPair k n).LoopFree :=
  ⟨lf_frameMoveN _ _ _,trivial,lf_frameMoveN _ _ _,trivial⟩

def frontCount (p n : ℕ) := (2*p+2)+(3*n+1)+4
def emitCount (k n : ℕ) := 3*n+1+1+(3*k+1)+1
def commitCount (p k n G : ℕ) := frontCount p n + (3*k+1) + G + 3 + emitCount k n
def verifyCount (p k n G : ℕ) := frontCount p n + 1+(2*n+2)+(5*k+1)+G+3+emitCount k n+1+1+6

private theorem counts {k n} (g : Generator k n) (p : ℕ) :
    pcount (commitP g p) = commitCount p k n (pcount g.body) ∧
    pcount (verifyP g p) = verifyCount p k n (pcount g.body) := by
  simp [commitP,verifyP,pcount,front,maskP,emitPair,Prog.nop,DHM.pcount_dropN,pcount_unframeN,
    pcount_coinsP,pcount_frameMoveN,pcount_emitW,read_count,commitCount,verifyCount,frontCount,
    emitCount,encodeTuple_cons,encodeTuple_nil,Prog.length_frame] <;> omega

/-- Fixed nine-tape compiler bound, including the bounded loader. -/
def compiledBound (cap N : ℕ) :=
  let S := 60*N+cap+5
  progClock (cap+1) N + 6*S*3^9*(40+S)

theorem compile_cost (P : Prog 9) (lf : P.LoopFree) (cap : ℕ) :
    ((XProg.prog P).toMachineB 0 1 cap).cost ≤ compiledBound cap (pcount P) := by
  let N := pcount P
  let L := cap+1
  let ℓ := Prog.inputBound (0:Fin 9) L
  have hl : ∀ i, ℓ i ≤ L := by intro i; by_cases h : i = 0 <;> simp [ℓ,inputBound,h]
  have ht : timeBoundT P ℓ ≤ N*(2*(L+N)+5) := timeBoundT_le_pcount P lf ℓ hl
  have hb : lenBoundT P ℓ (1:Fin 9) ≤ L+N :=
    ((lenBoundT_mono P hl 1).trans (lenBoundT_const_le P _ 1)).trans (lenBound_le_pcount P lf _)
  have hs : P.size ≤ 60*N := size_le_of_loopFree lf
  have hz : Nat.size (P.size+(cap+3)+2) ≤ P.size+(cap+3)+2 :=
    Nat.size_le.mpr Nat.lt_two_pow_self
  apply Nat.add_le_add
  · change (2*L+2) + timeBoundT P ℓ + (2*lenBoundT P ℓ 1+2) ≤ progClock L N
    unfold progClock primTime
    rw [Nat.mul_add 2 L N] at ht
    omega
  · rw [XProg.descLen_toMachineB,XProg.card_state]
    simp only [XProg.size,pow_zero,mul_one,Machine.entryBits,Nat.size_zero,Nat.mul_zero,Nat.add_zero]
    change 6*(P.size+(cap+3)+2)*3^9*(40+Nat.size (P.size+(cap+3)+2)) ≤
      6*(60*N+cap+5)*3^9*(40+(60*N+cap+5))
    have bound : P.size+(cap+3)+2 ≤ 60*N+cap+5 := by omega
    exact Nat.mul_le_mul (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ bound))
      (Nat.add_le_add_left (hz.trans bound) _)

def jointBound (pw k n G : ℕ) := CRCombiner.setupBound n +
  compiledBound (frontLen pw n) (commitCount pw k n G) +
  compiledBound (frontLen pw n + remCap n k) (verifyCount pw k n G)

theorem joint_cost {k n} (g : Generator k n) (sec : ℕ) :
    Commitment.cost (impl g sec) ≤ jointBound (Commitment.paramsWord (params sec)).length k n
      (pcount g.body) := by
  let p := (Commitment.paramsWord (params sec)).length
  have hc := compile_cost (commitP g p) ⟨front_lf _ _,lf_coinsP _ _ _,g.lf,⟨trivial,trivial⟩,
    emit_lf _ _⟩ (frontLen p n)
  have hv := compile_cost (verifyP g p) ⟨front_lf _ _,trivial,lf_dropN _ _,read_lf _,g.lf,
    ⟨trivial,trivial⟩,emit_lf _ _,trivial,trivial,⟨lf_emitW _ _,trivial⟩⟩ (frontLen p n+remCap n k)
  rw [(counts g p).1] at hc
  rw [(counts g p).2] at hv
  have ha := Nat.add_le_add (Nat.add_le_add (CRCombiner.setup_cost n) hc) hv
  change Commitment.cost (impl g sec) ≤ jointBound p k n _
  apply le_trans (le_of_eq ?_) ha
  change _ = (CRCombiner.setupM n).cost + (commitM g p).cost + (verifyM g p).cost
  simp [Commitment.cost,impl,Commitment.Alg.setup,Commitment.Alg.commit,Commitment.Alg.verify,
    Machine.cost,p,Nat.add_comm,Nat.add_assoc,Nat.add_left_comm]

/-- The same deterministic tape subroutine is exposed as a standard PRG algorithm. -/
def sourceP (p : PRG.Params) (g : Generator p.seedLen p.outLen) : Prog 9 :=
  dropN 0 (2*(PRG.paramsWord p).length+1) ⨾ unframeN 2 0 p.seedLen ⨾ g.body ⨾
  frameMoveN 1 3 p.outLen ⨾ .prim (.snoc 1 false)

def sourceCap (p : PRG.Params) := 2*(PRG.paramsWord p).length+2*p.seedLen+2

noncomputable def source (p : PRG.Params) (g : Generator p.seedLen p.outLen) : Impl PRG.sig where
  machine _ := (XProg.prog (sourceP p g)).toMachineB 0 1 (sourceCap p)
  deterministic _ _ := by
    apply XProg.deterministic_toMachineB
    change (sourceP p g).CoinFree
    simpa [sourceP,CoinFree,coinFreeB] using
      And.intro (coinFree_dropN (0:Fin 9) (2*(PRG.paramsWord p).length+1))
        (And.intro (cf_unframeN (2:Fin 9) 0 p.seedLen)
          (And.intro g.cf (coinFree_frameMoveN (1:Fin 9) 3 p.outLen)))

theorem source_eval (p : PRG.Params) (g : Generator p.seedLen p.outLen) (s : List Bool)
    (hs : s.length = p.seedLen) : PRG.gen p (source p g) s = PMF.pure (g.fn s) := by
  let w := encodeTuple [PRG.paramsWord p,s]
  have hl : w.length ≤ sourceCap p + 1 := by
    simp [w,sourceCap,encodeTuple_cons,encodeTuple_nil,Prog.length_frame,hs]; omega
  let t := inputStore (0:Fin 9) w
  have wf : (sourceP p g).WF :=
    ⟨wf_dropN _ _,wf_unframeN _ _ _,g.wf,wf_frameMoveN _ _ _,trivial⟩
  have cf : (sourceP p g).CoinFree := by
    simpa [sourceP,CoinFree,coinFreeB] using
      And.intro (coinFree_dropN (0:Fin 9) (2*(PRG.paramsWord p).length+1))
        (And.intro (cf_unframeN (2:Fin 9) 0 p.seedLen)
          (And.intro g.cf (coinFree_frameMoveN (1:Fin 9) 3 p.outLen)))
  have raw : ((source p g).machine PRG.Alg.gen).run w = PMF.pure (encodeTuple [g.fn s]) := by
    change ((XProg.prog (sourceP p g)).toMachineB 0 1 (sourceCap p)).run w = _
    rw [XProg.run_toMachineB (.prog (sourceP p g)) wf,List.take_of_length_le hl]
    change ((sourceP p g).law t).map _ = _
    rw [law_eq_run_of_coinFree _ cf,PMF.pure_map]
    congr 1
    have h0 : (t 0).drop (2*(PRG.paramsWord p).length+1) = frame s ++ [] := by
      simp only [t,inputStore,Function.update_self,ite_true,w,encodeTuple_cons,encodeTuple_nil,← Prog.length_frame,List.drop_left]
    rw [sourceP,run_seq,run_dropN,run_seq,
      show unframeN (2:Fin 9) 0 p.seedLen = unframeN 2 0 s.length by rw [hs],
      run_unframeN (by decide) s [] _ (by simp [h0])]
    let v := Function.update (Function.update (Function.update t 0 (frame s ++ [])) 2 s) 0 []
    have h2 : v 2 = s := by simp [v]
    change _ = encodeTuple [g.fn s]
    simp only [h0,Function.update_of_ne (by decide : (2:Fin 9) ≠ 0)]
    have hnil : t 2 = [] := by simp [t,inputStore]
    rw [hnil,List.nil_append]
    change run (g.body ⨾ _) v 1 = _
    rw [run_seq,g.eval v (by rw [h2,hs]),run_seq,run_frameMoveN (by decide : (1:Fin 9) ≠ 3) _ _
      (by simp [h2,g.width s hs])]
    simp [run_prim,Prim.apply,h2,v,t,inputStore,encodeTuple_single,frame_eq,
      List.take_of_length_le (g.width s hs).le]
  unfold PRG.gen out1 Impl.run
  change (( ((source p g).machine PRG.Alg.gen).run w).map _).map _ = _
  rw [raw,PMF.pure_map,PMF.pure_map]
  change PMF.pure ((decodeTuple [g.fn s].length (encodeTuple [g.fn s])).getD 0 []) = _
  rw [decodeTuple_encodeTuple]
  rfl

end Foundations.NaorCommitment.Tapes
