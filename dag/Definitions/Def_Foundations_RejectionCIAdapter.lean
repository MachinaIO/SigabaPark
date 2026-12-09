import Definitions.Def_Foundations_RejectionCIWrapper
import Definitions.Def_Foundations_RejectionCPACost

/-! Theorem 9.1, pp. 363–365. Compile the left-or-right pair interface to the
single plaintext interface of the actual CI challenger. Invalid pairs send
a fixed word strictly longer than every admitted length, including when
the empty plaintext is admitted. -/
namespace Foundations.RejectionCIAdapter
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib Turing MRoutine ElGamalM
open RejectionGuess
open RejectionForward (ports staged cap)

def invalid (p : Cipher.Params) : W := List.replicate (p.msgLens.sup id + 1) false

theorem invalid_length (p : Cipher.Params) : ¬ Cipher.IsMsg p (invalid p) := by
  intro h
  change (invalid p).length ∈ p.msgLens at h
  simp [invalid] at h
  have := Finset.le_sup (f := id) h
  change p.msgLens.sup id + 1 ≤ p.msgLens.sup id at this
  omega

noncomputable def host {σ : Type} (p : Cipher.Params) (b : Bool) (O : Fin 1 × W → StateT σ PMF W) :
    Fin 1 × W → StateT σ PMF W := fun q => O (0,(CPACipher.lorPair p b q.2).getD (invalid p))

theorem none_empty (p : Cipher.Params) (b : Bool) : CPACipher.lorPair p b [] = none := by
  have he : decodeArgs 2 [] = none := by
    cases hh : decodeArgs 2 [] with
    | none => rfl
    | some xs =>
      have e := EtM.decodeArgs_some hh
      cases xs with
      | nil => simp at e
      | cons x xs => simp [Prog.encodeTuple_cons,MultiTapeTM.frame] at e
  simp [CPACipher.lorPair,he]

theorem lor_iff (p : Cipher.Params) (b : Bool) (q : W) :
    (CPACipher.lorPair p b q).isSome = RejectionAdmission.valid p q := by
  rw [RejectionAdmission.valid_eq]
  unfold CPACipher.lorPair
  split <;> simp
  split <;> simp

theorem valid_witness (p : Cipher.Params) (q : W) (hq : RejectionAdmission.valid p q = true) :
    ∃ l r, q = encodeTuple [l,r] ∧ Cipher.IsMsg p l ∧ Cipher.IsMsg p r ∧ l.length = r.length := by
  simp only [RejectionAdmission.valid,List.any_eq_true,Finset.mem_sort,RejectionAdmission.pair_spec] at hq
  obtain ⟨n,hn,l,r,hl,hr,h⟩ := hq
  exact ⟨l,r,h,(show l.length ∈ p.msgLens from hl ▸ hn),(show r.length ∈ p.msgLens from hr ▸ hn),hl.trans hr.symm⟩

def badPrep (p : Cipher.Params) (L : ℕ) : Prog 6 :=
  NumberKit.emitW 4 (MultiTapeTM.frame (invalid p) ++ List.replicate L true)

noncomputable def pre (p : Cipher.Params) (b : Bool) (Q L : ℕ) : Prog 6 :=
  RejectionAdmission.check false 1 1 p ⨾ .ifBit 4
    (.prim (.clear 4) ⨾ RejectionSelected.prepare b Q L) (badPrep p L)

def post : Prog 6 := .prim (.copy 1 3) ⨾ .prim (.clear 3) ⨾ .prim (.clear 4)

theorem lf (p : Cipher.Params) (b : Bool) (Q L : ℕ) : (pre p b Q L).LoopFree :=
  ⟨RejectionAdmission.check_lf ..,⟨trivial,RejectionSelected.lf ..⟩,DHM.lf_emitW ..⟩

theorem cf (p : Cipher.Params) (b : Bool) (Q L : ℕ) : (pre p b Q L).CoinFree := by
  simpa [pre,badPrep,CoinFree,coinFreeB] using And.intro
    (RejectionAdmission.check_cf false 1 1 p) (And.intro (RejectionSelected.cf b Q L)
      (NumberKit.coinFree_emitW (4:Fin 6) (MultiTapeTM.frame (invalid p) ++ List.replicate L true)))

theorem pre_run (p : Cipher.Params) (b : Bool) (Q L : ℕ) (q : W) (hq : q.length ≤ Q) :
    (pre p b Q L).run (Inline.layout (m := 3) q [] []) =
      staged q [] ((CPACipher.lorPair p b q).getD (invalid p)) L := by
  have he := RejectionAdmission.check_run false 1 1 p [] q (by simp)
  simp [RejectionAdmission.allow,RejectionAdmission.slots,Prog.encodeTuple_nil] at he
  rw [pre,run_seq,he,run_ifBit]
  cases hv : RejectionAdmission.valid p q with
  | false =>
    have hn : CPACipher.lorPair p b q = none := by
      have h := lor_iff p b q
      cases e : CPACipher.lorPair p b q <;> simp_all
    simp only [RejectionAdmission.checked,Function.update_self,Bool.false_eq_true,ite_false,
      hd,List.headD_nil,hn,Option.getD_none,badPrep,NumberKit.run_emitW]
    funext i; fin_cases i <;> simp [staged,Inline.layout]
  | true =>
    obtain ⟨l,r,rfl,hl,hr,hlr⟩ := valid_witness p q hv
    rw [CPACipher.lorPair_encodeTuple p b l r hl hr hlr]
    have sz := hq
    simp [Prog.encodeTuple_cons,Prog.encodeTuple_nil,Prog.length_frame] at sz
    simp only [RejectionAdmission.checked,Function.update_self,ite_true,hd,List.headD_cons,run_seq,run_prim]
    have eq : (Prim.clear (4:Fin 6)).apply
        (Function.update (Inline.layout (m := 3) (encodeTuple [l,r]) [] []) 4 [true]) =
          Inline.layout (m := 3) (encodeTuple [l,r]) [] [] := by
      funext i; fin_cases i <;> simp [Prim.apply,Inline.layout]
    rw [eq]
    exact RejectionSelected.run_prepare b Q L l r [] (by omega) (by omega)

theorem post_run (q req c : W) (L : ℕ) :
    post.run (Function.update (staged q [] req L) 3 c) = Inline.layout (m := 3) q c [] := by
  funext i; fin_cases i <;> simp [post,staged,run_seq,run_prim,Prim.apply,Inline.layout]

def bound (p : Cipher.Params) (Q : ℕ) := max Q (invalid p).length
noncomputable def clock (p : Cipher.Params) (b : Bool) (Q L : ℕ) :=
  let N := bound p Q
  (pre p b Q L).timeBoundT (fun _ => cap N L 0) + queryTime N L + post.timeBoundT (fun _ => cap N L 0)

noncomputable def routine (p : Cipher.Params) (b : Bool) (Q L : ℕ) : Relay.FwdRoutine 6 1 :=
  seqQ (.prog (pre p b Q L)) 0 ports (.prog post) (clock p b Q L)

theorem raw {σ : Type} (O : Fin 1 × W → StateT σ PMF W) (p : Cipher.Params) (b : Bool)
    (Q L : ℕ) (q : W) (hq : q.length ≤ Q) :
    Relay.FwdRuns O (routine p b Q L) (Inline.layout (m := 3) q [] [])
      (fun u => (host p b O (0,q) u).map fun r => (Inline.layout q (r.1.take L) [],r.2)) := by
  let req := (CPACipher.lorPair p b q).getD (invalid p)
  let N := bound p Q
  let v := Inline.layout (m := 3) q [] []
  let z := staged q [] req L
  have hp : (XProg.prog (pre p b Q L)).law v = PMF.pure z := by
    simp [v,z,req,XProg.law,XProg.denote,denote_eq_run_of_coinFree _ (cf ..),pre_run _ _ _ _ _ hq]
  have hqN : q.length ≤ N := hq.trans (Nat.le_max_left ..)
  have hreq : req.length ≤ N := by
    cases hv : RejectionAdmission.valid p q with
    | true =>
      obtain ⟨l,r,rfl,hl,hr,hlr⟩ := valid_witness p q hv
      have h := hqN
      simp [Prog.encodeTuple_cons,Prog.encodeTuple_nil,Prog.length_frame] at h
      simp [req,CPACipher.lorPair_encodeTuple p b l r hl hr hlr]
      cases b <;> simp_all <;> omega
    | false =>
      have h := lor_iff p b q
      cases e : CPACipher.lorPair p b q <;> simp_all [req,N,bound]
  have fits : Fits v (fun _ => cap N L 0) := by intro i; fin_cases i <;> simp [v,Inline.layout,cap] <;> omega
  have mid (w : Store 6) (hw : w ∈ ((XProg.prog (pre p b Q L)).law v).support) : w = z := by simpa [hp] using hw
  have h := fwdRuns_seq_query O (.prog (pre p b Q L)) (wf_of_lf _ (lf ..)) (fun _ => cap N L 0)
    0 ports L N (fun _ => req) (.prog post) (wf_of_lf _ (by simp [post,LoopFree])) (fun _ => cap N L 0) v fits
    (by intro w hw; rw [mid w hw]; exact ⟨rfl,hreq,rfl,rfl⟩)
    (by intro w hw c hh i; rw [mid w hw]; fin_cases i <;>
        simp [z,staged,ports,tOut,Inline.layout,cap,MultiTapeTM.length_frame] <;> omega)
  convert h using 1 <;> try rfl
  funext u
  rw [hp,PMF.pure_bind,← PMF.bind_pure_comp]
  apply Cslib.Probability.PMF.bind_congr_on_support
  intro r hr
  simp only [Function.comp_apply,XProg.law,XProg.denote,denote_eq_run_of_coinFree _ (by rfl : post.CoinFree),
    ProbComp.eval_pure,PMF.pure_map]
  change PMF.pure _ = PMF.pure (post.run (Function.update z 3 (r.1.take L)),r.2)
  rw [show z = staged q [] req L from rfl,post_run]

theorem realizes {σ : Type} (O : Fin 1 × W → StateT σ PMF W) (p : Cipher.Params) (b : Bool)
    (Q L : ℕ) (q : W) (hq : q.length ≤ Q) (hc : ∀ req u r, r ∈ (O (0,req) u).support → r.1.length ≤ L) :
    Relay.FwdRuns O (routine p b Q L) (Inline.layout (m := 3) q [] [])
      (fun u => (host p b O (0,q) u).map fun r => (Inline.layout q r.1 [],r.2)) := by
  convert raw O p b Q L q hq using 1
  funext u
  apply Cslib.Probability.PMF.map_congr_on_support
  intro r hr
  rw [List.take_of_length_le (hc _ _ _ hr)]

end Foundations.RejectionCIAdapter
