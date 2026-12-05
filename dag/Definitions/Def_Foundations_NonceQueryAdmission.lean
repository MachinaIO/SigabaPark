import Definitions.Def_Foundations_RejectionCPACost
import Definitions.Def_Foundations_NonceCounterGame

/-! Bounded six-tape challenger admission for the native nonce query encoding. -/
namespace Foundations.NonceQueryAdmission
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib Turing MRoutine ElGamalM
open RejectionAdmission (Pattern cells acceptsPattern cells_spec test test_result test_cf test_lf test_pres)

def pattern (v n : ℕ) : Pattern :=
  cells n ++ [some false] ++ cells n ++ [some false] ++ cells v ++ [some false]

private theorem end_spec (rest : Pattern) (w : List Bool) :
    acceptsPattern (some false :: rest) w = true ↔ ∃ t, w = false :: t ∧ acceptsPattern rest t = true := by
  cases w with
  | nil => simp [acceptsPattern]
  | cons b bs => cases b <;> simp [acceptsPattern]

theorem spec (v n : ℕ) (w : List Bool) :
    acceptsPattern (pattern v n) w = true ↔ ∃ l r z : List Bool,
      l.length=n ∧ r.length=n ∧ z.length=v ∧ w=encodeTuple [l,r,z] := by
  simp only [pattern,List.append_assoc,List.cons_append,List.nil_append,cells_spec,end_spec]
  constructor
  · rintro ⟨l,_,hl,rfl,_,rfl,r,_,hr,rfl,_,rfl,z,_,hz,rfl,x,rfl,hx⟩
    have eq : x=[] := by simpa [acceptsPattern] using hx
    subst x
    exact ⟨l,r,z,hl,hr,hz,by simp [encodeTuple_cons,encodeTuple_nil,NumberKit.frame_eq,List.append_assoc]⟩
  · rintro ⟨l,r,z,hl,hr,hz,rfl⟩
    refine ⟨l,_,hl,?_,_,rfl,r,_,hr,rfl,_,rfl,z,_,hz,rfl,[],rfl,rfl⟩
    simp [encodeTuple_cons,encodeTuple_nil,NumberKit.frame_eq,List.append_assoc]

def search (v : ℕ) : List ℕ → Prog 6
  | [] => .prim (.clear 4)
  | n :: ns => .prim (.copy 3 0) ⨾ test (pattern v n) ⨾ .ifBit 4 (Prog.nop 4) (search v ns)

theorem search_result (v : ℕ) (ns : List ℕ) (s : Store 6) :
    (search v ns).run s 4 = if ns.any (fun n => acceptsPattern (pattern v n) (s 0)) then [true] else [] := by
  induction ns generalizing s with
  | nil => simp [search,run_prim,Prim.apply]
  | cons n ns ih =>
    let init :=  (Prim.copy 3 0).apply s
    let z := (test (pattern v n)).run init
    have h0 : z 0 = s 0 := (run_eq_of_preserves _ (test_cf _) (test_pres _ _ (by decide) (by decide)) init).trans
      (by simp [init,Prim.apply])
    have h4 : z 4 = if acceptsPattern (pattern v n) (s 0) then [true] else [] := by
      simpa [z,init,Prim.apply] using test_result (pattern v n) init
    change (if hd (z 4) then (Prog.nop 4).run z else (search v ns).run z) 4 = _
    cases hh : acceptsPattern (pattern v n) (s 0) <;> simp [h4,hh,hd,run_nop,ih,h0]

theorem search_lf (v : ℕ) (ns : List ℕ) : (search v ns).LoopFree := by
  induction ns with
  | nil => trivial
  | cons n ns ih => exact ⟨trivial,test_lf _, trivial,ih⟩

theorem search_cf (v : ℕ) (ns : List ℕ) : (search v ns).CoinFree := by
  induction ns with
  | nil => rfl
  | cons n ns ih =>
    simpa [search,CoinFree,coinFreeB,Prog.nop] using And.intro (test_cf (pattern v n)) ih

theorem search_pres (v : ℕ) (ns : List ℕ) (i : Fin 6) (h3 : i ≠ 3) (h4 : i ≠ 4) :
    (search v ns).Preserves i := by
  induction ns with
  | nil => simp [search,Preserves,Prim.writes,h4]
  | cons n ns ih => simp [search,Preserves,Prim.writes,h3,h4,test_pres _ _ h3 h4,Prog.nop,ih]

def approved (p : NonceCipher.Params) (q : List Bool) (cs : List (List Bool)) : Prop :=
  ∃ x y z : List Bool, q=encodeTuple [x,y,z] ∧ NonceCipher.IsMsg p x ∧
    x.length=y.length ∧ z.length=p.nonceLen ∧ z ∉ cs

def extract (W : ℕ) : Prog 6 :=
  .prim (.copy 3 0) ⨾ .prim (.clear 1) ⨾ rdN 1 3 5 W ⨾ .prim (.clear 1) ⨾
    rdN 1 3 5 W ⨾ .prim (.clear 1) ⨾ rdN 1 3 5 W

theorem extract_run (W : ℕ) (x y z : List Bool) (s : Store 6) (h0 : s 0=encodeTuple [x,y,z])
    (h5 : s 5=[]) (hx : x.length<W) (hy : y.length<W) (hz : z.length<W) :
    let a := (extract W).run s
    a 1=z ∧ a 2=s 2 ∧ a 5=[] := by
  let rd (a : Store 6) := run (rdN 1 3 5 W) (Function.update a 1 [])
  have step (a : Store 6) (u r : List Bool) (ha : a 3 = MultiTapeTM.frame u ++ r) (hd : a 5=[])
      (hu : u.length<W) : rd a = Function.update (Function.update (Function.update a 1 []) 1 u) 3 r := by
    dsimp only [rd]
    rw [run_rdN (by decide) (by decide) (by decide) u r W _ (by simpa using ha) (by simpa using hd) hu]
    simp
  let a := Function.update s 3 (s 0)
  change (rd (rd (rd a))) 1=z ∧ (rd (rd (rd a))) 2=s 2 ∧ (rd (rd (rd a))) 5=[]
  have e := step a x (encodeTuple [y,z]) (by simp [a,h0,encodeTuple_cons]) (by simp [a,h5]) hx
  have f := step (rd a) y (encodeTuple [z]) (by simp [e,encodeTuple_cons]) (by simp [e,a,h5]) hy
  have g := step (rd (rd a)) z [] (by simp [f,encodeTuple_cons,encodeTuple_nil]) (by rw [f,e];simp [a,h5]) hz
  rw [g,f,e];simp [a,h5]

def ns (p : NonceCipher.Params) := p.msgLens.sort (· ≤ ·)
def W (p : NonceCipher.Params) := p.msgLens.sup id+p.nonceLen+1

def check (p : NonceCipher.Params) (T : ℕ) : Prog 6 :=
  search p.nonceLen (ns p) ⨾ .ifBlank 4 (.prim (.clear 4))
    (extract (W p) ⨾ PKE.HybridRelay.scan (p.nonceLen+1) T ⨾
      .ifBlank 4 (.prim (.clear 4) ⨾ .prim (.cons 4 true)) (.prim (.clear 4)))

open Classical in
theorem law (p : NonceCipher.Params) (T : ℕ) (q : List Bool) (cs : List (List Bool))
    (hl : cs.length ≤ T) (hw : ∀ c∈cs,c.length=p.nonceLen) :
    let s := Inline.layout (m := 3) q [] (encodeTuple cs)
    (check p T).run s 4 = (if approved p q cs then [true] else []) := by
  classical
  intro s
  let c := (search p.nonceLen (ns p)).run s
  have keep (i : Fin 6) (h3 : i ≠ 3) (h4 : i ≠ 4) : c i=s i :=
    run_eq_of_preserves _ (search_cf ..) (search_pres _ _ _ h3 h4) _
  have c0 : c 0=q := (keep 0 (by decide) (by decide)).trans rfl
  have c2 : c 2=encodeTuple cs := (keep 2 (by decide) (by decide)).trans rfl
  have c5 : c 5=[] := (keep 5 (by decide) (by decide)).trans rfl
  let hit := (ns p).any fun n => acceptsPattern (pattern p.nonceLen n) q
  have h4 : c 4 = if hit then [true] else [] := search_result .. 
  change run (.ifBlank 4 _ _) c 4 = _
  by_cases h : hit
  · have found := h
    simp only [hit,List.any_eq_true,ns,Finset.mem_sort,spec] at found
    obtain ⟨n,hn,x,y,z,hx,hy,hz,hq⟩ := found
    have ha : approved p q cs ↔ z ∉ cs := by
      constructor
      · rintro ⟨a,b,w,he,_,_,_,hf⟩
        have ee := encodeTuple_injective (hq.symm.trans he)
        simp at ee
        exact ee.2.2.symm ▸ hf
      · exact fun hf => ⟨x,y,z,hq,(show x.length∈p.msgLens by simpa [hx] using hn),hx.trans hy.symm,hz,hf⟩
    have hlen : n ≤ p.msgLens.sup id := Finset.le_sup (f := id) hn
    let a := (extract (W p)).run c
    have hh := extract_run (W p) x y z c (c0.trans hq) c5 (by unfold W;omega) (by unfold W;omega) (by unfold W;omega)
    have out := PKE.HybridRelay.scan_result (p.nonceLen+1) T cs a hl (fun w hw' => by rw [hw w hw'];omega)
      (hh.2.1.trans c2) hh.2.2
    change _ = (if a 1 ∈ cs then _ else _) at out
    rw [show a 1=z from hh.1] at out
    rw [run_ifBlank,if_neg (by simp [h4,h]),run_seq,run_seq,run_ifBlank]
    dsimp only [a] at out
    rw [out]
    by_cases hm : z ∈ cs <;> simp [hm,ha,run_seq,run_prim,Prim.apply]
  · have no : ¬approved p q cs := by
      rintro ⟨x,y,z,rfl,hx,hy,hz,_⟩
      apply h
      change (List.any _ _) = true
      simp only [List.any_eq_true,ns,Finset.mem_sort,spec]
      exact ⟨x.length,hx,x,y,z,rfl,hy.symm,hz,rfl⟩
    simp [run_ifBlank,h4,h,no,run_prim,Prim.apply]

def load (B : ℕ) : Prog 6 :=
  rdN 1 0 5 B ⨾ rdN 2 0 5 B ⨾ .prim (.copy 0 1) ⨾ .prim (.clear 1)

theorem load_run (B : ℕ) (q hist : List Bool) (hq : q.length<B) (hh : hist.length<B) :
    (load B).run (inputStore 0 (encodeTuple [q,hist])) = Inline.layout (m := 3) q [] hist := by
  simp only [load,run_seq]
  rw [run_rdN (o := (1:Fin 6)) (x := 0) (d := 5) (by decide) (by decide) (by decide) q (encodeTuple [hist]) B (inputStore 0 (encodeTuple [q,hist]))
    (by simp [inputStore,encodeTuple_cons]) (by simp [inputStore]) hq]
  rw [run_rdN (by decide) (by decide) (by decide) hist [] B _
    (by simp [Function.update_apply,encodeTuple_cons,encodeTuple_nil]) (by simp [Function.update_apply,inputStore]) hh]
  funext i
  fin_cases i <;> simp [run_prim,Prim.apply,Function.update_apply,inputStore,Inline.layout]

def code (p : NonceCipher.Params) (T B : ℕ) := load B ⨾ check p T

theorem flags (p : NonceCipher.Params) (T B : ℕ) : (code p T B).LoopFree ∧ (code p T B).CoinFree := by
  have a := cf_rdN (1:Fin 6) 0 5 B
  have b := cf_rdN (2:Fin 6) 0 5 B
  have c := cf_rdN (1:Fin 6) 3 5 (W p)
  have d := PKE.HybridRelay.scan_coinFree (p.nonceLen+1) T
  have e := search_cf p.nonceLen (ns p)
  simp only [CoinFree] at *
  simp [code,check,load,extract,LoopFree,coinFreeB,lf_rdN,search_lf,PKE.HybridRelay.scan_lf,a,b,c,d,e]

def blockCount (p : NonceCipher.Params) (T B : ℕ) :=
  ((ns p).map (fun j => 32*j+16*p.nonceLen+40)).sum+20*B+30*W p+T*(8*(p.nonceLen+1)+8)+32

theorem counts (p : NonceCipher.Params) (T B : ℕ) : (code p T B).pcount ≤ blockCount p T B := by
  have h (v : ℕ) (ns : List ℕ) : (search v ns).pcount ≤ (ns.map (fun j => 32*j+16*v+40)).sum+1 := by
    induction ns with
    | nil => simp [search,pcount]
    | cons n ns ih =>
      have g := RejectionCPA.test_count (pattern v n)
      have lp : (pattern v n).length = 4*n+2*v+3 := by simp [pattern,RejectionCPA.cell_length];omega
      rw [lp] at g
      simp only [search,pcount,nop,List.map_cons,List.sum_cons]
      omega
  have := h p.nonceLen (ns p)
  simp only [code,check,load,extract,pcount,pcount_rdN,PKE.HybridRelay.scan_count,blockCount]
  omega

noncomputable def machine (p : NonceCipher.Params) (T B : ℕ) :=
  Kit.machineC (.prog (code p T B)) 0 4 (XProg.totalTimeT (.prog (code p T B)) 0 4 B)

def budget (p : NonceCipher.Params) (T B : ℕ) :=
  (9+6*3^6*64*240)*(B+blockCount p T B+1)^2

open Classical in
theorem machine_law (p : NonceCipher.Params) (T B : ℕ) (q : List Bool) (cs : List (List Bool))
    (hl : cs.length≤T) (hw : ∀ c∈cs,c.length=p.nonceLen) (hi : (encodeTuple [q,encodeTuple cs]).length ≤ B) :
    (machine p T B).run (encodeTuple [q,encodeTuple cs]) =
      PMF.pure (if approved p q cs then [true] else []) := by
  rw [machine, Kit.run_machineC (.prog (code p T B)) (wf_of_lf _ (flags p T B).1) 0 4 le_rfl _ hi,
    Kit.law_eq_run_flat_of_coinFree (.prog (code p T B)) (flags p T B).2,PMF.pure_map]
  change PMF.pure (run (load B ⨾ check p T) _ 4) = _
  rw [PRFMAC.length_two] at hi
  rw [run_seq,load_run _ _ _ (by omega) (by omega),law _ _ _ _ hl hw]

theorem cost (p : NonceCipher.Params) (T B : ℕ) : (machine p T B).cost ≤ budget p T B := by
  let P := code p T B
  have lf := (flags p T B).1
  let c := P.pcount
  have hT := Kit.totalTimeT_le (p := .prog P) (n := B) (T := c*(2*(B+c)+5)) (M' := B+c)
    (Kit.xubp_prog (fun ℓ hℓ => ⟨Prog.timeBoundT_le_pcount P lf ℓ hℓ,Prog.lenBoundT_le_pcount P lf ℓ hℓ⟩)) 0 4
  have hs : P.size ≤ 60*c := DHM.size_le_of_loopFree lf
  have hz := GGMRoutine.size_le_self'' (P.size+4)
  let X := B+blockCount p T B+1
  have hh : c ≤ blockCount p T B := counts ..
  have ht : XProg.totalTimeT (.prog P) 0 4 B ≤ 9*X^2 := by
    have a : c*(2*(B+c)+5) ≤ X*(5*X) := Nat.mul_le_mul (by unfold X;omega) (by unfold X;omega)
    have g : 1 ≤ X := by unfold X;omega
    have e : X*(5*X)=5*X^2 := by ring
    have f : X ≤ X^2 := by nlinarith
    have sz : B+c+1 ≤ X := by unfold X;omega
    omega
  have h1 : P.size+4 ≤ 64*X := by unfold X;omega
  have h2 : 4+4*6+(P.size+4).size ≤ 240*X := by unfold X;omega
  rw [machine,Kit.cost_machineC]
  change XProg.totalTimeT (.prog P) 0 4 B + 6*(P.size+4)*3^6*3^0*Machine.entryBits 6 (P.size+4) 0 ≤ _
  unfold Machine.entryBits
  simp only [pow_zero,mul_one,mul_zero,add_zero,Nat.size_zero]
  change _ ≤ (9+6*3^6*64*240)*X^2
  have hh' := Nat.mul_le_mul h1 h2
  nlinarith

end Foundations.NonceQueryAdmission
