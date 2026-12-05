import Definitions.Def_Foundations_SigncryptionXYGrammar

/-! # Compiled chosen-identity dispatch in the DH signcryption games
The tape stores both honest identities and their actual secret keys. On an
admitted four-frame query it checks which party may act, excludes the
protected ordered pair, and builds the encryption or decryption input in
the canonical ROM implementation format. No secret is hardwired. -/
namespace Foundations.SigncryptionXYTape
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib Turing
open ElGamalM GGMHM GlueP ROM SigncryptionXYGrammar
abbrev Reg := Fin 42
def wires (enc : Bool) (k : Reg) : List Reg :=
  if enc then [1,k,7,9,8,10] else [1,9,7,k,8,10]
def same (i j : Reg) (yes no : Prog 42) : Prog 42 := .prim (.eq i j 15) ⨾ .ifBit 15 yes no
def route (B : ℕ) (enc : Bool) : Prog 42 :=
  let stop : Prog 42 := .prim (.clear 41)
  let use := fun k => frmL 41 B (wires enc k)
  let own : Reg := if enc then 7 else 8
  let select := same own 2 (use 4) (same own 3 (use 5) stop)
  same 7 2 (same 8 3 stop select) select

def fields (enc : Bool) (pw key a b pk v : Word) :=
  if enc then [pw,key,a,pk,b,v] else [pw,pk,a,key,b,v]

def dispatch (enc : Bool) (pw S R s r a b pk v : Word) : Word :=
  if a=S ∧ b=R then [] else
  let own := if enc then a else b
  if own=S then encodeTuple (fields enc pw s a b pk v)
  else if own=R then encodeTuple (fields enc pw r a b pk v) else []

def outer : List Reg := [1,2,3,4,5,6]
def inner : List Reg := [7,8,9,10]
def context (pw S R s r q : Word) := ld outer [pw,S,R,s,r,q]

theorem run_same (i j : Reg) (yes no : Prog 42) (t : Store 42) :
    (same i j yes no).run t =
      (if t i=t j then yes else no).run (Function.update t 15 [decide (t i=t j)]) := by
  by_cases eq : t i=t j <;> simp [same,run_seq,run_prim,Prim.apply,run_ifBit,eq,hd]

theorem routeFlags (B : ℕ) (enc : Bool) : (route B enc).LoopFree ∧ (route B enc).CoinFree := by
  constructor
  · simp [route,same,LoopFree,lf_frmL]
  · simp [route,same,CoinFree,coinFreeB,(cf_frmL .. : (frmL (41:Reg) B (wires enc 4)).CoinFree),
      (cf_frmL .. : (frmL (41:Reg) B (wires enc 5)).CoinFree)] <;>
      exact ⟨cf_frmL ..,cf_frmL ..⟩

noncomputable def ready (p : Signcryption.Params) (enc : Bool) (Q : ℕ) : Prog 42 :=
  .prim (.copy 0 6) ⨾ PKE.HeaderAdmission.scan (patterns p enc Q) ⨾
    .ifBit 22 (rdL 0 39 (Q+1) inner ⨾ route Q enc) (.prim (.clear 41))

noncomputable def machine (p : Signcryption.Params) (enc : Bool) (Q : ℕ) :=
  parseM outer (ready p enc Q) (Q+1) (12*Q+6)

noncomputable def plan (p : Signcryption.Params) (enc : Bool) (pw S R s r q : Word) : Word :=
  match decodeArgs 4 q with
  | some [a,b,pk,v] => if (if enc then b else a).length ∈ p.idLens ∧ (enc=true → v.length∈p.msgLens) then
      dispatch enc pw S R s r a b pk v else []
  | _ => []

theorem readyFlags (p : Signcryption.Params) (enc : Bool) (Q : ℕ) :
    (ready p enc Q).LoopFree ∧ (ready p enc Q).CoinFree := by
  obtain ⟨hl,hc⟩ := PKE.HeaderAdmission.scan_flags (patterns p enc Q)
  obtain ⟨rl,rc⟩ := routeFlags Q enc
  exact ⟨⟨trivial,hl,⟨lf_rdL ..,rl⟩,trivial⟩,
    Bool.and_eq_true_iff.mpr ⟨rfl,Bool.and_eq_true_iff.mpr ⟨hc,
      Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨cf_rdL ..,rc⟩,rfl⟩⟩⟩⟩

theorem routeLaw (enc : Bool) (Q : ℕ) (t : Store 42) (zero : t 41=[])
    (bounded : ∀ i : Reg, i∈([1,4,5,7,8,9,10]:List Reg) → (t i).length≤Q) :
    (route Q enc).run t 41 = dispatch enc (t 1) (t 2) (t 3) (t 4) (t 5) (t 7) (t 8) (t 9) (t 10) := by
  have pack (e : Bool) (k : Reg) (hk : k=4 ∨ k=5) (bit : Bool) :
      (frmL 41 Q (wires e k)).run (Function.update t 15 [bit]) 41 =
        encodeTuple (fields e (t 1) (t k) (t 7) (t 8) (t 9) (t 10)) := by
    rcases hk with rfl|rfl <;> cases e <;>
      rw [run_frmL _ _ _ _ (by decide) (by decide) (by
        intro i hi; simp [wires] at hi; rcases hi with rfl|rfl|rfl|rfl|rfl|rfl <;>
          apply bounded <;> simp)] <;> simp [fields,wires,zero]
  cases enc <;> by_cases as : t 7=t 2 <;> by_cases br : t 8=t 3 <;>
    by_cases ar : t 7=t 3 <;> by_cases bs : t 8=t 2 <;> by_cases sr : t 2=t 3 <;>
    simp_all [route,dispatch,run_same,run_prim,Prim.apply,pack,Function.update_idem]


theorem evaluated (p : Signcryption.Params) (enc : Bool) (Q : ℕ) (pw S R s r q : Word)
    (sz : ∀ z∈[pw,S,R,s,r,q],z.length≤Q) :
    (machine p enc Q).run (encodeTuple [pw,S,R,s,r,q]) = PMF.pure (plan p enc pw S R s r q) := by
  have hq := sz q (by simp)
  have l (x : Word) (hx : x∈[pw,S,R,s,r,q]) := sz x hx
  have whole : (encodeTuple [pw,S,R,s,r,q]).length≤12*Q+6 := by
    have := l pw (by simp);have := l S (by simp);have := l R (by simp)
    have := l s (by simp);have := l r (by simp)
    simp [GGM.length_encodeTuple'];omega
  rw [machine,run_parseM _ (by unfold Reserved outer;decide) _ (readyFlags ..).1 (readyFlags ..).2
    _ _ _ rfl (fun z hz => Nat.lt_succ_of_le (sz z hz)) whole]
  apply congrArg PMF.pure
  let C := context pw S R s r q
  let V := Function.update C 0 q
  have original : ((Prim.copy 0 6).apply C)=V := rfl
  change (ready p enc Q).run C 41=_
  rw [ready,run_seq,run_prim,original,run_seq,PKE.HeaderAdmission.scan_law _ _ (by rfl) (by rfl),run_ifBit]
  have read : V 0=q := Function.update_self ..
  rw [read]
  by_cases ok : admitted p enc q
  · obtain ⟨a,b,pk,v,rfl,hlegal⟩ := ok
    let z := encodeTuple [a,b,pk,v]
    have hit := (grammar p enc Q z hq).2 ⟨a,b,pk,v,rfl,hlegal⟩
    let t := Function.update V 22 [true]
    have bounded : ∀ u∈[a,b,pk,v],u.length≤Q := by
      simp [GGM.length_encodeTuple'] at hq
      intro u hu; simp at hu;rcases hu with rfl|rfl|rfl|rfl <;> omega
    have hr := run_rdL (x:=0) (d:=39) (by decide) (Q+1) inner [a,b,pk,v] [] t rfl
      (by decide) (by decide) (fun u hu => Nat.lt_succ_of_le (bounded u hu)) (by simp [t,V,z]) (by rfl)
    rw [if_pos hit]
    change (rdL 0 39 (Q+1) inner ⨾ route Q enc).run t 41=_
    rw [run_seq,hr,routeLaw]
    · have d : decodeArgs 4 z=some [a,b,pk,v] := CPACipher.decodeArgs_encodeTuple [a,b,pk,v]
      unfold legal at hlegal
      cases enc <;> simp_all [plan,t,V,C,context,ld,updApp,outer,inner,z]
    · rfl
    · have h1 := sz pw (by simp)
      have h4 := sz s (by simp)
      have h5 := sz r (by simp)
      have h7 := bounded a (by simp)
      have h8 := bounded b (by simp)
      have h9 := bounded pk (by simp)
      have h10 := bounded v (by simp)
      intro i hi
      simp at hi
      rcases hi with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
        simp [t,V,C,context,ld,updApp,outer,inner] <;> assumption
  · have no := mt (grammar p enc Q q hq).1 ok
    rw [if_neg no]
    change []=plan _ _ _ _ _ _ _ _
    unfold plan
    split
    next a b pk v h =>
      have bad : ¬legal p enc a.length b.length v.length := fun adm => ok ⟨a,b,pk,v,(EtM.decodeArgs_some h).2.symm,adm⟩
      cases enc <;> simp_all [legal]
    next => rfl

theorem budget (p : Signcryption.Params) (enc : Bool) (Q : ℕ) :
    (machine p enc Q).cost≤KM*(12*Q+6+6*(8*(Q+1)+2)+
      ((5*(8*Q+4)+9)*(Q+1)^4+1) + 1000*(Q+1)+2)^2 := by
  apply (cost_parseM_le outer (readyFlags ..).1 _ _).trans
  apply Nat.mul_le_mul_left;apply Nat.pow_le_pow_left
  have weight := SigncryptionXYGrammar.weight p enc Q
  cases enc <;> simp [outer,ready,route,same,wires,pcount,pcount_rdL,pcount_frmL,inner] at * <;> omega

end Foundations.SigncryptionXYTape
