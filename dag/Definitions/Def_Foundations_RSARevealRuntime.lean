import Definitions.Def_Foundations_GeneralLamportRedInline
import Definitions.Def_Foundations_Yao_AuthRedToken
import Definitions.Def_Foundations_RevealCoordinate

/-! # Adaptive reveal simulation with a runtime RSA table
Both the public image vector and the reveal replies come from the input tape.
A hidden initialization query fetches the public vector before the attacker's
first step. Its visible queries compare the complete unary index and return
the selected runtime row. The private table survives every query. -/
namespace Foundations.RSARevealRuntime
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib Turing GGMHM GlueP ElGamalM
abbrev W := List Bool
def state (pub : W) (rows : List W) := encodeTuple (pub::rows)
def get (q : W) (j : ℕ) : List W → W
  | [] => []
  | a::xs => if q=unary j then a else get q (j+1) xs
def out (B : ℕ) := frmL (41:Fin 42) B [8,2]
def scan (B j : ℕ) : ℕ → Prog 42
  | 0 => out B
  | n+1 => putW 5 (unary j) ⨾ .prim (.eq 1 5 6) ⨾ rdN 8 3 39 (B+1) ⨾
    .ifBit 6 (out B) (.prim (.clear 8) ⨾ scan B (j+1) n)
theorem flags (B n j : ℕ) : (scan B j n).LoopFree ∧ (scan B j n).CoinFree := by
  induction n generalizing j with
  | zero => exact ⟨lf_frmL ..,cf_frmL ..⟩
  | succ n ih => exact ⟨⟨loopFree_putW ..,trivial,lf_rdN ..,lf_frmL ..,trivial,(ih _).1⟩,
      Bool.and_eq_true_iff.mpr ⟨coinFree_putW ..,Bool.and_eq_true_iff.mpr ⟨rfl,
        Bool.and_eq_true_iff.mpr ⟨cf_rdN ..,Bool.and_eq_true_iff.mpr ⟨cf_frmL ..,Bool.and_eq_true_iff.mpr ⟨rfl,(ih _).2⟩⟩⟩⟩⟩⟩
theorem emit (B : ℕ) (s : Store 42) (hx : (s 8).length≤B) (hs : (s 2).length≤B) (zero : s 41=[]) :
    run (out B) s 41=encodeTuple [s 8,s 2] := by
  rw [out,run_frmL 41 B [8,2] s (by decide) (by decide) (by intro i hi;simp at hi;rcases hi with rfl|rfl <;> assumption)]
  simp [zero]
theorem scanned (B j : ℕ) (q : W) (rows : List W) (s : Store 42) (sq : s 1=q)
    (st : (s 2).length≤B) (src : s 3=encodeTuple rows) (z : s 8=[]) (tmp : s 39=[])
    (zero : s 41=[]) (fit : ∀ v∈rows,v.length≤B) :
    run (scan B j rows.length) s 41=encodeTuple [get q j rows,s 2] := by
  induction rows generalizing j s with
  | nil => rw [List.length_nil,scan,emit _ _ (by simp [z]) st zero];simp [get,z]
  | cons v vs ih =>
    let u:=Function.update (Function.update s (5:Fin 42) (unary j)) 6 [decide (q=unary j)]
    have eq : run (.prim (.eq 1 5 6)) (run (putW 5 (unary j)) s)=u := by simp [u,run_putW,run_prim,Prim.apply,sq]
    have h:=fit v (.head _)
    rw [List.length_cons,scan,run_seq,run_seq,eq,run_seq,
      run_rdN (by decide : (8:Fin 42)≠3) (by decide) (by decide) v (encodeTuple vs) _ u
        (by simpa [u,encodeTuple_cons] using src) (by simpa [u] using tmp) (by omega),run_ifBit]
    by_cases same : q=unary j
    · simp [u,hd,same,get,z,emit,st,zero,h]
    · have bit : hd (Function.update (Function.update u (8:Fin 42) (u 8++v)) 3 (encodeTuple vs) 6) = false := by simp [u,hd,same]
      rw [bit,if_neg (by decide),run_seq]
      rw [ih (j+1) _ (by simp [u,run_prim,Prim.apply,sq]) (by simpa [u,run_prim,Prim.apply] using st)
        (by simp [u,run_prim,Prim.apply]) (by simp [u,run_prim,Prim.apply]) (by simp [u,run_prim,Prim.apply,tmp])
        (by simp [u,run_prim,Prim.apply,zero]) (fun a ha => fit a (.tail _ ha))]
      simp [u,get,same,run_prim,Prim.apply]

def body (B n : ℕ) (fetch : Bool) : Prog 42 :=
  .prim (.copy 3 2) ⨾ rdN 8 3 39 (B+1) ⨾ if fetch then out B else .prim (.clear 8) ⨾ scan B 0 n
noncomputable def localM (B n : ℕ) (fetch : Bool) := parseM [1,2] (body B n fetch) (B+1) (4*B+2)
theorem localLaw (B : ℕ) (fetch : Bool) (pub q : W) (rows : List W) (hq : q.length≤B)
    (hs : (state pub rows).length≤B) :
    (localM B rows.length fetch).run (encodeTuple [q,state pub rows])=
      PMF.pure (encodeTuple [if fetch then pub else get q 0 rows,state pub rows]) := by
  have hlen : ∀ v∈pub::rows,v.length≤B := by
    intro v hv;exact (Yao.AuthRedToken.member hv).trans hs
  have lp : (body B rows.length fetch).LoopFree := by
    cases fetch <;> exact ⟨trivial,lf_rdN ..,by first | exact lf_frmL .. | exact ⟨trivial,(flags ..).1⟩⟩
  have cf : (body B rows.length fetch).CoinFree := by
    cases fetch <;> apply Bool.and_eq_true_iff.mpr <;> refine ⟨rfl, Bool.and_eq_true_iff.mpr ⟨cf_rdN ..,?_⟩⟩
    · exact Bool.and_eq_true_iff.mpr ⟨rfl,(flags ..).2⟩
    · exact cf_frmL ..
  rw [localM,run_parseM _ (by unfold Reserved;decide) _ lp cf _ _ _ rfl
    (by intro x hx;simp at hx;rcases hx with rfl|rfl <;> omega)
    (by rw [PRFMAC.length_two];omega)]
  apply congrArg PMF.pure
  let s:=ld ([1,2]:List (Fin 42)) [q,state pub rows]
  change run (body _ _ _) s 41=_
  rw [body,run_seq,run_seq,run_rdN (by decide : (8:Fin 42)≠3) (by decide) (by decide) pub (encodeTuple rows) _ _
    (by simp [s,ld,updApp,run_prim,Prim.apply,state,encodeTuple_cons]) (by simp [s,ld,updApp,run_prim,Prim.apply]) (by have :=hlen pub (.head _);omega)]
  cases fetch
  · simp only [Bool.false_eq_true,if_false,run_seq]
    rw [scanned B 0 q rows _ (by simp [s,ld,updApp,run_prim,Prim.apply])
      (by simpa [s,ld,updApp,run_prim,Prim.apply] using hs) (by simp [run_prim,Prim.apply])
      (by simp [run_prim,Prim.apply]) (by simp [s,ld,updApp,run_prim,Prim.apply]) (by simp [s,ld,updApp,run_prim,Prim.apply])
      (fun v hv => hlen v (.tail _ hv))]
    simp [s,ld,updApp,run_prim,Prim.apply]
  · simp only [if_true]
    rw [emit B _ (by simpa [s,ld,updApp,run_prim,Prim.apply] using hlen pub (.head _))
      (by simpa [s,ld,updApp,run_prim,Prim.apply] using hs) (by simp [s,ld,updApp,run_prim,Prim.apply])]
    simp [s,ld,updApp,run_prim,Prim.apply]

open SigabaNeo.Inline MRoutine GGMRoutine
noncomputable def banks (B n : ℕ) := max (localM B n false).tapes (localM B n true).tapes
noncomputable def padded (B n : ℕ) (o : Fin 2) := Yao.AuthRedInstall.reserve
  (localM B n (decide (o=1))) (banks B n) (by cases h : decide (o=1) <;> simp [banks])
noncomputable def handlers (B n v : ℕ) (o : Fin 2) : Routine (42+(banks B n+banks B n+1+2)+3) :=
  routM v B (padded B n o) 0
noncomputable def clock (B n v : ℕ) := max (tT v B (padded B n 0)) (tT v B (padded B n 1))
noncomputable def machine (A : Machine 1) (P S n : ℕ) :=
  let V:=QFetchU.machine [] P A
  let B:=V.time+S
  V.inlineOracleInit (handlers B n V.time) [] B (clock B n V.time+0*2) B
theorem execution (A : Machine 1) (P S : ℕ) (pub : W) (rows : List W)
    (hp : pub.length≤P) (hs : (state pub rows).length≤S) :
    (machine A P S rows.length).run (state pub rows)=
      (A.runWith (fun q (_ : Unit) => PMF.pure (get q.2 0 rows,())) pub ()).map
        (fun z => SigabaNeo.Inline.pairOut z.1 (state pub rows)) := by
  let V:=QFetchU.machine [] P A
  let B:=V.time+S
  let O:=fun (q : Fin 2 × W) (s : Unit) => PMF.pure (if q.1=1 then pub else get q.2 0 rows,s)
  let E:=fun _ : Unit => state pub rows
  have st : ∀ q:W,(get q 0 rows).length≤B := by
    intro q
    have h : ∀ vs : List W,(∀ v∈vs,v.length≤B) → ∀ j,(get q j vs).length≤B := by
      intro vs;induction vs with
      | nil => simp [get]
      | cons a vs ih => intro hh j;rw [get];split
                        · exact hh a (.head _)
                        · exact ih (fun v hv => hh v (.tail _ hv)) (j+1)
    exact h rows (fun v hv => (Yao.AuthRedToken.member (.tail pub hv)).trans (hs.trans (Nat.le_add_left ..))) 0
  have pbound : pub.length≤B := (Yao.AuthRedToken.member (.head rows)).trans (hs.trans (Nat.le_add_left ..))
  have handles : HandlesP V (handlers B rows.length V.time) O E (fun _ => True) (clock B rows.length V.time) 0 B := by
    constructor
    · intro o w s hw _
      have run:=GeneralLamport.Native.RedInline.typed V.time B (padded B rows.length o) w (E s)
        (hs.trans (Nat.le_add_left ..)) (O (o,w) s) E (by
          rw [padded,Yao.AuthRedInstall.run_reserve,List.take_of_length_le (by omega)]
          simpa [O,E,PMF.pure_map] using localLaw B (decide (o=1)) pub w rows
            (hw.trans (Nat.le_add_right ..)) (hs.trans (Nat.le_add_left ..)))
      apply run.mono
      fin_cases o <;> simp [clock]
    · intro o w s _ _ z hz
      have e : z=(if o=1 then pub else get w 0 rows,s) := by simpa [O] using hz
      subst z;refine ⟨trivial,?_⟩;split <;> first | exact pbound | exact st _
  have fetch : O (Fin.last 1,[]) ()=PMF.pure (pub,()) := rfl
  rw [machine,Machine.run_inlineOracleInitP V _ [] O E (fun _ => True) B (clock B rows.length V.time)
    0 B handles (fun _ _ => hs.trans (Nat.le_add_left ..)) () trivial (state pub rows) rfl]
  change ((QFetchU.machine [] P A).runWith O [] ()).map _=_
  rw [QFetchU.machine_law [] P _ A () (by rw [fetch];intro z hz;rw [PMF.mem_support_pure_iff] at hz;subst z;exact hp),fetch,PMF.pure_bind]
  congr 2
  funext q s
  obtain ⟨i,q⟩:=q;fin_cases i;rfl
end Foundations.RSARevealRuntime
