import Definitions.Def_Foundations_RSARevealSampledDriver
import Definitions.Def_Foundations_RSARevealRecovery

/-! # Selected-slot extraction after an adaptive RSA reveal transcript
The final candidate is a framed pair of unary index and alleged preimage. The
scanner compares that index with each slot, preserving the original challenge
and the unrevealed blinders. A marked match supplies the gcd recovery stage. -/
namespace Foundations.RSARevealSelected
open SigabaNeo SigabaNeo.Tape.Prog SigabaNeo.Tape SigabaNeo.Lattices.Algo Cslib Turing GGMHM GlueP ElGamalM
abbrev W := List Bool

def select (w j : ℕ) : List Bool → Prog 42
  | [] => putW 41 [false]
  | m::ms => rdN 8 0 39 (w+1) ⨾ putW 7 (unary j) ⨾ .prim (.eq 4 7 6) ⨾
    .ifBit 6 (if m then putW 41 [true] ⨾ frmL 41 w [8,2,3,5] else putW 41 [false])
      (.prim (.clear 8) ⨾ select w (j+1) ms)
def prog (w d : ℕ) (ms : List Bool) := rdN (1:Fin 42) 0 39 (2*(d+w)+4) ⨾ rdN 2 0 39 (w+1) ⨾
  rdN 3 0 39 (w+1) ⨾ rdN 4 1 39 (d+1) ⨾ rdN 5 1 39 (w+1) ⨾ select w 0 ms
theorem shape (w j : ℕ) (ms : List Bool) : (select w j ms).LoopFree ∧ (select w j ms).CoinFree := by
  induction ms generalizing j with
  | nil => exact ⟨loopFree_putW ..,coinFree_putW ..⟩
  | cons m ms ih =>
    have arm : (if m then putW (41:Fin 42) [true] ⨾ frmL 41 w [8,2,3,5] else putW 41 [false]).LoopFree ∧
        (if m then putW (41:Fin 42) [true] ⨾ frmL 41 w [8,2,3,5] else putW 41 [false]).CoinFree := by
      cases m
      · exact ⟨loopFree_putW ..,coinFree_putW ..⟩
      · exact ⟨⟨loopFree_putW ..,lf_frmL ..⟩,Bool.and_eq_true_iff.mpr ⟨coinFree_putW ..,cf_frmL ..⟩⟩
    exact ⟨⟨lf_rdN ..,loopFree_putW ..,trivial,arm.1,trivial,(ih _).1⟩,
      Bool.and_eq_true_iff.mpr ⟨cf_rdN ..,Bool.and_eq_true_iff.mpr ⟨coinFree_putW ..,
        Bool.and_eq_true_iff.mpr ⟨rfl,Bool.and_eq_true_iff.mpr ⟨arm.2,Bool.and_eq_true_iff.mpr ⟨rfl,(ih _).2⟩⟩⟩⟩⟩⟩
def choose (w j : ℕ) (idx n y guess : W) : List W → List Bool → W
  | a::rs,m::ms => if idx=unary j then if m then true::encodeTuple [a,n,y,guess] else [false]
      else choose w (j+1) idx n y guess rs ms
  | _,_ => [false]
theorem scan (w j : ℕ) (rs : List W) (ms : List Bool) (s : Store 42) (src : s 0=encodeTuple rs)
    (len : rs.length=ms.length) (width : ∀ a∈rs,a.length=w) (work : s 39=[]) (a0 : s 8=[])
    (wn : (s 2).length≤w) (wy : (s 3).length≤w) (wv : (s 5).length≤w) :
    run (select w j ms) s 41=choose w j (s 4) (s 2) (s 3) (s 5) rs ms := by
  induction ms generalizing j rs s with
  | nil => have e : rs=[] := List.length_eq_zero_iff.mp len;subst rs;simp [select,choose,run_putW]
  | cons mark ms ih =>
    cases rs with
    | nil => simp at len
    | cons a rs =>
      have wa:=width a (.head _)
      let u:=Function.update (Function.update (Function.update (Function.update s (8:Fin 42) (s 8++a)) 0
        (encodeTuple rs)) 7 (unary j)) 6 [decide (s 4=unary j)]
      rw [select,run_seq,run_rdN (by decide : (8:Fin 42)≠0) (by decide) (by decide) a (encodeTuple rs) _ _ src work (by omega),
        run_seq,run_putW,run_seq]
      change run (.ifBit 6 _ _) _ 41=_
      have eq : run (.prim (.eq (4:Fin 42) 7 6)) (Function.update (Function.update (Function.update s 8 (s 8++a)) 0
          (encodeTuple rs)) 7 (unary j))=u := by simp [u,run_prim,Prim.apply]
      rw [eq,run_ifBit]
      by_cases match' : s 4=unary j
      · have bit : hd (u 6)=true := by simp [u,hd,match']
        rw [bit,if_pos rfl,choose,if_pos match']
        cases mark
        · simp [run_putW]
        · simp only [ite_true,run_seq,run_putW]
          rw [run_frmL 41 w [8,2,3,5] _ (by decide) (by decide) (by
            intro i hi;simp at hi;rcases hi with rfl|rfl|rfl|rfl <;> simp [u,a0,wa,wn,wy,wv])]
          simp [u,a0]
      · have bit : hd (u 6)=false := by simp [u,hd,match']
        rw [bit,if_neg (by decide),run_seq,choose,if_neg match']
        rw [ih (j+1) rs _ (by simp [run_prim,Prim.apply,u]) (by simpa using len)
          (fun a ha => width a (.tail _ ha)) (by simp [u,run_prim,Prim.apply,work]) (by simp [run_prim,Prim.apply])
          (by simpa [u,run_prim,Prim.apply] using wn) (by simpa [u,run_prim,Prim.apply] using wy)
          (by simpa [u,run_prim,Prim.apply] using wv)]
        simp [u,run_prim,Prim.apply]

def raw (idx v n y : W) (rs : List W) := encodeTuple (encodeTuple [idx,v]::n::y::rs)
def cap (w d : ℕ) := (d+4)*(4*(d+w+1)+5)
noncomputable def selector (w : ℕ) (ms : List Bool) := pM (prog w ms.length ms) (cap w ms.length)
theorem selected (w : ℕ) (ms : List Bool) (idx v n y : W) (rs : List W) (hi : idx.length ≤ ms.length)
    (wv : v.length=w) (wn : n.length=w) (wy : y.length=w) (len : rs.length=ms.length) (width : ∀ a∈rs,a.length=w) :
    (selector w ms).run (raw idx v n y rs)=PMF.pure (choose w 0 idx n y v rs ms) := by
  let d:=ms.length
  have si : (encodeTuple [idx,v]).length≤2*(d+w)+2 := by rw [PRFMAC.length_two];dsimp [d];omega
  have N : (raw idx v n y rs).length≤cap w ms.length := by
    apply (Glue.length_encodeTuple_le _ (2*(d+w)+2) (by
      simp only [List.mem_cons,forall_eq_or_imp];refine ⟨si,?_,?_,?_⟩
      · omega
      · omega
      · intro a ha;rw [width a ha];omega)).trans
    simp only [List.length_cons,len,cap,d];apply Nat.mul_le_mul <;> omega
  have lf : (prog w d ms).LoopFree := ⟨lf_rdN ..,lf_rdN ..,lf_rdN ..,lf_rdN ..,lf_rdN ..,(shape ..).1⟩
  have cf : (prog w d ms).CoinFree := by
    unfold prog;repeat' (apply Bool.and_eq_true_iff.mpr;constructor;exact cf_rdN ..)
    exact (shape ..).2
  rw [selector,run_pM _ lf cf _ _ N];congr 1
  rw [prog,run_seq,run_rdN (by decide : (1:Fin 42)≠0) (by decide) (by decide) (encodeTuple [idx,v]) (encodeTuple (n::y::rs)) _ _
    (by simp [raw,inputStore,encodeTuple_cons]) (by rfl) (by omega),run_seq,
    run_rdN (by decide : (2:Fin 42)≠0) (by decide) (by decide) n (encodeTuple (y::rs)) _ _ (by simp [encodeTuple_cons])
      (by simp [inputStore]) (by omega),run_seq,
    run_rdN (by decide : (3:Fin 42)≠0) (by decide) (by decide) y (encodeTuple rs) _ _ (by simp [encodeTuple_cons])
      (by simp [inputStore]) (by omega),run_seq,
    run_rdN (by decide : (4:Fin 42)≠1) (by decide) (by decide) idx (encodeTuple [v]) _ _
      (by simp [inputStore,encodeTuple_cons]) (by simp [inputStore]) (by omega),run_seq,
    run_rdN (by decide : (5:Fin 42)≠1) (by decide) (by decide) v [] _ _ (by simp [encodeTuple_cons,encodeTuple_nil])
      (by simp [inputStore]) (by omega)]
  rw [scan _ _ _ _ _ (by simp) len width (by simp [inputStore]) (by simp [inputStore])
    (by simp [inputStore,wn]) (by simp [inputStore,wy]) (by simp [inputStore,wv])]
  simp [inputStore]
end Foundations.RSARevealSelected
