import Definitions.Def_Foundations_RSARevealAccepted
import Definitions.Def_Foundations_RSARevealTableMachine
import Definitions.Def_Foundations_SigmaOrClosedChoice

/-! # Timeout-aware adaptive RSA driver
The batch keeps the runtime modulus and challenge with its sampled blinding rows.
A tape scan checks every field before dispatching the accepted-table client.
Any empty blinding row yields the empty timeout output. -/
namespace Foundations.RSARevealTimeoutDriver
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog SigabaNeo.Lattices.Algo Cslib Turing
open GGMHM GlueP ElGamalM RSAHashWires RSAHashStages
abbrev W := List Bool
def size (w d : ℕ) := (d+2)*(2*w+1)
def scan (w N : ℕ) : ℕ → Prog 42
  | 0 => putW 41 [true] ⨾ mvL 41 7 N
  | n+1 => .ifBit 0 (rdN 3 0 39 (w+1) ⨾ scan w N n) (putW 41 [false])
def program (w d : ℕ) : Prog 42 := .prim (.copy 7 0) ⨾ rdN 3 0 39 (w+1) ⨾
  rdN 3 0 39 (w+1) ⨾ scan w (size w d) d
theorem shape (w N : ℕ) : ∀ d,(scan w N d).LoopFree ∧ (scan w N d).CoinFree
  | 0 => ⟨⟨loopFree_putW ..,lf_mvL ..⟩,Bool.and_eq_true_iff.mpr ⟨coinFree_putW ..,cf_mvL ..⟩⟩
  | d+1 => ⟨⟨⟨lf_rdN ..,(shape w N d).1⟩,loopFree_putW ..⟩,Bool.and_eq_true_iff.mpr
    ⟨Bool.and_eq_true_iff.mpr ⟨cf_rdN ..,(shape w N d).2⟩,coinFree_putW ..⟩⟩
def test (rs : List W) (x : W) := if []∈rs then [false] else true::x

theorem tested (w N : ℕ) (rs : List W) (s : Store 42) (hs : s 0=encodeTuple rs)
    (clear : s 39=[]) (bound : (s 7).length≤N) (fit : ∀ v∈rs,v.length≤w) :
    run (scan w N rs.length) s 41=test rs (s 7) := by
  induction rs generalizing s with
  | nil => simp [scan,test,run_seq,run_putW,run_mvL (by decide : (41:Fin 42)≠7),List.take_of_length_le bound]
  | cons r rs ih =>
    cases r with
    | nil => simp [scan,test,run_ifBit,hs,encodeTuple_cons,MultiTapeTM.frame,hd,run_putW]
    | cons b r =>
      have h:=fit (b::r) (.head _)
      rw [List.length_cons,scan,run_ifBit,if_pos (by simp [hs,encodeTuple_cons,Prog.frame_cons,hd]),run_seq,
        run_rdN (by decide) (by decide) (by decide) (b::r) (encodeTuple rs) _ _ hs clear (by omega)]
      rw [ih _ (by simp) (by simp [clear]) (by simpa using bound) (fun v hv => fit v (.tail _ hv))]
      simp [test]

noncomputable def tag (w d : ℕ) := pM (program w d) (size w d)
theorem mark (w : ℕ) (n y : W) (rs : List W) (hn : n.length≤w) (hy : y.length≤w)
    (fit : ∀ v∈rs,v.length≤w) :
    (tag w rs.length).run (encodeTuple (n::y::rs))=PMF.pure (test rs (encodeTuple (n::y::rs))) := by
  have sz : (encodeTuple (n::y::rs)).length ≤ size w rs.length := by
    simpa [size,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using Glue.length_encodeTuple_le
      (n::y::rs) w (by simp [hn,hy];exact fit)
  rw [tag,run_pM _ (show (program w rs.length).LoopFree from ⟨trivial,lf_rdN ..,lf_rdN ..,(shape ..).1⟩)
    (show (program w rs.length).CoinFree from Bool.and_eq_true_iff.mpr ⟨rfl,Bool.and_eq_true_iff.mpr
      ⟨cf_rdN ..,Bool.and_eq_true_iff.mpr ⟨cf_rdN ..,(shape ..).2⟩⟩⟩) _ _ sz]
  congr 1
  rw [program,run_seq,run_seq,run_rdN (by decide : (3:Fin 42)≠0) (by decide) (by decide) n (encodeTuple (y::rs)) _ _
    (by simp [run_prim,Prim.apply,inputStore,encodeTuple_cons]) (by simp [run_prim,Prim.apply,inputStore]) (by omega),
    run_seq,run_rdN (by decide : (3:Fin 42)≠0) (by decide) (by decide) y (encodeTuple rs) _ _
    (by simp [encodeTuple_cons]) (by simp [run_prim,Prim.apply,inputStore]) (by omega)]
  rw [tested _ _ _ _ (by simp) (by simp [run_prim,Prim.apply,inputStore]) (by simpa [run_prim,Prim.apply,inputStore] using sz) fit]
  simp [run_prim,Prim.apply,inputStore]

noncomputable def gate (w d : ℕ) (M : Machine) :=
  let N:=size w d
  let good:=(routeN (N+1) [] (.drop 1 .input)).M.andThenLin M
  let bad:=(routeN 1 [] (.literal [])).M
  (tag w d).andThenLin (SigmaOrClosedChoice.choose 0 (N+1) 1 good bad).M
theorem gateLaw (w : ℕ) (M : Machine) (n y : W) (rs : List W) (hn : n.length=w) (hy : y.length=w)
    (fit : ∀ v∈rs,v=[] ∨ v.length=w) :
    (gate w rs.length M).run (encodeTuple (n::y::rs))=
      if []∈rs then PMF.pure [] else M.run (encodeTuple (n::y::rs)) := by
  let x:=encodeTuple (n::y::rs)
  have sizes : ∀ v∈rs,v.length≤w := by
    intro v hv;rcases fit v hv with rfl|h <;> simp [*]
  rw [gate,Machine.run_andThenLin,mark _ _ _ _ hn.le hy.le sizes,PMF.pure_bind,test]
  split
  next h =>
    rw [SigmaOrClosedChoice.run 0 _ 1 _ _ [false] false rfl rfl]
    change (routeN 1 [] (.literal [])).M.run [false]=_
    rw [routeN,routing 1 [] (.literal []) [false] rfl]
    rfl
  next h =>
    have sz : x.length=size w rs.length := by
      apply Glue.length_encodeTuple_eq (n::y::rs) w
      simp only [List.mem_cons,forall_eq_or_imp];exact ⟨hn,hy,fun v hv => (fit v hv).resolve_left (fun e => h (e ▸ hv))⟩
    rw [SigmaOrClosedChoice.run 0 _ 1 _ _ (true::x) true (by simp [sz]) rfl,if_pos rfl,Machine.run_andThenLin,
      routeN,routing _ _ _ _ (by change x.length+1=size w rs.length+1;omega),PMF.pure_bind]
    rfl
end Foundations.RSARevealTimeoutDriver
