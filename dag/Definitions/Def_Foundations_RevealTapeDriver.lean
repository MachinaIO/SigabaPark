import Definitions.Def_Foundations_ThresholdFormulaImageTape
import Definitions.Def_Foundations_Impl_GGM_RoutineMach
import Definitions.Def_Foundations_SaltCollisionOutput

/-! # Closed adaptive reveal-query machine with a planted public challenge
A finite list contains the actual reveal responses for this instance. Only
these rows are compiled. Each query is compared as a word, so malformed and
withheld indices receive the default response. -/
namespace Foundations.RevealTapeDriver
open SigabaNeo SigabaNeo.Inline SigabaNeo.Tape SigabaNeo.Tape.Prog Turing Cslib GlueP GGMHM
open ElGamalM EtMR
open ThresholdFormulaLookup (Table lookup)
open ThresholdFormulaImageTape (scan scan_shape scan_count run_scan)
abbrev W := List Bool

def body (T R : ℕ) (rows : Table) : Prog 42 :=
  rdN 3 0 2 (T+1) ⨾ scan [] rows ⨾ frmL 41 R [4,1]

def Fits (R : ℕ) (rows : Table) := ∀ z∈rows,z.2.length≤R

theorem answerLen (R : ℕ) (q : W) : ∀ rows,Fits R rows → (lookup q [] rows).length≤R
  | [],_ => by simp [lookup]
  | z::zs,h => by
    rw [lookup];split
    · exact h z (by simp)
    · exact answerLen R q zs (fun k hk => h k (by simp [hk]))

theorem shape (T R : ℕ) (rows : Table) : (body T R rows).LoopFree ∧ (body T R rows).CoinFree :=
  ⟨⟨lf_rdN ..,(scan_shape ..).1,lf_frmL ..⟩,
    cf_seq2 (cf_rdN ..) (cf_seq2 (scan_shape ..).2 (cf_frmL ..))⟩

noncomputable def responder (T R : ℕ) (rows : Table) := boundedM (body T R rows) (2*T+2)

theorem reply (T R : ℕ) (rows : Table) (fit : Fits R rows) (q : W) (hq : q.length≤T) :
    (responder T R rows).run (encodeTuple [q,[]])=PMF.pure (encodeTuple [lookup q [] rows,[]]) := by
  rw [responder,run_boundedM _ (shape ..).1 (shape ..).2,List.take_of_length_le (by rw [PRFMAC.length_two];simp;omega)]
  congr 1
  simp only [body,run_seq]
  rw [run_rdN (by decide) (by decide) (by decide) q (encodeTuple [[]]) _ _
      (by simp [inputStore,encodeTuple_cons]) (by simp [inputStore]) (by omega)]
  rw [run_scan _ _ _ (by simp [inputStore]) (by simp [inputStore])]
  rw [run_frmL_full 41 R [4,1] _ (by decide) (by decide) (by
    intro i hi; simp at hi;rcases hi with rfl|rfl <;> simp [inputStore,answerLen R q rows fit])]
  simp [inputStore]

def localCost (T R n B : ℕ) := (KM+6*3^42*65*241)*(20*(T+R+1)+n*(B+10)+20)^2

theorem size (T R B : ℕ) (rows : Table) (h : ∀ z∈rows,z.1.length+z.2.length≤B) :
    (responder T R rows).cost≤localCost T R rows.length B := by
  apply (cost_boundedM_le _ (shape ..).1 _).trans
  apply Nat.mul_le_mul_left;apply Nat.pow_le_pow_left
  have c:=scan_count [] rows B h
  simp only [body,pcount,pcount_rdN,pcount_frmL,List.length_cons,List.length_nil] at *
  omega

noncomputable def simulate (A : Machine 1) (R : ℕ) (rows : Table) :=
  let M := responder A.time R rows
  let t := GGMRoutine.tT A.time 0 M
  A.inlineOracleLin (fun _ => GGMRoutine.routM A.time 0 M t) t R

noncomputable def host (rows : Table) (q : Fin 1 × W) (s : Unit) := PMF.pure (lookup q.2 [] rows,s)

theorem run (A : Machine 1) (R : ℕ) (rows : Table) (fit : Fits R rows) (x : W) :
    (simulate A R rows).run x=(A.runWith (host rows) x ()).map Prod.fst := by
  let M:=responder A.time R rows
  let t:=GGMRoutine.tT A.time 0 M
  apply Machine.run_inlineOracleLin A _ _ (fun _ => []) (fun _ => True) _ _ _ () trivial rfl
  constructor
  · intro o;exact le_rfl
  · intro o q s hq _
    have h:=GGMRoutine.runsIn_routM A.time 0 M t q [] (by simp)
    rw [List.take_of_length_le (by omega : q.length≤A.time+1),reply _ _ _ fit _ hq,PMF.pure_map] at h
    have w:=answerLen R q rows fit
    have mem : encodeTuple [lookup q [] rows,[]]∈(M.run (encodeTuple [q,[]])).support := by
      rw [show M.run _=_ from reply _ _ _ fit _ hq];simp
    have lim:=MLoop.length_le_time_of_mem_run _ _ _ mem
    rw [PRFMAC.length_two] at lim
    simp only [host,PMF.pure_map]
    rw [GGMRoutine.run_stC _ _ _ _ _ (by unfold GGMRoutine.NN;omega) (by unfold GGMRoutine.NN;omega),←EtMR.layout_G] at h
    exact h
  · intro o q s hq hs z hz
    obtain rfl : z=(lookup q [] rows,s) := by simpa [host] using hz
    exact ⟨trivial,answerLen R q rows fit⟩

def overhead (T R K : ℕ) := let X:=T+K+1; GGMRoutine.KD*X^6+(5703*X^2+2*R+26)

theorem cost (A : Machine 1) (R B : ℕ) (rows : Table) (h : ∀ z∈rows,z.1.length+z.2.length≤B) :
    (simulate A R rows).cost≤overhead A.time R (localCost A.time R rows.length B)*A.cost := by
  apply (Machine.cost_inlineOracleLin_le ..).trans;apply Nat.mul_le_mul_right
  let M:=responder A.time R rows
  let t:=GGMRoutine.tT A.time 0 M
  have d:=GGMRoutine.linDescFactor_routM_le A.time 0 M t
  have c:=GGMRoutine.tT_le A.time 0 M
  have m:=size A.time R B rows h
  unfold linFactor;dsimp only [overhead]
  apply Nat.add_le_add
  · apply d.trans;apply Nat.mul_le_mul_left;apply Nat.pow_le_pow_left
    dsimp [GGMRoutine.XX,M];omega
  · have e : GGMRoutine.XX A.time 0 M ≤ A.time+localCost A.time R rows.length B+1 := by
      dsimp [GGMRoutine.XX,M];omega
    have := c.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left e 2));change GGMRoutine.tT A.time 0 M + 2*R + 4*1+22 ≤ _;omega

noncomputable def planted (A : Machine 1) (N R : ℕ) (rows : Table) (pre post : W) :=
  (SessionSplice.insertM pre post N).andThenLin (simulate A R rows)

theorem plant (A : Machine 1) (N R : ℕ) (rows : Table) (fit : Fits R rows) (pre post y : W)
    (hy : y.length≤N) : (planted A N R rows pre post).run y =
    (A.runWith (host rows) (pre++MultiTapeTM.frame y++post) ()).map Prod.fst := by
  rw [planted,Machine.run_andThenLin,SessionSplice.insert_run _ _ _ _ hy,PMF.pure_bind,run _ _ _ fit]

end Foundations.RevealTapeDriver
