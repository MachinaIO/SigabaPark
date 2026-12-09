import Definitions.Def_Foundations_SigncryptionXYMachine
import Definitions.Def_Foundations_FDHNativeRelay

/-! # Fixed-width compiled chosen-identity services in the adaptive signcryption games
The same two wrappers serve every query in a run. The adversary clock bounds the
serialized request, the legal identity lengths bound the selected pair, and the
key generator's output clock bounds each stored secret key. -/
namespace Foundations.SigncryptionXYGame
open SigabaNeo Cslib ROM Signcryption SigncryptionXYMachine
abbrev Joint := GameState × ROM.State
def width (p : Signcryption.Params) (i : ROMSigncryption.Implementation) (T : ℕ) :=
  T+(paramsWord p).length+p.idLens.sup id+(i.machine Alg.keyGen).time
def Good (p : Signcryption.Params) (i : ROMSigncryption.Implementation) (s : GameState) :=
  ∀ S R,s.ids=some (S,R) → IsId p S ∧ IsId p R ∧
    s.keyS.2.length≤(i.machine Alg.keyGen).time ∧ s.keyR.2.length≤(i.machine Alg.keyGen).time

theorem key (h : ROM.Params) (p : Signcryption.Params) (i : ROMSigncryption.Implementation)
    (s : ROM.State) (k : (Word × Word) × ROM.State) (hk : k∈(ROMSigncryption.gen h p i s).support) :
    k.1.2.length≤(i.machine Alg.keyGen).time := by
  change k∈((i.run h Alg.keyGen (paramsWord p) [] s).bind _).support at hk
  obtain ⟨r,hr,hk⟩ := (PMF.mem_support_bind_iff ..).mp hk
  obtain ⟨⟨w,s'⟩,hw,rfl⟩ := (PMF.mem_support_map_iff ..).mp hr
  change k∈(PMF.pure _).support at hk
  rw [PMF.mem_support_pure_iff] at hk
  subst k
  exact (SchnorrID.length_getD_decodeTuple_le _ _ _).trans
    ((i.machine Alg.keyGen).machine.length_output_runOracle_le _ _ _ _ _ _ hw)

theorem preserved (h : ROM.Params) (p : Signcryption.Params) (i : ROMSigncryption.Implementation)
    (cca forward b : Bool) (q : Fin 5 × Word) (s : Joint) (hs : Good p i s.1)
    (r : Word × Joint) (hr : r∈(ROMSigncryption.handler h p i cca forward b q s).support) :
    Good p i r.2.1 := by
  unfold ROMSigncryption.handler at hr
  dsimp only at hr
  split at hr
  · split at hr
    · split at hr
      next valid =>
        obtain ⟨k,hk,hr⟩ := (PMF.mem_support_bind_iff ..).mp hr
        obtain ⟨l,hl,rfl⟩ := (PMF.mem_support_map_iff ..).mp hr
        intro S R ids
        cases ids
        exact ⟨valid.1,valid.2.1,key h p i _ k hk,key h p i _ l hl⟩
      · rw [PMF.mem_support_pure_iff] at hr; exact hr ▸ hs
    · rw [PMF.mem_support_pure_iff] at hr; exact hr ▸ hs
  · repeat' first
      | (rw [PMF.mem_support_pure_iff] at hr; exact hr ▸ hs)
      | (obtain ⟨z,_,rfl⟩ := (PMF.mem_support_map_iff ..).mp hr; exact hs)
      | split at hr

noncomputable def handler (h : ROM.Params) (p : Signcryption.Params) (i : ROMSigncryption.Implementation)
    (T : ℕ) (cca forward b : Bool) (q : Fin 5 × Word) : StateT Joint PMF Word :=
  if q.1=xyEncOp then jointCall h p i true (width p i T) q.2
  else if q.1=xyDecOp then jointCall h p i false (width p i T) q.2
  else ROMSigncryption.handler h p i cca forward b q

theorem one (h : ROM.Params) (p : Signcryption.Params) (i : ROMSigncryption.Implementation)
    (T : ℕ) (cca forward b : Bool) (q : Fin 5 × Word) (s : Joint) (hs : Good p i s.1) (hlen : q.2.length≤T) :
    handler h p i T cca forward b q s = ROMSigncryption.handler h p i cca forward b q s := by
  have sz (S R : Word) (he : s.1.ids=some (S,R)) : ∀ z∈[paramsWord p,S,R,s.1.keyS.2,s.1.keyR.2,q.2],
      z.length≤width p i T := by
    obtain ⟨ls,lr,ks,kr⟩ := hs S R he
    have lS : S.length≤p.idLens.sup id := Finset.le_sup (f:=id) ls
    have lR : R.length≤p.idLens.sup id := Finset.le_sup (f:=id) lr
    intro z hz; simp at hz; unfold width
    rcases hz with h|h|h|h|h|h <;> rw [h] <;> omega
  rcases q with ⟨o,w⟩
  unfold handler
  split
  next eq => cases eq; exact gameCall h p i true cca forward b _ _ _ sz
  split
  next eq => cases eq; exact gameCall h p i false cca forward b _ _ _ sz
  rfl

theorem run {ops : ℕ} (h : ROM.Params) (p : Signcryption.Params) (i : ROMSigncryption.Implementation)
    (channel : Fin ops → Fin 5) (cca forward b : Bool) (A : Machine (ops+1)) (input : Word) :
    runAdversary h A (fun q => handler h p i A.time cca forward b (channel q.1,q.2)) input ({},empty) =
    runAdversary h A (fun q => ROMSigncryption.handler h p i cca forward b (channel q.1,q.2)) input ({},empty) := by
  let O : Fin (ops+1) × Word → StateT Joint PMF Word := fun (q : Fin (ops+1) × Word) => Fin.lastCases
    (liftGame (ROM.hash h true q.2)) (fun j => ROMSigncryption.handler h p i cca forward b (channel j,q.2)) q.1
  let C : Fin (ops+1) × Word → StateT Joint PMF Word := fun (q : Fin (ops+1) × Word) => Fin.lastCases
    (liftGame (ROM.hash h true q.2)) (fun j => handler h p i A.time cca forward b (channel j,q.2)) q.1
  let H := fun (q : Fin (ops+1) × Word) => if q.2.length≤A.time then C q else O q
  have point (q : Fin (ops+1) × Word) (s : Joint) (hs : Good p i s.1) : H q s=O q s := by
    unfold H; split
    next len =>
      rcases q with ⟨o,w⟩
      induction o using Fin.lastCases with
      | last => simp [C,O]
      | cast j => simpa [C,O] using one h p i A.time cca forward b (channel j,w) s hs len
    rfl
  have keep (q : Fin (ops+1) × Word) (s : Joint) (hs : Good p i s.1) (a : Word) (z : Joint)
      (hz : (a,z)∈(O q s).support) : Good p i z.1 := by
    rcases q with ⟨o,w⟩
    induction o using Fin.lastCases with
    | last =>
      simp [O,liftGame] at hz
      obtain ⟨r,_,e⟩ := hz
      exact e ▸ hs
    | cast j => exact preserved h p i cca forward b (channel j,w) s hs (a,z) (by simpa [O] using hz)
  have eq := ProbOracleComp.runWith_map_state_of_invariant O H id (fun s => Good p i s.1) keep
    (by intro q s hs;rw [show H q (id s)=O q s from point q s hs];exact PMF.map_id _)
    (A.machine.runOracle A.time input) (({} : GameState),empty) (by intro S R he;cases he)
  change (A.runWith O input ({},empty)).map id = A.runWith H input ({},empty) at eq
  rw [PMF.map_id] at eq
  exact (FDHNativeRelay.agree_calls A input C H (fun q hq => by simp [H,hq]) _).trans eq.symm

noncomputable def ci (h : ROM.Params) (p : Signcryption.Params) (i : ROMSigncryption.Implementation)
    (A : Machine 5) : PMF CIOutcome := do
  let (c,s,r) ← runAdversary h A (ops:=4)
    (fun q => handler h p i A.time false false false (ciChannel q.1,q.2)) (paramsWord p) ({},empty)
  match s.ids with
  | none => return (c,s,[])
  | some (S,R) =>
    let m ← ROMSigncryption.decrypt h p i s.keyS.1 S s.keyR.2 R c r
    return (c,s,m.1)

noncomputable def cca (h : ROM.Params) (p : Signcryption.Params) (i : ROMSigncryption.Implementation)
    (forward b : Bool) (A : Machine 6) :=
  runAdversary h A (ops:=5) (handler h p i A.time true forward b) (paramsWord p) ({},empty)

theorem games (h : ROM.Params) (p : Signcryption.Params) (i : ROMSigncryption.Implementation) :
    (∀ A,ci h p i A=ROMSigncryption.ciExp h p i A) ∧
    (∀ forward b A,cca h p i forward b A=ROMSigncryption.ccaExp h p i forward b A) := by
  constructor
  · intro A;unfold ci ROMSigncryption.ciExp
    rw [run h p i ciChannel]
    congr 1
  · intro forward b A;exact run h p i id true forward b A (paramsWord p)


/-- A single polynomial bounds the actual width selected by both adaptive games
and charges the descriptions of the three signcryption primitives. -/
theorem gameCost : ∃ K d : ℕ,∀ (p : Signcryption.Params) (i : ROMSigncryption.Implementation)
    (T : ℕ) (enc : Bool), (wrapper p i enc (width p i T)).cost ≤
      K*(T+(paramsWord p).length+(i.machine Alg.keyGen).cost+(i.machine Alg.enc).cost+
        (i.machine Alg.dec).cost+1)^d := by
  let size := fun x : ℕ × ℕ => x.1+x.2
  have lin1 : MerkleBounds.Poly size (fun x => x.1) := MerkleBounds.linear (by intro x;dsimp [size];omega)
  have lin2 : MerkleBounds.Poly size (fun x => x.2) := MerkleBounds.linear (by intro x;dsimp [size];omega)
  let D := fun Q => GGMHM.KM*(12*Q+6+6*(8*(Q+1)+2)+((5*(8*Q+4)+9)*(Q+1)^4+1)+1000*(Q+1)+2)^2
  have h : MerkleBounds.Poly size (fun x => (x.2+29)*(2*(D x.1+2)^2*D x.1)) := by
    unfold D
    repeat' first | with_reducible assumption | with_reducible exact MerkleBounds.const _ | with_reducible apply MerkleBounds.Poly.pow | with_reducible apply MerkleBounds.Poly.add | with_reducible apply MerkleBounds.Poly.mul
  obtain ⟨K,d,h⟩ := h
  refine ⟨K*3^d,d,?_⟩
  intro p i T enc
  let B := T+(paramsWord p).length+(i.machine Alg.keyGen).cost+(i.machine Alg.enc).cost+(i.machine Alg.dec).cost+1
  have ids : p.idLens.sup id ≤ (encFinset p.idLens).length :=
    Finset.sup_le fun _ hx => ElGamalM.le_length_encFinset hx
  have pw : (encFinset p.idLens).length ≤ (paramsWord p).length :=
    SchnorrID.length_le_encodeTuple_of_mem (xs:=[unary p.secBits,encFinset p.idLens,encFinset p.msgLens]) (by simp)
  have time (a : Alg) : (i.machine a).time≤(i.machine a).cost := by unfold Machine.cost;omega
  have W : width p i T ≤ 2*B-1 := by
    have := time Alg.keyGen
    unfold width B;omega
  have L : limit i enc ≤ B := by
    have h1 := time Alg.enc
    have h2 := time Alg.dec
    cases enc <;> unfold limit alg B <;> simp only [Bool.false_eq_true,ite_false,ite_true] <;> omega
  have pos : 1≤B := by unfold B;omega
  apply ((SigncryptionXYMachine.cost p i enc _).trans (h (width p i T,limit i enc))).trans
  have b : size (width p i T,limit i enc)+1≤3*B := by dsimp [size];omega
  simpa only [mul_pow,←Nat.mul_assoc,B] using (Nat.mul_le_mul_left K (Nat.pow_le_pow_left b d))

end Foundations.SigncryptionXYGame
