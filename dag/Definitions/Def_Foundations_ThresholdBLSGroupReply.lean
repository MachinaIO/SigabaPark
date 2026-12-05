import Definitions.Def_Foundations_ThresholdBLSGroupTape
import Definitions.Def_Foundations_ThresholdBLSReply

/-! A grouped span signing processor preserves rejection even for rosters with zero rows. -/
namespace Foundations.ThresholdBLSGroupReply
open SigabaNeo SigabaNeo.Tape.Prog Cslib Turing Pairing ThresholdBLSLinear
open ThresholdBLSRowTape ThresholdBLSSelection RSAHashWires RSAHashStages ShamirRoot
open PrimeShamirTapeSchemes (pack)
variable {N : ℕ} (counts : Fin N → ℕ)

def indices := List.ofFn fun i : Fin N => List.ofFn fun j : Fin (counts i) => (⟨i,j⟩ : Row counts)
def order := (indices counts).flatten
def row (i : Fin (order counts).length) := (order counts)[i.val]

theorem length_order : (order counts).length=(List.ofFn counts).sum := by
  simp [order,indices,List.length_flatten,List.map_ofFn,Function.comp_def]

theorem flatten_enc (xs : List (List W)) :
    encodeTuple xs.flatten=(xs.map encodeTuple).flatten := by
  induction xs with
  | nil => rfl
  | cons b bs ih =>
    simp only [List.flatten_cons,List.map_cons,←ih]
    induction b with
    | nil => simp [encodeTuple_nil]
    | cons y ys ih => simp [encodeTuple_cons,ih,List.append_assoc]

theorem flat (ss : Row counts → W) :
    encodeTuple (List.ofFn fun i => ss (row counts i))=
      ((List.ofFn fun i : Fin N => List.ofFn fun j : Fin (counts i) => ss ⟨i,j⟩).map encodeTuple).flatten := by
  have h : (List.ofFn fun i => ss (row counts i))=(order counts).map ss := by
    apply List.ext_getElem <;> simp [row]
  rw [h,order,List.map_flatten,flatten_enc]
  simp [indices,List.map_ofFn,Function.comp_def]

variable (P : Certified.Params)
def L := ThresholdBLSGroupTape.total (g1Width P) (List.ofFn counts)
noncomputable def group := ShamirRoot.seq (routeN (L counts P) [] (.framed .input))
    (ThresholdBLSGroupTape.machine (g1Width P) (List.ofFn counts))

theorem group_run (ss : Row counts → W) (hs : ∀ i,(ss i).length=g1Width P) :
    (group counts P).M.run (encodeTuple (List.ofFn fun i => ss (row counts i)))=
      PMF.pure (grouped counts ss) := by
  let x := encodeTuple (List.ofFn fun i => ss (row counts i))
  have hx : x.length=L counts P := by
    rw [show x.length=_ from ThresholdBLSGroupTape.block_len (g1Width P) _ (by
      intro a ha;obtain ⟨i,rfl⟩ := List.mem_ofFn.mp ha;exact hs _)]
    simp [L,ThresholdBLSGroupTape.total,length_order]
  have h : (routeN (L counts P) [] (.framed .input)).M.run x=PMF.pure (encodeTuple [x]) := by
    rw [routeN,routing _ _ _ _ hx]
    simp [eval,frame_id,encodeTuple_cons,encodeTuple_nil]
  rw [group,followed _ _ _ _ h,show x=_ from flat counts ss]
  exact ThresholdBLSGroupTape.grouped counts _ ss hs

noncomputable def stage :=
  let n := (order counts).length
  branch (bytes (ThresholdBLSReply.sizes P n))
    (ShamirRoot.seq (ThresholdBLSReply.yes P n) (group counts P))
    (route (ThresholdBLSReply.sizes P n) (.literal []))

noncomputable def machine (B : ℕ) :=
  (ThresholdBLSReplyPacket.machine B (k P*(order counts).length) (g1Width P)).andThenLin (stage counts P).M

theorem rejected (B : ℕ) (h c b v : W) (hr : (encodeTuple [[],h]).length≤B)
    (hp : (encodeTuple [c,b,v]).length≤B) :
    (machine counts P B).run (encodeTuple [encodeTuple [[],h],encodeTuple [c,b,v]])=PMF.pure [] := by
  let n := (order counts).length
  let z := List.replicate (k P*n) false
  let y := List.replicate (g1Width P) false
  let ws := [[false],z,y,z,y]
  have hl : ws.map List.length=ThresholdBLSReply.sizes P n := by simp [ws,z,y,ThresholdBLSReply.sizes]
  rw [machine,Machine.run_andThenLin,ThresholdBLSReplyPacket.run _ _ _ _ _ _ _ _ hr hp,if_pos rfl,PMF.pure_bind]
  change (stage counts P).M.run (encodeTuple ws)=_
  rw [stage,branch_run _ _ _ _ (by rw [enc_len,hl])]
  exact route_run _ _ ws hl

set_option maxHeartbeats 800000 in
theorem accepted {R : Type} [AddCommGroup R] [Module (F P) R] [Fintype R]
    (mat : Row counts → ThresholdSpanSharing.Form (F P) R) (u r : R) (a h : F P) (v : W) (B : ℕ)
    (hr : (encodeTuple [sign P a h,encode P h]).length≤B)
    (hp : (encodeTuple [pack (k P) (ThresholdBLSEmbedding.slope P (mat ∘ row counts) u),
      pack (k P) (ThresholdBLSEmbedding.offset P (mat ∘ row counts) r),v]).length≤B) :
    (machine counts P B).run (encodeTuple [encodeTuple [sign P a h,encode P h],
      encodeTuple [pack (k P) (ThresholdBLSEmbedding.slope P (mat ∘ row counts) u),
      pack (k P) (ThresholdBLSEmbedding.offset P (mat ∘ row counts) r),v]])=
        PMF.pure (grouped counts fun i => sign P (mat i (a,r+a • u)) h) := by
  let n := (order counts).length
  let c := pack (k P) (ThresholdBLSEmbedding.slope P (mat ∘ row counts) u)
  let b := pack (k P) (ThresholdBLSEmbedding.offset P (mat ∘ row counts) r)
  let ws := [[true],c,sign P a h,b,encode P h]
  have hl : ws.map List.length=ThresholdBLSReply.sizes P n := by simp [ws,c,b,n,ThresholdBLSReply.sizes,sign,g1_len]
  have ne : sign P a h≠[] := by
    intro e
    have eq := congrArg List.length e
    simp [sign,g1_len,g1Width,CurvePoint.size] at eq
  rw [machine,Machine.run_andThenLin,ThresholdBLSReplyPacket.run _ _ _ _ _ _ _ _ hr hp,if_neg ne,PMF.pure_bind]
  change (stage counts P).M.run (encodeTuple ws)=_
  rw [stage,branch_run _ _ _ _ (by rw [enc_len,hl])]
  have vec := ThresholdBLSVectors.signing_vector P (mat ∘ row counts) u r a h
  have yes : (ThresholdBLSReply.yes P n).M.run (encodeTuple ws)=PMF.pure
      (encodeTuple (List.ofFn fun i => sign P (mat (row counts i) (a,r+a • u)) h)) := by
    rw [ThresholdBLSReply.yes,followed _ _ _ _ (route_run _ _ ws hl)]
    exact vec
  change (ShamirRoot.seq (ThresholdBLSReply.yes P n) (group counts P)).M.run (encodeTuple ws)=_
  rw [followed _ _ _ _ yes]
  exact group_run counts P (fun i => sign P (mat i (a,r+a • u)) h) (fun _ => g1_len ..)

end Foundations.ThresholdBLSGroupReply
