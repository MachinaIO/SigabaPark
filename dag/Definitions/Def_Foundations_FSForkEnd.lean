import Definitions.Def_Foundations_FSForkController

/-! # ROM signature fork acceptance and transcript extraction packet
Each completed pass retains its named challenge with its payload and presence bit.
The tape checks both presence bits, compares the indices and requires distinct
challenges. The success output contains the index and both payloads in order. -/
namespace Foundations.FSForkEnd
open Cslib SigabaNeo ROM SigabaNeo.Tape SigabaNeo.Tape.Prog GlueP GGMHM ElGamalM
open Yao.PrepWriter Cascade.PacketRoute FSForkController
def held {r : ℕ} (j : Option (Fin r)) (c v : ROM.Word) := result j (encodeTuple [[j.isSome],c,v])
def emit (B : ℕ) := test 9 0 (test 12 0 (test 15 0
  (test 16 0 (lit []) (tuple [field B 7,field B 14,field B 11])) (lit [])) (lit [])) (lit [])
def code (B : ℕ) : Prog 42 := rdL 1 39 (B+1) [5,6] ⨾ rdL 2 39 (B+1) [7,8] ⨾
  rdL 6 39 (B+1) [9,10,11] ⨾ rdL 8 39 (B+1) [12,13,14] ⨾ .prim (.eq 5 7 15) ⨾ .prim (.eq 10 13 16) ⨾ (emit B).code 0
theorem flags (B : ℕ) : (code B).LoopFree ∧ (code B).CoinFree :=
  ⟨⟨lf_rdL ..,lf_rdL ..,lf_rdL ..,lf_rdL ..,trivial,trivial,(emit B).lf _⟩,
   EtMR.cf_seq2 (cf_rdL ..) (EtMR.cf_seq2 (cf_rdL ..) (EtMR.cf_seq2 (cf_rdL ..)
    (EtMR.cf_seq2 (cf_rdL ..) (EtMR.cf_seq2 rfl (EtMR.cf_seq2 rfl ((emit B).cf _))))))⟩
noncomputable def machine (B : ℕ) := parseM [1,2,3,4] (code B) (B+1) B
def indexOut {r : ℕ} (j k : Option (Fin r)) (c d x y : ROM.Word) : ROM.Word :=
  match j with
  | none => []
  | some i => if k=some i ∧ c≠d then encodeTuple [index j,x,y] else []
theorem law {r : ℕ} (B : ℕ) (j k : Option (Fin r)) (c d x y a b : ROM.Word)
    (fit : (encodeTuple [held k d y,held j c x,a,b]).length≤B) :
    (machine B).run (encodeTuple [held k d y,held j c x,a,b])=PMF.pure (indexOut j k c d x y) := by
  let q := fun (i : Option (Fin r)) (w v : ROM.Word) => encodeTuple [[i.isSome],w,v]
  let ws := [held k d y,held j c x,a,b]
  have l (w : ROM.Word) (hw : w∈ws) : w.length≤B := (field_len _ w hw).trans fit
  have h1 (w : ROM.Word) (hw : w∈[index k,q k d y]) := (field_len _ w hw).trans (l (held k d y) (by simp [ws]))
  have h2 (w : ROM.Word) (hw : w∈[index j,q j c x]) := (field_len _ w hw).trans (l (held j c x) (by simp [ws]))
  have h3 (w : ROM.Word) (hw : w∈[[k.isSome],d,y]) := (field_len _ w hw).trans (h1 (q k d y) (by simp))
  have h4 (w : ROM.Word) (hw : w∈[[j.isSome],c,x]) := (field_len _ w hw).trans (h2 (q j c x) (by simp))
  rw [machine,run_parseM _ (by unfold Reserved;decide) _ (flags ..).1 (flags ..).2 _ _ _ rfl
    (fun w hw => Nat.lt_succ_of_le (l w hw)) fit]
  simp only [code,run_seq,run_prim]
  rw [run_rdL (x:=1) (d:=39) (by decide) (B+1) [5,6] [index k,q k d y] [] _ rfl (by decide) (by decide)
    (fun w h => Nat.lt_succ_of_le (h1 w h)) (by simp [ws,held,result,q,ld,updApp]) rfl]
  rw [run_rdL (x:=2) (d:=39) (by decide) (B+1) [7,8] [index j,q j c x] [] _ rfl (by decide) (by decide)
    (fun w h => Nat.lt_succ_of_le (h2 w h)) (by simp [ws,held,result,q,ld,updApp]) rfl]
  rw [run_rdL (x:=6) (d:=39) (by decide) (B+1) [9,10,11] [[k.isSome],d,y] [] _ rfl (by decide) (by decide)
    (fun w h => Nat.lt_succ_of_le (h3 w h)) (by simp [ws,ld,updApp,q]) rfl]
  rw [run_rdL (x:=8) (d:=39) (by decide) (B+1) [12,13,14] [[j.isSome],c,x] [] _ rfl (by decide) (by decide)
    (fun w h => Nat.lt_succ_of_le (h4 w h)) (by simp [ws,ld,updApp,q]) rfl]
  rw [(emit B).run_code _ _ (by simp [Prim.apply,ws,ld,updApp])]
  have ix := List.take_of_length_le (h2 (index j) (by simp))
  have xx := List.take_of_length_le (h4 x (by simp))
  have yy := List.take_of_length_le (h3 y (by simp))
  simp (config:={decide:=true}) [emit,test,value_tuple,field,slice,lit,put,env,port,ld,updApp,ws,Prim.apply,
    Function.update_apply,Yao.QueryBytes.enc_zero,hd,ix,xx,yy]
  cases j <;> cases k <;> simp [indexOut,index,Fin.ext_iff,eq_comm,and_comm] <;> split_ifs <;> simp_all
theorem cost (B : ℕ) : (machine B).cost≤KM*(2000*(B+1))^2 := by
  apply (cost_parseM_le _ (flags ..).1 _ _).trans
  apply Nat.mul_le_mul_left;apply Nat.pow_le_pow_left
  have w := (emit B).count 0
  have wb : (emit B).bound≤150*(B+1) := by simp [emit,test,tuple,field,slice,lit,cat,framed];omega
  simp [code,pcount,pcount_rdL];omega
end Foundations.FSForkEnd
