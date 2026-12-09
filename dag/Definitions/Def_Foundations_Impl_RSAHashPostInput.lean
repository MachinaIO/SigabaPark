import Definitions.Def_Foundations_Impl_RSAHashSetupCost

/-! # Decoding collision witnesses into fixed-width arithmetic operands
The outer pair contains the finder response and the public key. The first frame
is itself a pair of framed messages. The output is a flat concatenation of n,
y, two positive encoded message bases, and the two exponent words. -/
namespace Foundations.RSAHashPostInput
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog SigabaNeo.Lattices.Algo Cslib Turing
open NumberKit DHM RSATDF.Gen RSAHashWords

def capacity (L B : ℕ) := 8*(L+B)+4*(L+3)+6

def code (L B : ℕ) : Prog 9 :=
  unframeN 2 0 (4*(L+B)+2) ⨾ unframeN 1 0 (2*(L+3)) ⨾
    unframeN 3 2 (L+B) ⨾ unframeN 4 2 (L+B) ⨾
    moveN 1 3 L ⨾ emitW 1 [true,false,false] ⨾
    moveN 1 4 L ⨾ emitW 1 [true,false,false] ⨾
    moveN 1 3 B ⨾ moveN 1 4 B

noncomputable def machine (L B : ℕ) := (XProg.prog (code L B)).toMachineB 0 1 (capacity L B)

private theorem read {o i : Fin 9} (h : o≠i) (s : Store 9) (cap : ℕ) (u : List Bool)
    (us : List (List Bool)) (hu : u.length=cap) (hs : s i=encodeTuple (u::us)) (ho : s o=[]) :
    run (unframeN o i cap) s = Function.update (Function.update s o u) i (encodeTuple us) := by
  rw [←hu,run_unframeN h u (encodeTuple us) _ (by rw [hs,encodeTuple_cons]),ho,List.nil_append]

private theorem cf (L B : ℕ) : (code L B).CoinFree := by
  simp only [code,Prog.CoinFree,Prog.coinFreeB,Bool.and_eq_true]
  exact ⟨cf_unframeN ..,cf_unframeN ..,cf_unframeN ..,cf_unframeN ..,coinFree_moveN ..,
    coinFree_emitW ..,coinFree_moveN ..,coinFree_emitW ..,coinFree_moveN ..,coinFree_moveN ..⟩

theorem run_machine (L B n y : ℕ) (l l' b b' : List Bool) (hl : l.length=L) (hl' : l'.length=L)
    (hb : b.length=B) (hb' : b'.length=B) :
    let w := L+3
    (machine L B).run (encodeTuple [encodeTuple [l++b,l'++b'],toBits w n ++ toBits w y]) =
      PMF.pure (toBits w n ++ toBits w y ++ toBits w (base l) ++ toBits w (base l') ++ b ++ b') := by
  dsimp only
  let k := toBits (L+3) n ++ toBits (L+3) y
  let r := encodeTuple [l++b,l'++b']
  have hr : r.length=4*(L+B)+2 := by simp [r,encodeTuple_cons,encodeTuple_nil,hl,hb,hl',hb'];omega
  have hk : k.length=2*(L+3) := by simp [k];omega
  have ha : (encodeTuple [r,k]).length≤capacity L B+1 := by
    simp [encodeTuple_cons,encodeTuple_nil,hr,hk,capacity];omega
  have wf : (code L B).WF := ⟨wf_unframeN ..,wf_unframeN ..,wf_unframeN ..,wf_unframeN ..,
    wf_moveN ..,wf_emitW ..,wf_moveN ..,wf_emitW ..,wf_moveN ..,wf_moveN ..⟩
  change (machine L B).run (encodeTuple [r,k]) = _
  rw [machine,XProg.run_toMachineB (.prog (code L B)) wf,XProg.law_eq_run_flat_cf (.prog (code L B)) (cf L B),
    PMF.pure_map,List.take_of_length_le ha]
  apply congrArg PMF.pure
  change run (code L B) (inputStore 0 (encodeTuple [r,k])) 1=_
  simp only [code,run_seq]
  rw [read (by decide : (2:Fin 9)≠0) _ _ r [k] hr (by simp [inputStore]) (by simp [inputStore]),
    read (by decide : (1:Fin 9)≠0) _ _ k [] hk (by simp) (by simp [inputStore]),
    read (by decide : (3:Fin 9)≠2) _ _ (l++b) [l'++b'] (by simp [hl,hb]) (by simp [r]) (by simp [inputStore]),
    read (by decide : (4:Fin 9)≠2) _ _ (l'++b') [] (by simp [hl',hb']) (by simp) (by simp [inputStore])]
  have baseword (u : List Bool) (h : u.length=L) : u++[true,false,false]=toBits (L+3) (base u) := by
    apply RSATDF.InvModP.word_eq (by simp [h])
    simpa [base,List.append_assoc] using RSATDF.InvModP.val_append_rep (u++[true]) 2
  have take (u v : List Bool) (h : u.length=L) : (u++v).take L=u := by rw [←h,List.take_left]
  have drop (u v : List Bool) (h : u.length=L) : (u++v).drop L=v := by rw [←h,List.drop_left]
  simp (config := {decide := true}) only [run_moveN (by decide : (1:Fin 9)≠3),
    run_moveN (by decide : (1:Fin 9)≠4),run_emitW,Function.update_self,Function.update_of_ne,
    ne_eq,not_false_eq_true,take _ _ hl,take _ _ hl',drop _ _ hl,drop _ _ hl',
    List.take_of_length_le hb.le,List.take_of_length_le hb'.le,k,List.append_assoc]
  simp [←baseword l hl,←baseword l' hl',List.append_assoc]

def bound (L B : ℕ) := NaorCommitment.Tapes.compiledBound (capacity L B) (32*(L+B)+50)

theorem cost (L B : ℕ) : (machine L B).cost ≤ bound L B := by
  have lf : (code L B).LoopFree := ⟨lf_unframeN ..,lf_unframeN ..,lf_unframeN ..,lf_unframeN ..,
    lf_moveN' ..,lf_emitW ..,lf_moveN' ..,lf_emitW ..,lf_moveN' ..,lf_moveN' ..⟩
  have hc : pcount (code L B) ≤ 32*(L+B)+50 := by
    simp [code,pcount,pcount_unframeN,pcount_emitW,pcount_moveN']; omega
  apply (NaorCommitment.Tapes.compile_cost (code L B) lf (capacity L B)).trans
  unfold bound NaorCommitment.Tapes.compiledBound progClock primTime
  dsimp only
  gcongr

/-- Arithmetic on the decoded operands suffices on genuine collisions. -/
def Numeric (rp : RSA.Params) (B : ℕ) (M : Machine) : Prop :=
  let w := 2*rp.primeBits
  ∀ n y a a' b b', (∃ pq∈RSA.primePairs rp.primeBits rp.e, n=RSATDF.modOf pq) →
    n<2^w → y<n → y.Coprime n → (∃ x<n, x.Coprime n ∧ x^rp.e%n=y) →
    0<a → a<n → 0<a' → a'<n → b<2^B → b'<2^B → (a,b)≠(a',b') →
    a^rp.e*y^b%n = a'^rp.e*y^b'%n →
    M.run (toBits w n ++ toBits w y ++ toBits w a ++ toBits w a' ++ toBits B b ++ toBits B b') =
      PMF.pure (RSA.natWord w (root n rp.e y a a' b b'))

noncomputable def post (rp : RSA.Params) (B : ℕ) (M : Machine) :=
  (machine (RSAHashReduction.low rp) B).andThenLin M

theorem post_law {rp B M} (hl : 3≤rp.primeBits) (hM : Numeric rp B M) :
    RSAHashReduction.Post rp B (post rp B M) := by
  intro n y m m' hn hy hm hm' hpq hunit himage hneq heq
  let L := RSAHashReduction.low rp
  let l := m.take L
  let l' := m'.take L
  let u := m.drop L
  let u' := m'.drop L
  have hw : L+3=2*rp.primeBits := by dsimp [L,RSAHashReduction.low]; omega
  have h₁ : l.length=L := by simp [l,hm,L]
  have h₂ : l'.length=L := by simp [l',hm',L]
  have h₃ : u.length=B := by simp [u,hm,L]
  have h₄ : u'.length=B := by simp [u',hm',L]
  have hnn : 2^(L+1)≤n := by
    obtain ⟨pq,hpq,rfl⟩ := hpq
    have h : pq.1∈RSA.goodPrimes rp.primeBits rp.e ∧ pq.2∈RSA.goodPrimes rp.primeBits rp.e :=
      (Finset.mem_product.mp (Finset.mem_filter.mp hpq).1)
    rw [show L+1=(rp.primeBits-1)+(rp.primeBits-1) by omega,pow_add]
    exact Nat.mul_le_mul (RSATDF.mem_goodPrimes h.1).1 (RSATDF.mem_goodPrimes h.2).1
  have small (v : List Bool) (h : v.length=L) : base v<n :=
    (val_lt (v++[true])).trans_le (by simpa [h] using hnn)
  have hI := run_machine L B n y l l' u u' h₁ h₂ h₃ h₄
  have hsplit : l++u=m := List.take_append_drop .. 
  have hsplit' : l'++u'=m' := List.take_append_drop ..
  rw [hsplit,hsplit',hw] at hI
  rw [post,Machine.run_andThenLin,RSAHashReduction.key,hI,PMF.pure_bind]
  have h := hM n y (base l) (base l') (val u) (val u') hpq hn hy hunit himage (base_pos _) (small l h₁)
    (base_pos _) (small l' h₂) (h₃ ▸ val_lt u) (h₄ ▸ val_lt u')
    (pair_inj (h₁.trans h₂.symm) (h₃.trans h₄.symm) (by simpa [hsplit,hsplit'] using hneq)) heq
  have eu : toBits B (val u)=u := h₃ ▸ toBits_val u
  have ev : toBits B (val u')=u' := h₄ ▸ toBits_val u'
  simpa only [eu,ev,RSAHashReduction.ans,l,l',u,u',L] using h

theorem post_cost (rp : RSA.Params) (B : ℕ) (M : Machine) :
    (post rp B M).cost ≤ 500000*bound (RSAHashReduction.low rp) B*M.cost :=
  (Machine.cost_andThenLin_le_mul ..).trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (cost ..)))

end Foundations.RSAHashPostInput
