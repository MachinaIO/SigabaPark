import Definitions.Def_Foundations_MerkleTree_VerifyPrep
import Definitions.Def_Foundations_MerkleTree_VerifyFinish

/-! # The explicit Merkle verifier on arbitrary encoded inputs -/
namespace Foundations.MerkleTree.MTV
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib Turing MTP MTP.Pattern MTQ MTS MTL GlueP GGMHM

def stateCap (q : Params) (pwh : List Bool) (T : ℕ) :=
  stB pwh.length 0 (wmQ q) (q.depth+1) (q.depth+1) (q.depth+2) (q.depth+1) (q.depth+1)+6*T
noncomputable def single (q : Params) (pw pwh : List Bool) (Mh : Machine) (T : ℕ) :=
  loopM Mh pwh (2*Mh.time+1+stateCap q pwh T+bound q pw T) (stateCap q pwh T) (bound q pw T) (q.depth+2)
def finCap (t v : ℕ) := 4*(v+t+5)
noncomputable def verifier (q : Params) (pw pwh : List Bool) (Mh : Machine) (T : ℕ) :=
  let P := prep q pw T
  let L := single q pw pwh Mh T
  Carry.carry P L (finishM (finCap q.digestLen L.time)) P.time

theorem deterministic_verifier (q : Params) (pw pwh : List Bool) (Mh : Machine) (hM : Mh.Deterministic) (T : ℕ) :
    (verifier q pw pwh Mh T).Deterministic :=
  Carry.deterministic_carry _ _ _ _ (det_prep q pw T) (deterministic_loopM _ hM _ _ _ _ _) (det_finishM _)

theorem len_pure (M : Machine) (x y : List Bool) (h : M.run x=PMF.pure y) : y.length ≤ M.time :=
  MLoop.length_le_time_of_mem_run M x y (by rw [h]; simp)

theorem single_law (q : Params) (pw pwh l x y : List Bool) (ss : List (List Bool)) (j T : ℕ) (Mh : Machine)
    (F : List Bool → List Bool) (hl : l.length ≤ T) (hx : x.length=q.itemLen) (hs : ss.length=q.depth)
    (ht : ∀ w ∈ ss, w.length=q.digestLen) (hw : (wire pw l j x y ss).length ≤ lim q pw T)
    (hF : ∀ z, okL q.itemLen q.digestLen z = true →
      ∀ w ∈ (Mh.run (encodeTuple [pwh,l,z])).support, w = MultiTapeTM.frame (F z))
    (hFl : ∀ z, okL q.itemLen q.digestLen z = true → (F z).length=q.digestLen) :
    ∃ ri ro, (single q pw pwh Mh T).run (job l x ss (opsW (opsC j q.depth))) =
      PMF.pure (encodeTuple [[],encodeTuple [climb F j 0 (F x) ss],ri,ro]) := by
  have hf w (h : w.length=q.itemLen ∨ w.length=2*q.digestLen) := hFl w (by simp [okL,h])
  have he := exec_opsC F q.itemLen q.digestLen hf j x ss [] [] [] [] [] hx ht
  simp only [List.append_nil,List.nil_append,exec,hs] at he
  have ho : (opsC j q.depth).length=q.depth+1 := by simp [opsC,length_opsS]
  have hq : stB0 (wmQ q) pwh l [] (x::ss) (opsC j q.depth) ≤ stateCap q pwh T := by
    simp [stB0,stateCap,ho,hs]; omega
  have hw1 : q.itemLen ≤ wmQ q := by unfold wmQ; omega
  have hw2 : 2*q.digestLen ≤ wmQ q := by unfold wmQ; omega
  have hw3 : q.digestLen ≤ wmQ q := by omega
  have hQ : ∀ w ∈ x::ss, w.length ≤ wmQ q := by
    intro w h; rcases List.mem_cons.mp h with rfl|h
    · omega
    · rw [ht w h]; exact hw3
  have hh := run_loopM_bnd Mh F q.itemLen q.digestLen (wmQ q) pwh l [] l (x::ss) (opsC j q.depth)
    (2*Mh.time+1+stateCap q pwh T+bound q pw T) (stateCap q pwh T) (bound q pw T) _ _ _ _ he
    hF hw1 hw2 (fun z hz => (hFl z hz).le.trans hw3) hQ (job_len q pw l x y j T ss hw) (by omega) hq
  rw [ho] at hh
  exact ⟨_,_,hh⟩

theorem run_verifier (q : Params) (pw pwh l iw x y π : List Bool) (T : ℕ) (Mh : Machine)
    (F : List Bool → List Bool) (hl : l.length ≤ T)
    (hF : ∀ z, okL q.itemLen q.digestLen z = true →
      ∀ w ∈ (Mh.run (encodeTuple [pwh,l,z])).support, w = MultiTapeTM.frame (F z))
    (hFl : ∀ z, okL q.itemLen q.digestLen z = true → (F z).length=q.digestLen) :
    (verifier q pw pwh Mh T).run (encodeTuple [pw,l,iw,x,y,π]) =
    PMF.pure (encodeTuple [encBit (verifyB q F iw x y π)]) := by
  let w := encodeTuple [pw,l,iw,x,y,π]
  let L := single q pw pwh Mh T
  let P := prep q pw T
  have hp := prep_law q pw w T
  cases eh : locate q pw (w.take (lim q pw T+1)) (pairs q T) with
  | none =>
    rw [eh] at hp
    have hP : P.run w = PMF.pure (encodeTuple [[],[]]) := by simpa [reject,run_putW] using hp
    have hv : verifyB q F iw x y π = false := by
      cases hv : verifyB q F iw x y π with
      | false => rfl
      | true =>
        unfold verifyB at hv
        split at hv
        · rename_i ss hs
          simp only [decide_eq_true_eq] at hv
          obtain ⟨⟨hi,h1,h2⟩,hx,hy,ht,_⟩ := hv
          let j := iw.length-1
          have hj : j+1=iw.length := by dsimp [j]; omega
          have hm := (mem_pairs q T l.length j).2 ⟨hl,by omega⟩
          have he := List.find?_eq_none.mp eh (l.length,j) hm
          have hfit : fits (pat q pw (l.length,j)) w = true :=
            (pat_iff ..).2 ⟨l,x,y,ss,⟨rfl,hx,hy,(length_of_decodeArgs hs).1,ht⟩,by
              simp only [wire,w,hj]; rw [← hi,(length_of_decodeArgs hs).2]⟩
          rw [match_full q pw w T _ hm,hfit] at he
          contradiction
        · simp at hv
    rw [hv]
    change (Carry.carry P L _ P.time).run w = _
    rw [Carry.run_carry_tuple P L _ _ _ [] [[]] hP (len_pure _ _ _ hP)]
    apply MerkleDamgard.MDL.bind_eq_pure
    intro v hv
    apply finish_bad
    have h := MLoop.length_le_time_of_mem_run L [] v hv
    change (encodeTuple [v,[]]).length ≤ finCap q.digestLen L.time
    simp [StreamCipher.length_encodeTuple_two,finCap]; omega
  | some a =>
    obtain ⟨m,j⟩ := a
    have hm := List.mem_of_find?_eq_some eh
    have hmatch : fits (pat q pw (m,j)) (w.take (lim q pw T+1)) = true := List.find?_some (p := fun a => fits (pat q pw a) (w.take (lim q pw T+1))) eh
    rw [match_full q pw w T _ hm] at hmatch
    have hlen : w.length ≤ lim q pw T := (fits_len hmatch).symm.le.trans (pat_len _ _ _ _ hm)
    obtain ⟨ll,xx,yy,ss,⟨_,hx,hy,hs,ht⟩,he⟩ := (pat_iff ..).1 hmatch
    have heq := encodeTuple_injective he
    simp only [List.cons.injEq,true_and,and_true] at heq
    obtain ⟨rfl,rfl,rfl,rfl,rfl⟩ := heq
    rw [eh,List.take_of_length_le (by omega)] at hp
    simp only [Option.map_some,Option.getD_some] at hp
    have hb := branch_law q pw l x y m j T ss hlen
    change run (branch q pw T (m,j)) (inputStore 0 w) 41 = _ at hb
    rw [hb] at hp
    obtain ⟨ri,ro,hsingle⟩ := single_law q pw pwh l x y ss j T Mh F hl hx hs ht hlen hF hFl
    have hdec := decodeArgs_encodeTuple ss
    rw [hs] at hdec
    have hpos : IsPosW q (unary (j+1)) := by
      have := ((mem_pairs ..).1 hm).2
      simp [IsPosW,unary]; omega
    have hv : verifyB q F (unary (j+1)) x y (encodeTuple ss) = decide (climb F j 0 (F x) ss=y) := by
      unfold verifyB
      rw [hdec]
      have hu : (unary (j+1)).length-1=j := by simp [unary]
      simp only [hpos,hx,hy,hu,true_and]
      by_cases e : climb F j 0 (F x) ss = y
      · rw [decide_eq_true (And.intro ht e),decide_eq_true e]
      · rw [decide_eq_false (fun h => e h.2),decide_eq_false e]
    rw [hv]
    change (Carry.carry P L _ P.time).run _ = _
    rw [Carry.run_carry_tuple _ _ _ _ _ _ [true::y] hp (len_pure _ _ _ hp),hsingle,PMF.pure_bind]
    apply finish_good
    have hh := len_pure _ _ _ hsingle
    change (encodeTuple [encodeTuple [[],encodeTuple [climb F j 0 (F x) ss],ri,ro],true::y]).length ≤ finCap q.digestLen L.time
    change _ ≤ L.time at hh
    simp [StreamCipher.length_encodeTuple_two,finCap]; omega

end Foundations.MerkleTree.MTV
