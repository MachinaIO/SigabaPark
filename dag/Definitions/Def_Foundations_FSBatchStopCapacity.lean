import Definitions.Def_Foundations_FSBatchCoordinateOrigin
import Definitions.Def_Foundations_FSBatchFinishCoupling
import CslibFrontier.Computability.Machines.Turing.MultiTape.Probabilistic.QueryBounds

/-! # Native guest clock bounds the first legal ROM parallel-CCA batch
At every supported stop the whole ciphertext list fits within the guest clock,
all saved prefix frames fit in the retry vector, and the submitted batch is
disjoint from the challenge list. These bounds hold before any retry sampling. -/
namespace Foundations.FSBatchStopCapacity
open SigabaNeo Cslib ROM FiatShamirROMParallelCCA FSCCASaved FSCCABatchResume FSCCAPublicFinish
variable (h : ROM.Params) (p : PKE.Params) (I : ROMPKE.Implementation) (b : Bool)
private theorem count (xs : List Word) : xs.length≤(encodeTuple xs).length := by
  induction xs with
  | nil => simp
  | cons a xs ih => simp [SigabaNeo.Tape.Prog.encodeTuple_cons];omega
theorem accepted (s : Session) (q : Query) (xs : List Word) (hit : capture q (s,none)=some xs) :
    xs.length≤q.2.length ∧ ∀ w∈xs,w∉s.challenges := by
  by_cases port : q.1=1
  · simp only [capture,port,ite_true,legal] at hit
    cases u : s.used with
    | true => simp [u] at hit
    | false =>
      cases e : decodeBy listCode q.2 with
      | none => simp [u,e] at hit
      | some ys =>
        obtain ⟨safe,hy⟩ : (∀ w∈ys,w∉s.challenges) ∧ ys=xs := by simpa [u,e] using hit
        subst xs
        have wire : listCode ys=q.2 := by
          unfold decodeBy at e
          split at e
          · rename_i ex
            obtain rfl := Option.some.inj e
            exact Classical.choose_spec ex
          · contradiction
        refine ⟨?_,safe⟩
        rw [←wire];exact count ys
  · simp [capture,port] at hit

theorem bounded (pk : Word) (N : ℕ) (P : Prog Word) {i : ℕ} (bound : P.IsQueryBounded i)
    (wires : P.QueriesSatisfy (fun q => q.2.length≤N)) (s : Session) (xs : List Word) (t : Session)
    (k : Word → Prog Word) (fs : Frames Word) (mem : (Sum.inr (xs,t,k),fs)∈(pause h p I b pk P s).support) :
    fs.length ≤ i ∧ xs.length≤N ∧ ∀ w∈xs,w∉t.challenges := by
  induction bound generalizing s fs with
  | pure a _ =>
    change _∈(FSCCABatchResume.pause h p I b pk (.pure a) s).support at mem
    simp [FSCCABatchResume.pause] at mem
  | liftBind op cont _ _ ih =>
    obtain ⟨head,tail⟩ := OracleComp.QueriesSatisfy.liftBind_iff.mp wires
    cases op with
    | inl bits =>
      change _∈(FSCCABatchResume.pause h p I b pk (.liftBind (.inl bits) cont) s).support at mem
      rw [FSCCABatchResume.pause] at mem
      obtain ⟨v,_,hr⟩ := (PMF.mem_support_bind_iff ..).mp mem
      exact ih v (tail v) s fs hr
    | inr q =>
      change _∈(FSCCABatchResume.pause h p I b pk (.liftBind (.inr q) cont) s).support at mem
      rw [FSCCABatchResume.pause] at mem
      cases eq : capture q (s,none) with
      | some ys =>
        simp [eq] at mem
        obtain ⟨⟨rfl,rfl,rfl⟩,rfl⟩ := mem
        have ok := accepted _ _ _ eq
        exact ⟨by simp,ok.1.trans head,ok.2⟩
      | none =>
        simp only [eq] at mem
        obtain ⟨r,_,hr⟩ := (PMF.mem_support_bind_iff ..).mp mem
        obtain ⟨⟨z,rest⟩,inside,he⟩ := (PMF.mem_support_map_iff ..).mp hr
        cases he
        obtain ⟨small,width,safe⟩ := ih r.1 (tail r.1) r.2 rest inside
        exact ⟨by simp;omega,width,safe⟩
theorem stopped (f : Word → Word → Word → List Word → Option Word) (A : Machine 3) (n : ℕ)
    (x : Prefix A) (hx : x∈(FSCCAPublicFinish.draw h p I b f A n).support)
    (xs : List Word) (s : Session) (k : Word → Prog Word) (eq : x.2.1.1=Sum.inr (xs,s,k)) :
    x.2.1.2.length≤A.time ∧ xs.length≤A.time ∧ ∀ w∈xs,w∉s.challenges := by
  unfold FSCCAPublicFinish.draw at hx
  obtain ⟨key,_,hk⟩ := (PMF.mem_support_bind_iff ..).mp hx
  obtain ⟨⟨z,fs⟩,hr,hm⟩ := (PMF.mem_support_bind_iff ..).mp hk
  obtain ⟨v,_,rfl⟩ := (PMF.mem_support_map_iff ..).mp hm
  change z=Sum.inr (xs,s,k) at eq
  subst z
  obtain ⟨budget,wires⟩ := Turing.MultiTapePTM.query_bounds_runOracle A.machine A.time (PKE.view p key.1.1)
  exact bounded h p I b _ _ _ budget wires _ _ _ _ _ hr

theorem public_origin (f : Word → Word → Word → List Word → Option Word) (A : Machine 3) (n : ℕ)
    (x : Prefix A) (hx : x∈(FSCCAPublicFinish.draw h p I b f A n).support)
    (xs : List Word) (s : Session) (k : Word → Prog Word) (eq : x.2.1.1=Sum.inr (xs,s,k))
    (q c : Word) (hit : s.oracle.table.lookup q=some c)
    (key : ∀ y∈(ROMPKE.keyGen h p I empty).support,y.1=x.1 → y.2.table.lookup q≠some c)
    (enc : ∀ fr∈x.2.1.2,¬ FSBatchCoordinateOrigin.privateAt h p I b x.1.1 q c fr) :
    ∃ (i : Fin A.time) (fr : FSElGamalPublicBatch.Fr),
      FSElGamalPublicBatch.eligible h x.2.1.2[i.val]?=some fr ∧ fr.1.1.2=q ∧ fr.2=c := by
  have cap := (stopped h p I b f A n x hx xs s k eq).1
  unfold FSCCAPublicFinish.draw at hx
  obtain ⟨y,hy,hk⟩ := (PMF.mem_support_bind_iff ..).mp hx
  obtain ⟨⟨z,fs⟩,hr,hm⟩ := (PMF.mem_support_bind_iff ..).mp hk
  obtain ⟨v,_,rfl⟩ := (PMF.mem_support_map_iff ..).mp hm
  change z=Sum.inr (xs,s,k) at eq
  subst z
  rcases FSBatchCoordinateOrigin.origin h p I b y.1.1 _ _ xs s k fs q c hr hit with initial | ⟨fr,hfr,doit⟩
  · exact False.elim (key y hy rfl initial)
  rcases doit with pub | priv
  · obtain ⟨j,hj,ej⟩ := List.mem_iff_getElem.mp hfr
    refine ⟨⟨j,hj.trans_le cap⟩,fr,?_,pub.2⟩
    change FSElGamalPublicBatch.eligible h fs[j]?=some fr
    simp [FSElGamalPublicBatch.eligible,List.getElem?_eq_getElem hj,ej,pub.1]
  · exact False.elim (enc fr hfr priv)
end Foundations.FSBatchStopCapacity
