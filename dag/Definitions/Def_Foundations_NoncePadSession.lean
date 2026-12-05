import Definitions.Def_Foundations_NoncePadTerminal

/-! # The complete native nonce-MAC game driven by a block-pad oracle
The original machine may send arbitrary framed or malformed words. Each
admitted signing request passes the no-reuse scan, and the terminal scan
checks exact triple freshness before comparing the actual pad-derived tag. -/
namespace Foundations.NoncePadSession
open SigabaNeo SigabaNeo.Tape.Prog Cslib NonceWordFilter
abbrev Backend := Fin 1 × W → StateT (Option W × Unit) PMF W

noncomputable def serve (O : Backend) (k : W) (m : NonceMAC.Params) (q : Fin 1 × W) (s : Signed) : PMF (W × Signed) :=
  match decodeArgs 2 q.2 with
  | some [a,v] => if NonceMAC.IsMsg m a ∧ NonceMAC.IsNonce m v then
      let xs := s.map (·.2.2)
      let C := a.length+v.length+(encodeTuple xs).length+(xs.map List.length).sum
      let job := (NoncePadAdmission.machine C xs.length).run (encodeTuple [a,v,encodeTuple xs])
      let reply := job.bind fun w => match decodeArgs 2 w with
        | some [dest,log] => (O (0,dest) (some k,())).map fun z => (z.1,log)
        | _ => PMF.pure ([],encodeTuple xs)
      reply.map fun z => if z.2=encodeTuple xs then ([],s) else (z.1,s++[(a,z.1,v)])
    else PMF.pure ([],s)
  | _ => PMF.pure ([],s)

theorem serve_law (bits h : ℕ) (f : PRF.Params) (lens : Finset ℕ) (eps : ℚ) (H : Impl UHF.sig)
    (F : Impl PRF.sig) (wf : PRF.WellFormed f F) (k j : W) (hk : k.length=h) (hj : j.length=f.keyLen) :
    let p := NonceTagSecurity.base bits h f lens
    let m := NonceTagMachine.params p f
    let O := CWR.ORf p f h eps H (PRF.evalOracle f.inLen (PRF.eval f F j))
    serve O k m=NonceMAC.signOracle m (NonceTagMachine.system p f h eps H F) (k++j) := by
  let p := NonceTagSecurity.base bits h f lens
  let m := NonceTagMachine.params p f
  funext q s
  unfold serve NonceMAC.signOracle
  cases eq : decodeArgs 2 q.2 with
  | none => rfl
  | some ls =>
    rcases ls with _|⟨a,_|⟨v,_|⟨t,ts⟩⟩⟩ <;> try rfl
    dsimp only
    by_cases valid : NonceMAC.IsMsg m a ∧ NonceMAC.IsNonce m v
    · rw [if_pos valid]
      let xs := s.map (·.2.2)
      let C := a.length+v.length+(encodeTuple xs).length+(xs.map List.length).sum
      have each (z : W) (hz : z∈xs) : z.length≤C := by
        have := List.single_le_sum (fun _ _ => Nat.zero_le _) z.length (List.mem_map.mpr ⟨z,hz,rfl⟩ : z.length∈xs.map List.length)
        unfold C;omega
      have route := NoncePadSigning.fresh bits h C xs.length f lens eps H F wf k j a v xs hk hj valid.1 valid.2
        (by unfold C;omega) (by unfold C;omega) (by unfold C;omega) le_rfl each
      dsimp only at route
      apply (congrArg (PMF.map (fun z : W × W => if z.2=encodeTuple xs then ([],s) else (z.1,s++[(a,z.1,v)]))) route).trans
      by_cases used : v∈xs
      · simp only [if_pos used,PMF.pure_map,ite_true]
        rw [if_neg (by rintro ⟨_,_,h⟩;exact h used)]
      · rw [if_neg used,if_pos ⟨valid.1,valid.2,used⟩,PMF.map_comp]
        have ne : encodeTuple (v::xs)≠encodeTuple xs := fun h => List.cons_ne_self v xs (encodeTuple_injective h)
        simp only [Function.comp_def,if_neg ne]
    · rw [if_neg valid,if_neg (by rintro ⟨a,b,_⟩;exact valid ⟨a,b⟩)]

noncomputable def game (m : NonceMAC.Params) (O : Backend) (k : W) (A : Machine 1) :=
  (A.runWith (serve O k m) (NonceMAC.paramsWord m) []).bind fun z => NoncePadTerminal.check O k m z.2 z.1

theorem exact_game (bits h : ℕ) (f : PRF.Params) (lens : Finset ℕ) (eps : ℚ) (H : Impl UHF.sig)
    (F : Impl PRF.sig) (wf : PRF.WellFormed f F) (A : Machine 1) :
    let p := NonceTagSecurity.base bits h f lens
    let m := NonceTagMachine.params p f
    NonceMAC.forgeExp m (NonceTagMachine.system p f h eps H F) A =
      (uniformWord h).bind fun k => (uniformWord f.keyLen).bind fun j =>
        game m (CWR.ORf p f h eps H (PRF.evalOracle f.inLen (PRF.eval f F j))) k A := by
  dsimp only
  unfold NonceMAC.forgeExp
  change (uniformWord (h+f.keyLen)).bind _=_
  rw [show uniformWord (h+f.keyLen)=_ from BitString.uniformList_add h f.keyLen,PMF.bind_bind]
  apply Probability.PMF.bind_congr_on_support
  intro k hk
  rw [PMF.bind_map]
  apply Probability.PMF.bind_congr_on_support
  intro j hj
  have kh := BitString.length_of_mem_support_uniformList hk
  have jh := BitString.length_of_mem_support_uniformList hj
  unfold game
  rw [serve_law bits h f lens eps H F wf k j kh jh]
  apply congrArg (PMF.bind _)
  funext z
  exact (NoncePadTerminal.exact_check bits h f lens eps H F wf k j z.1 kh jh z.2).symm
end Foundations.NoncePadSession
