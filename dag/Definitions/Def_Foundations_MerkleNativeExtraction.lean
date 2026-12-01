import Definitions.Def_Foundations_MerkleFreshBatch
/-! # Native Merkle extraction agrees with the adaptive forgery game
The path packet contains the actual internal certificates and a final leaf
signature. Applying the batch machine to the serialized transcript agrees
with the game extractor on every path, including malformed paths. -/
namespace Foundations.MerkleNativeExtraction
open SigabaNeo IndexedSignatureTree MerkleTreePlantedNode MerkleFreshBatch
open MerkleIssuedTape (W addr rows table)
abbrev Result := Node W × W × W × W
def code (r : Result) := encodeTuple [encodeTuple r.1,r.2.1,r.2.2.1,r.2.2.2]
def enc : Option Result → W
  | some r => code r
  | none => []
def plan (m : W) : Node W → List W → List (W × W) → Option W → Path × W
  | v,[i],[],some c => ([],code (v,i,m,c))
  | v,i::j::rest,(k,c)::cs,last =>
    let p:=plan m (v++[i]) (j::rest) cs last
    (((v,i,k),code (v,i,k,c))::p.1,p.2)
  | _,_,_,_ => ([],[])

theorem agree (pk : Node W → W) (log : List (Node W × W)) (m : W) :
    ∀ (v : Node W) (p : List W) (cs : List (W × W)) (last : Option W),
      let a:=plan m v p cs last
      MerkleFreshEdge.select a.2 (data (rows pk log) a.1) =
        enc (findEdge (fun u => (pk u,())) id log m v p cs last)
  | _,[],_,_ => rfl
  | _,[_],[],none => rfl
  | _,[_],[],some _ => rfl
  | _,[_],_::_,_ => rfl
  | _,_::_::_,[],_ => rfl
  | v,i::j::rest,(k,c)::cs,last => by
    classical
    have ih:=agree pk log m (v++[i]) (j::rest) cs last
    dsimp only at ih ⊢
    by_cases e : (v,i,k)∈rows pk log
    · have issued:=(MerkleIssuedTape.contains pk log v i k).mp e
      simpa [plan,data,MerkleFreshEdge.select,answer,e,Cascade.RedLookup.resultWord,
        SigabaNeo.Tape.hd,SigabaNeo.Tape.Prog.encodeTuple_cons,Turing.MultiTapeTM.frame,findEdge,issued] using ih
    · have no:=mt (MerkleIssuedTape.contains pk log v i k).mpr e
      simp [plan,data,MerkleFreshEdge.select,answer,e,Cascade.RedLookup.resultWord,
        SigabaNeo.Tape.hd,SigabaNeo.Tape.Prog.encodeTuple_cons,Turing.MultiTapeTM.frame,findEdge,no,enc]

theorem execution (Be n B L F : ℕ) (pk : Node W → W) (log : List (Node W × W))
    (m : W) (p : List W) (cs : List (W × W)) (last : Option W) :
    let rs:=rows pk log
    let a:=plan m [] p cs last
    rs.length≤n → (∀ e∈table rs,GGMHM.EntOK Be e) →
    (∀ z∈a.1,(req (table rs) z).length≤B) →
    (∀ z∈a.1,z.2.length≤L ∧ (answer rs z).length≤L) →
    (encodeTuple (payloads a.1)).length≤L → a.2.length≤L →
    (encodeTuple (a.1.map (answer rs))).length≤L → (Cascade.RedLookup.lookupM Be n B).time≤F →
    (∀ v∈calls rs a.1++[encodeTuple (payloads a.1),a.2],v.length≤F) →
    (machine Be n B L F a.1.length).run (encodeTuple (calls rs a.1++[encodeTuple (payloads a.1),a.2])) =
      PMF.pure (enc (findEdge (fun u => (pk u,())) id log m [] p cs last)) := by
  intro rs a hc he hq fit ha hf hr ht hb
  rw [MerkleFreshBatch.run _ _ _ _ _ rs a.1 a.2 hc he hq fit ha hf hr ht hb]
  exact congrArg PMF.pure (agree pk log m [] p cs last)
end Foundations.MerkleNativeExtraction
