import Theorems.Thm_OpenProblems_HighSparkGapSVP_V2_endpoints_and_sat_circuit_lift
import Theorems.Thm_OpenProblems_HighSparkGapSVP_V2_prefix_tree_sat_wires

open OpenProblems.HighSparkGapSVP_V2

theorem solution (n c : ℕ) (hn : 4 ≤ n) (hc : n ≤ c)
    (hbudget : (19*c+4)*2^n ≤ 32*(n+c+1)^4+12*c+2) :
    ∃ (q N m τY τN k S : ℕ)
      (red : ThreeCNF n c → Matrix (Fin N) (Fin m) (ZMod q)),
      isPolyBitHighSparkSpec n c q N m τY τN k S red := by
  obtain ⟨q,Y,D,_,_,_,_,_,_,_,lift⟩ := endpoints_and_sat_circuit_lift n c hn hc
  obtain ⟨s,w,b,hs,hy,hn'⟩ := prefix_tree_sat_wires n c q
  have hcost : s ≤ 32*(n+c+1)^4 := by omega
  obtain ⟨S,red,hred⟩ := lift s w b hcost hy hn'
  exact ⟨q,n*4,n+n,n*4,2*(n*4),n,S,red,hred⟩
