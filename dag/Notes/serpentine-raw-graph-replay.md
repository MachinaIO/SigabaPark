---
title: Reproduce native raw-role and coin-coupling replays
refs: [definition:SerpentineRawRoles]
tags: [reproducibility, witness-encryption, ring-lwe]
---

Use the pinned Lean environment with this PR and the bank definition in PR 234. Save the following blocks under their indicated names. Fixture takes an output stem, two integer last-parent indices and a payload. It uses the registered paramsWord, encStmt, encWit, encBit and encodeTuple and generates a complete encoder input and an encoded decoder prefix; appending the emitted ciphertext frame is the remaining variable of the actual decoder input. The other two Lean programs export the literal native transition tables. Compile Replay.cpp with C++17 and optimization, keeping assertions enabled.

```sh
lake env lean --run Fixture.lean fixture 128 127 1
lake env lean --run EncoderTable.lean 1024 encoder.tab
lake env lean --run DecoderTable.lean 1024 decoder.tab
c++ -std=c++17 -O3 Replay.cpp -o replay
./replay 1024 e encoder.tab fixture ct.bits 1
./replay 1024 d decoder.tab fixture ct.bits 1
```

For the false statement generate fixtures (0,0,0) and (0,0,1); pass an additional argument to the second encoder replay to complement only the setup coin of mask 88. Compare the ciphertext files byte for byte. The decoder has no correctness obligation on the false statement. The C++ PRNG supplies deterministic test coins. Every transition of the registered encoder instead takes its current fair coin. Plan.py reconstructs the opcodes from graph vertices, offsets and mask classes; op 14 is the payload-dependent placeholder for copy or complemented copy.

### Fixture.lean

```lean
import Definitions.Def_WE_CircuitSAT
open SigabaNeo AdvancedEncryption AdvancedEncryption.WE Turing.MultiTapeTM
open AdvancedEncryption.WE.CircuitSAT
def main (args : List String) : IO Unit := do
  let [dst,aa,bb,bit] := args | throw (IO.userError "supply base, two terminals, payload")
  let m:=bit.toNat!%2==1
  let g : Circuit 128 4096 := fun i =>
    let a:=if i.val==4095 then aa.toNat! else i.val%7
    let b:=if i.val==4095 then bb.toNat! else (i.val+1)%5
    (⟨a%4225,Nat.mod_lt _ (by decide)⟩,⟨b%4225,Nat.mod_lt _ (by decide)⟩)
  let R:=relation 128 4096
  let w : Fin 128 → Bool := fun i=>i.val%3==0
  let x:=R.encStmt g
  let p:=paramsWord R params
  let ew:=encodeTuple [p,x,encBit m]
  let dw:=encodeTuple [p,x,R.encWit w]
  for (name,word) in [(dst++".enc",ew),(dst++".pre",dw)] do
    IO.FS.writeBinFile name (word.foldl (fun (s : ByteArray) b=>s.push b.toNat.toUInt8) ByteArray.empty)
  IO.println (ew.length,dw.length,evalGates (List.ofFn w,g.gates))
```

### EncoderTable.lean

```lean
import Definitions.Def_SerpentineRawRoles
def main (args : List String) : IO Unit := do
  let n:=(args[0]?.bind String.toNat?).getD 4
  let name:=args[1]?.getD "bank234.tab"
  let M:=SerpentineAssembler.enc n
  let h←IO.FS.Handle.mk name .write
  for q in [:M.states] do
    let mut buf:=ByteArray.empty
    for i in [:3] do
      for a in [:3] do
        for k in [:3] do
          for p in [:3] do
            for c in [:2] do
              let tok:=fun j : Nat => if j==0 then none else some (j==2)
              match M.machine.tr ⟨q%M.states,Nat.mod_lt _ (Fin.pos M.machine.initial)⟩ (tok i)
                  (fun j=> if j.val==0 then tok a else if j.val==1 then tok k else tok p) Fin.elim0 (c==1) with
              | .query v _ => nomatch v
              | .step v _ _ =>
                let dir:=fun (d : SignType) => match d with | .neg=>0 | .zero=>1 | .pos=>2
                let wr:=fun (w : Option (Option Bool)) => match w with | none=>0 | some none=>1 | some (some false)=>2 | some (some true)=>3
                let (aw,ad):=v.workTapes ⟨0,by change 0<3;decide⟩
                let (kw,kd):=v.workTapes ⟨1,by change 1<3;decide⟩
                let (pw,pd):=v.workTapes ⟨2,by change 2<3;decide⟩
                let out:=match v.output with | none=>0 | some false=>1 | some true=>2
                let z:=(v.state.map (·.val)).getD M.states + 2^17*dir v.inputTape+2^19*dir ad+2^21*dir kd+2^23*dir pd+2^25*wr aw+2^27*wr kw+2^29*wr pw+2^31*out
                for j in [:5] do buf:=buf.push ((z/256^j)%256).toUInt8
    h.write buf
  IO.println (M.states,M.time,M.descLen)
```

### DecoderTable.lean

```lean
import Definitions.Def_SerpentineRawRoles
def main (args : List String) : IO Unit := do
  let n:=(args[0]?.bind String.toNat?).getD 4
  let name:=args[1]?.getD "bank234.tab"
  let M:=SerpentineRawReader.dec n
  let h←IO.FS.Handle.mk name .write
  for q in [:M.states] do
    let mut buf:=ByteArray.empty
    for i in [:3] do
      for a in [:3] do
        for k in [:3] do
          for p in [:3] do
            for x in [:3] do
              let tok:=fun j : Nat => if j==0 then none else some (j==2)
              match M.machine.tr ⟨q%M.states,Nat.mod_lt _ (Fin.pos M.machine.initial)⟩ (tok i)
                  (fun j=> if j.val==0 then tok a else if j.val==1 then tok k else if j.val==2 then tok p else tok x) Fin.elim0 false with
              | .query v _ => nomatch v
              | .step v _ _ =>
                let dir:=fun (d : SignType) => match d with | .neg=>0 | .zero=>1 | .pos=>2
                let wr:=fun (w : Option (Option Bool)) => match w with | none=>0 | some none=>1 | some (some false)=>2 | some (some true)=>3
                let (aw,ad):=v.workTapes ⟨0,by change 0<4;decide⟩
                let (kw,kd):=v.workTapes ⟨1,by change 1<4;decide⟩
                let (pw,pd):=v.workTapes ⟨2,by change 2<4;decide⟩
                let (xw,xd):=v.workTapes ⟨3,by change 3<4;decide⟩
                let out:=match v.output with | none=>0 | some false=>1 | some true=>2
                let z:=(v.state.map (·.val)).getD M.states + 2^17*dir v.inputTape+2^19*dir ad+2^21*dir kd+2^23*dir pd+2^25*dir xd+2^27*wr aw+2^29*wr kw+2^31*wr pw+2^33*wr xw+2^35*out
                for j in [:5] do buf:=buf.push ((z/256^j)%256).toUInt8
    h.write buf
  IO.println (M.states,M.time,M.descLen)
```

### Replay.cpp

```cpp
#include <cassert>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <random>
#include <string>
#include <vector>
using namespace std;
using Bits=vector<unsigned char>;
Bits readbits(string path){ifstream f(path,ios::binary);assert(f);return Bits((istreambuf_iterator<char>(f)),{});}
int main(int argc,char**v){
 int n=stoi(v[1]),w=4*n;bool dec=string(v[2])=="d";string base=v[4],ct=v[5];int expected=stoi(v[6]);
 int ar=15+11*w+4+7,stop=dec?340+w+84+2688+8+85+3*w+24+3*(w+4+2720+480)+w+5:2640+9260+4+ar+6*w+4+2720+576+2;
 vector<uint64_t> tr(stop*(dec?243:162));ifstream table(v[3],ios::binary);
 for(auto&z:tr){unsigned char s[5];assert(table.read((char*)s,5));for(int j=0;j<5;j++)z|=uint64_t(s[j])<<(8*j);}
 Bits in=readbits(base+(dec?".pre":".enc"));if(dec){auto x=readbits(ct);in.insert(in.end(),x.begin(),x.end());}
 Bits a(89*w+256),k(max(9400,3*w)+256),p(2*w*340+300),x(2*w*341+2400),out;
 int masksSeen=0;int ah=4,kh=4,ph=4,xh=4,q=0,ip=0;long long ticks=0;mt19937 gen(237);
 while(q<stop){
  int tok=ip>=0&&ip<int(in.size())?1+in[ip]:0;
  int az=a.at(ah),kz=k.at(kh),pz=p.at(ph);
  int coin=dec?0:(gen()&1);
  if(!dec && q==2640+9260+4+15+w+3 && ++masksSeen==2 && argc>7)coin^=1;
  uint64_t z=dec?tr.at((((q*3+tok)*3+az)*3+kz)*9+pz*3+x.at(xh)):tr.at(((((q*3+tok)*3+az)*3+kz)*3+pz)*2+coin);
  auto mv=[&](int s){return int((z>>s)&3)-1;};
  auto wr=[&](unsigned char&cell,int s){int c=(z>>s)&3;if(c)cell=c-1;};
  wr(a[ah],dec?27:25);wr(k[kh],dec?29:27);wr(p[ph],dec?31:29);if(dec)wr(x[xh],33);
  int o=(z>>(dec?35:31))&3;if(o)out.push_back(o-1);
  ip+=mv(17);ah+=mv(19);kh+=mv(21);ph+=mv(23);if(dec)xh+=mv(25);int last=q;q=z&131071;
  if(++ticks>2200000000LL){cerr<<"timeout "<<q<<" pos "<<ip<<"\n";return 2;}
  if(q==stop)cerr<<"last="<<last<<" heads="<<ah<<","<<kh<<","<<ph<<","<<xh<<" ";
 }
 if(dec){if(out!=Bits{1,(unsigned char)expected,0}){cerr<<"bad output "<<out.size()<<" pos "<<ip<<" ticks "<<ticks<<"\n";return 2;}}
 else {ofstream f(ct,ios::binary);f.write((char*)out.data(),out.size());}
 cout<<"role="<<(dec?"dec":"enc")<<" n="<<n<<" ticks="<<ticks<<" inputConsumed="<<ip<<"/"<<in.size()<<" output="<<out.size()<<"\n";
}
```

### Plan.py

```python
from itertools import groupby
from pathlib import Path
def make(active=True):
 pos=0;ops=[];seeks=0
 def get(k,o):
  nonlocal pos,seeks
  seeks+=abs(k-pos);ops.extend([2 if pos>k else 3]*abs(k-pos)+[o]);pos=k+1
 ops += [9+i%2 for i in range(13)]+[0]*87+[1]*2;pos=89
 get(86,7);get(0,7)
 for i in range(339):
  if i==0:s,d,o=86,87,4
  elif i<=336:
   e=(i-1)//2;l=e//4;s=e//2;b=e%2;d=(84 if b==0 else 85) if l==41 else 2*(l+1)+b;o=4 if (i-1)%2 else 5
  else:s,d,o=(85,88,14) if i==337 else (84,87 if active else 88,14)
  get(s,4);get(d,o)
 ops+=[8]
 runs=[(k,len(list(g))) for k,g in groupby(ops)]
 rom=''.join(f'{op:04b}{m:07b}' if op!=14 else f'01x0{m:07b}' for op,m in runs)
 assert max(m for _,m in runs)<128
 return ops,seeks,rom
for mode in (True,False):
 ops,seeks,_=make(mode)
 print(mode,len(ops),seeks,''.join(f'{a:04b}' if a!=14 else '01x0' for a in ops))
```

At production degree the (128,127) and (3,7) witness runs returned the exact framed payload bits after 365,671,317 and 365,669,352 decoder ticks. Their issuers took 1,450,264,562 and 1,450,260,122 ticks. The two false runs took 1,450,259,981 ticks apiece and yielded identical 5,570,591-bit framed ciphertexts after complementing the single sampled mask-88 bit.
