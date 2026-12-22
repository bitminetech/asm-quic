import Proofs.QuicHkdfExtractX86Link

namespace Quic.HkdfExtract.X86_64
open X86 Quic.TlsHash.X86_64
open Quic.HeapFree.Registered (Event)
open Quic.HkdfExtract.Registered

set_option maxRecDepth 24000
set_option maxHeartbeats 2400000
attribute [local irreducible] x86Image x86Sites Crypto.X86_64.image

variable {os : OS} {base : Val} {s t u : Cpu} {a : Val} {m : Mem} {i j k : Nat}
variable {n ret : Nat} {v src : Val} {l : Mem}

def launchLog (base : Val) (s : Cpu) : List Event :=
  [⟨base+315,12,[(.write,spot s 848+144,8)]⟩,
   ⟨base+327,5,[]⟩,
   ⟨base+332,5,[]⟩,
   ⟨base+337,8,[]⟩,
   ⟨base+345,3,[]⟩,⟨base+348,5,[(.write,spot s 848-8,8)]⟩]

theorem launch (e : Entry os base s) (h : At base s t 315) (p : Packed s t.mem) :
    ∃ u, Path base t (launchLog base s) u ∧ Started os base s u := by
  let z315 := t
  have pc315 : z315.rip = base+315 := h.pc
  have sp := h.sp
  have f315 := h.fixed
  have p315 := single315 (s:=z315) (f315.code e) pc315 h.live
  have sp315 : z315.regs.rsp = spot s 848 := sp
  rw [sp315] at p315
  let z327 := op315 z315
  have pc327 : z327.rip = base+327 := by
    change z315.rip+12 = _
    rw [pc315,BitVec.add_assoc];rfl
  have a315 : z315.regs.rsp+144 = spot s 992 := by
    rw [sp315];unfold spot atByte;rw [BitVec.add_assoc];rfl
  have mem327 : z327.mem = z315.mem.writeSize .q (spot s 992) (160) := by
    rw [← a315];rfl
  have d327 : Delta (bottom s) 992 8 z315.mem.read z327.mem.read := by
    rw [mem327];exact stored _ _ e _ (by decide)
  have f327 : Fixed s z327.mem := f315.next e d327 (by decide)
  have p327 := single327 (s:=z327) (f327.code e) pc327 h.live
  let z332 := op327 z327
  have pc332 : z332.rip = base+332 := by
    change z327.rip+5 = _
    rw [pc327,BitVec.add_assoc];rfl
  have p332 := single332 (s:=z332) (f327.code e) pc332 h.live
  let z337 := op332 z332
  have pc337 : z337.rip = base+337 := by
    change z332.rip+5 = _
    rw [pc332,BitVec.add_assoc];rfl
  have p337 := single337 (s:=z337) (f327.code e) pc337 h.live
  let z345 := op337 z337
  have pc345 : z345.rip = base+345 := by
    change z337.rip+8 = _
    rw [pc337,BitVec.add_assoc];rfl
  have p345 := single345 (s:=z345) (f327.code e) pc345 h.live
  let z348 := op345 z345
  have pc348 : z348.rip = base+348 := by
    change z345.rip+3 = _
    rw [pc345,BitVec.add_assoc];rfl
  let v := invoke s z348 (callee os base) (base+353)
  have jump := call348 (t:=z348) e f327 pc348 h.live h.sp
  have slot : v.mem = z327.mem.writeSize .q (spot s 840) (base+353) := rfl
  have ds : Delta (bottom s) 840 8 z327.mem.read v.mem.read := by
    rw [slot];exact stored _ _ e _ (by decide)
  have fixed := f327.next e ds (by decide)
  have complete := (p.keep e d327 (by decide) (by decide)).keep e ds (by decide) (by decide)
  have ret : v.mem.readSize .q v.regs.rsp = base+353 := read_write_word _ _ _
  refine ⟨v,(p315.trans (p327.trans (p332.trans (p337.trans (p345))))).trans jump,⟨e.area,fixed.crypto e,h.live,h.df,rfl,?_,rfl,?_,?_,?_,
    h.dst,input_valid _ _,input_valid _ _,encode complete.headers.salt complete.salt,
    encode complete.headers.ikm complete.ikm,?_⟩,fixed,ret⟩
  · change canonical (v.mem.readSize .q v.regs.rsp) = true
    rw [ret];exact e.codeValid 353 (by decide)
  · change t.regs.rsp+32 = _
    rw [sp];unfold spot atByte;rw [BitVec.add_assoc];rfl
  · change t.regs.rsp+88 = _
    rw [sp];unfold spot atByte;rw [BitVec.add_assoc];rfl
  · change t.regs.rsp+144 = _
    rw [sp];unfold spot atByte;rw [BitVec.add_assoc];rfl
  · rw [wordKept e ds (k:=992) (by decide) (by decide) (by decide),mem327,read_write_word]

def startLog (base : Val) (s : Cpu) : List Segment :=
  [.body (initLog base s),.body (clearLog77 base s),.zero (zeroLog base s 904),
    .body (clearLog108 base s),.zero (zeroLog base s 960)] ++
    (selectLog139 base s ++ (selectLog227 base s ++ [.body (launchLog base s)]))

theorem start (e : Entry os base s) :
    ∃ u, Outer base s (startLog base s) u ∧ Started os base s u := by
  obtain ⟨a,beginning,at77,hd⟩ := initHeaders e
  obtain ⟨b,c,p1,r1,at108,hd1,zero1⟩ := clear77 e at77 hd
  obtain ⟨d,f,p2,r2,at139,hd2,zero1',zero2⟩ := clear108 e at108 hd1 zero1
  obtain ⟨g,salt,x⟩ := select139 e at139 hd2 zero1'
  have z : Cleared s g.mem 960 := fun i hi => (x.preserved i hi).trans (zero2 i hi)
  obtain ⟨k,ikm,y⟩ := select227 e x.atSite x.headers z
  obtain ⟨out,enter,started⟩ := launch e y.atSite ⟨y.headers,x.payload.keep y.preserved,y.payload⟩
  exact ⟨out,.cons (.body beginning) (.cons (.body p1) (.cons (.zero r1)
    (.cons (.body p2) (.cons (.zero r2) (salt.trans (ikm.trans (.cons (.body enter) (.done _)))))))),started⟩

#print axioms start
end Quic.HkdfExtract.X86_64
