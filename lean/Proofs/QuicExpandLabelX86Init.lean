import Proofs.QuicExpandLabelX86Data

namespace Quic.ExpandLabel.X86_64
open Quic.HkdfExtract
open X86 Quic.TlsHash.X86_64
open Quic.HeapFree.Registered (Event)
open Quic.ExpandLabel.Registered

set_option maxRecDepth 24000
set_option maxHeartbeats 2400000
attribute [local irreducible] x86Image x86Sites Crypto.X86_64.image

variable {os : OS} {base : Val} {s t u : Cpu} {a : Val} {m : Mem} {i j k : Nat}
variable {n ret : Nat} {v src : Val} {l : Mem}

variable {dst : Val} {pc : Nat}

structure Meta (s : Cpu) (m : Mem) : Prop where
  size : m.readSize .q (spot s 864) = s.regs.r8
  len : m.readSize .q (spot s 872) = s.regs.r9
  dst : m.readSize .q (spot s 880) = s.regs.r10

theorem Meta.keep (h : Meta s m) (e : Entry os base s) (d : Same s m l 864 24) : Meta s l :=
  ⟨(d.word e (by decide) (by decide) (by decide)).trans h.size,
   (d.word e (by decide) (by decide) (by decide)).trans h.len,
   (d.word e (by decide) (by decide) (by decide)).trans h.dst⟩

structure Start (base : Val) (s t : Cpu) : Prop where
  atSite : At base s t 71
  key : t.regs.rbx = s.regs.rdi
  label : t.regs.rbp = s.regs.rsi
  size : t.regs.r12 = s.regs.rdx
  context : t.regs.r13 = s.regs.rcx
  fields : Meta s t.mem
  header : Header (t.mem.readSize .q) (spot s 896)

def initLog (base : Val) (s : Cpu) :=
  (saveLog base s.regs.rsp 6 ++ [⟨base+10,7,[]⟩]) ++
  [⟨base+17,3,[]⟩,
   ⟨base+20,3,[]⟩,
   ⟨base+23,3,[]⟩,
   ⟨base+26,3,[]⟩,
   ⟨base+29,4,[(.write,spot s 864,8)]⟩,
   ⟨base+33,5,[(.write,spot s 864+8,8)]⟩,
   ⟨base+38,5,[(.write,spot s 864+16,8)]⟩,
   ⟨base+43,5,[]⟩,
   ⟨base+48,5,[(.write,spot s 864+48,8)]⟩,
   ⟨base+53,9,[(.write,spot s 864+32,8)]⟩,
   ⟨base+62,9,[(.write,spot s 864+40,8)]⟩]

theorem initializeStack (e : Entry os base s) :
    ∃ t, Path base s (initLog base s) t ∧ Start base s t := by
  let z17 := adjust s
  have pc17 : z17.rip = base+17 := by
    change s.rip+10+7 = _
    rw [e.pc,BitVec.add_assoc];rfl
  have sp : z17.regs.rsp = spot s 864 := by
    change s.regs.rsp-48-520 = _
    unfold spot atByte bottom
    bv_omega
  have f17 : Fixed s z17.mem := Delta.refl
  have p17 := single17 (s:=z17) (f17.code e) pc17 e.running
  let z20 := op17 z17
  have pc20 : z20.rip = base+20 := by
    change z17.rip+3 = _
    rw [pc17,BitVec.add_assoc];rfl
  have p20 := single20 (s:=z20) (f17.code e) pc20 e.running
  let z23 := op20 z20
  have pc23 : z23.rip = base+23 := by
    change z20.rip+3 = _
    rw [pc20,BitVec.add_assoc];rfl
  have p23 := single23 (s:=z23) (f17.code e) pc23 e.running
  let z26 := op23 z23
  have pc26 : z26.rip = base+26 := by
    change z23.rip+3 = _
    rw [pc23,BitVec.add_assoc];rfl
  have p26 := single26 (s:=z26) (f17.code e) pc26 e.running
  let z29 := op26 z26
  have pc29 : z29.rip = base+29 := by
    change z26.rip+3 = _
    rw [pc26,BitVec.add_assoc];rfl
  have p29 := single29 (s:=z29) (f17.code e) pc29 e.running
  have sp29 : z29.regs.rsp = spot s 864 := sp
  rw [sp29] at p29
  let z33 := op29 z29
  have pc33 : z33.rip = base+33 := by
    change z29.rip+4 = _
    rw [pc29,BitVec.add_assoc];rfl
  have a29 : z29.regs.rsp = spot s 864 := by
    rw [sp29]
  have mem33 : z33.mem = z17.mem.writeSize .q (spot s 864) (s.regs.r8) := by
    rw [← a29];rfl
  have d33 : Delta (bottom s) 864 8 z17.mem.read z33.mem.read := by
    rw [mem33];exact stored _ _ e _ (by decide)
  have f33 : Fixed s z33.mem := f17.next e d33 (by decide)
  have p33 := single33 (s:=z33) (f33.code e) pc33 e.running
  have sp33 : z33.regs.rsp = spot s 864 := sp
  rw [sp33] at p33
  let z38 := op33 z33
  have pc38 : z38.rip = base+38 := by
    change z33.rip+5 = _
    rw [pc33,BitVec.add_assoc];rfl
  have a33 : z33.regs.rsp+8 = spot s 872 := by
    rw [sp33];unfold spot atByte;rw [BitVec.add_assoc];rfl
  have mem38 : z38.mem = z33.mem.writeSize .q (spot s 872) (s.regs.r9) := by
    rw [← a33];rfl
  have d38 : Delta (bottom s) 872 8 z33.mem.read z38.mem.read := by
    rw [mem38];exact stored _ _ e _ (by decide)
  have f38 : Fixed s z38.mem := f33.next e d38 (by decide)
  have p38 := single38 (s:=z38) (f38.code e) pc38 e.running
  have sp38 : z38.regs.rsp = spot s 864 := sp
  rw [sp38] at p38
  let z43 := op38 z38
  have pc43 : z43.rip = base+43 := by
    change z38.rip+5 = _
    rw [pc38,BitVec.add_assoc];rfl
  have a38 : z38.regs.rsp+16 = spot s 880 := by
    rw [sp38];unfold spot atByte;rw [BitVec.add_assoc];rfl
  have mem43 : z43.mem = z38.mem.writeSize .q (spot s 880) (s.regs.r10) := by
    rw [← a38];rfl
  have d43 : Delta (bottom s) 880 8 z38.mem.read z43.mem.read := by
    rw [mem43];exact stored _ _ e _ (by decide)
  have f43 : Fixed s z43.mem := f38.next e d43 (by decide)
  have p43 := single43 (s:=z43) (f43.code e) pc43 e.running
  let z48 := op43 z43
  have pc48 : z48.rip = base+48 := by
    change z43.rip+5 = _
    rw [pc43,BitVec.add_assoc];rfl
  have p48 := single48 (s:=z48) (f43.code e) pc48 e.running
  have sp48 : z48.regs.rsp = spot s 864 := sp
  rw [sp48] at p48
  let z53 := op48 z48
  have pc53 : z53.rip = base+53 := by
    change z48.rip+5 = _
    rw [pc48,BitVec.add_assoc];rfl
  have a48 : z48.regs.rsp+48 = spot s 912 := by
    rw [sp48];unfold spot atByte;rw [BitVec.add_assoc];rfl
  have mem53 : z53.mem = z43.mem.writeSize .q (spot s 912) (32) := by
    rw [← a48];rfl
  have d53 : Delta (bottom s) 912 8 z43.mem.read z53.mem.read := by
    rw [mem53];exact stored _ _ e _ (by decide)
  have f53 : Fixed s z53.mem := f43.next e d53 (by decide)
  have p53 := single53 (s:=z53) (f53.code e) pc53 e.running
  have sp53 : z53.regs.rsp = spot s 864 := sp
  rw [sp53] at p53
  let z62 := op53 z53
  have pc62 : z62.rip = base+62 := by
    change z53.rip+9 = _
    rw [pc53,BitVec.add_assoc];rfl
  have a53 : z53.regs.rsp+32 = spot s 896 := by
    rw [sp53];unfold spot atByte;rw [BitVec.add_assoc];rfl
  have mem62 : z62.mem = z53.mem.writeSize .q (spot s 896) (56) := by
    rw [← a53];rfl
  have d62 : Delta (bottom s) 896 8 z53.mem.read z62.mem.read := by
    rw [mem62];exact stored _ _ e _ (by decide)
  have f62 : Fixed s z62.mem := f53.next e d62 (by decide)
  have p62 := single62 (s:=z62) (f62.code e) pc62 e.running
  have sp62 : z62.regs.rsp = spot s 864 := sp
  rw [sp62] at p62
  let z71 := op62 z62
  have pc71 : z71.rip = base+71 := by
    change z62.rip+9 = _
    rw [pc62,BitVec.add_assoc];rfl
  have a62 : z62.regs.rsp+40 = spot s 904 := by
    rw [sp62];unfold spot atByte;rw [BitVec.add_assoc];rfl
  have mem71 : z71.mem = z62.mem.writeSize .q (spot s 904) (24) := by
    rw [← a62];rfl
  have d71 : Delta (bottom s) 904 8 z62.mem.read z71.mem.read := by
    rw [mem71];exact stored _ _ e _ (by decide)
  have f71 : Fixed s z71.mem := f62.next e d71 (by decide)
  refine ⟨_,(prefixPath e).trans (p17.trans (p20.trans (p23.trans (p26.trans (p29.trans (p33.trans (p38.trans (p43.trans (p48.trans (p53.trans (p62))))))))))),⟨pc71,e.running,e.forward,sp,f71⟩,
    rfl,rfl,rfl,rfl,⟨?_,?_,?_⟩,⟨?_,?_,?_⟩⟩
  · rw [wordKept e d71 (by decide) (by decide) (by decide),
        wordKept e d62 (by decide) (by decide) (by decide),
        wordKept e d53 (by decide) (by decide) (by decide),
        wordKept e d43 (by decide) (by decide) (by decide),
        wordKept e d38 (by decide) (by decide) (by decide),
        mem33,
        read_write_word]
  · rw [wordKept e d71 (by decide) (by decide) (by decide),
        wordKept e d62 (by decide) (by decide) (by decide),
        wordKept e d53 (by decide) (by decide) (by decide),
        wordKept e d43 (by decide) (by decide) (by decide),
        mem38,
        read_write_word]
  · rw [wordKept e d71 (by decide) (by decide) (by decide),
        wordKept e d62 (by decide) (by decide) (by decide),
        wordKept e d53 (by decide) (by decide) (by decide),
        mem43,
        read_write_word]
  · rw [wordKept e d71 (by decide) (by decide) (by decide),
        mem62,
        read_write_word]
  · rw [show spot s 896+8 = spot s 904 from plus (bottom s) 896 8]
    rw [mem71,
        read_write_word]
  · rw [show spot s 896+16 = spot s 912 from plus (bottom s) 896 16]
    rw [wordKept e d71 (by decide) (by decide) (by decide),
        wordKept e d62 (by decide) (by decide) (by decide),
        mem53,
        read_write_word]

end Quic.ExpandLabel.X86_64
