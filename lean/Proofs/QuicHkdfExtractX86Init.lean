import Proofs.QuicHkdfExtractX86Leaf

namespace Quic.HkdfExtract.X86_64
open X86 Quic.TlsHash.X86_64
open Quic.HeapFree.Registered (Event)
open Quic.HkdfExtract.Registered

set_option maxRecDepth 24000
set_option maxHeartbeats 2400000
attribute [local irreducible] x86Image x86Sites Crypto.X86_64.image

variable {os : OS} {base : Val} {s t u : Cpu} {a : Val} {m : Mem} {i j k : Nat}
variable {n ret : Nat} {v src : Val} {l : Mem}

structure Headers (s : Cpu) (m : Mem) : Prop where
  salt : Header (m.readSize .q) (spot s 880)
  ikm : Header (m.readSize .q) (spot s 936)

theorem Headers.keep (e : Entry os base s) (h : Headers s m)
    (d : Delta (bottom s) i n m.read l.read) (lo : i < 1232)
    (first : i+n ≤ 880 ∨ 904 ≤ i) (second : i+n ≤ 936 ∨ 960 ≤ i) : Headers s l :=
  ⟨headerKept e d lo (by decide) first h.salt,headerKept e d lo (by decide) second h.ikm⟩

def initLog (base : Val) (s : Cpu) :=
  (saveLog base s.regs.rsp 6 ++ [⟨base+10,7,[]⟩]) ++
  [⟨base+17,3,[]⟩,
   ⟨base+20,3,[]⟩,
   ⟨base+23,3,[]⟩,
   ⟨base+26,5,[]⟩,
   ⟨base+31,5,[(.write,spot s 848+48,8)]⟩,
   ⟨base+36,9,[(.write,spot s 848+32,8)]⟩,
   ⟨base+45,9,[(.write,spot s 848+40,8)]⟩,
   ⟨base+54,5,[(.write,spot s 848+104,8)]⟩,
   ⟨base+59,9,[(.write,spot s 848+88,8)]⟩,
   ⟨base+68,9,[(.write,spot s 848+96,8)]⟩]

theorem initHeaders (e : Entry os base s) :
    ∃ t, Path base s (initLog base s) t ∧ At base s t 77 ∧ Headers s t.mem := by
  let z17 := adjust s
  have pc17 : z17.rip = base+17 := by
    change s.rip+10+7 = _
    rw [e.pc,BitVec.add_assoc];rfl
  have sp : z17.regs.rsp = spot s 848 := by
    change s.regs.rsp-48-328 = _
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
  let z31 := op26 z26
  have pc31 : z31.rip = base+31 := by
    change z26.rip+5 = _
    rw [pc26,BitVec.add_assoc];rfl
  have p31 := single31 (s:=z31) (f17.code e) pc31 e.running
  have sp31 : z31.regs.rsp = spot s 848 := sp
  rw [sp31] at p31
  let z36 := op31 z31
  have pc36 : z36.rip = base+36 := by
    change z31.rip+5 = _
    rw [pc31,BitVec.add_assoc];rfl
  have a31 : z31.regs.rsp+48 = spot s 896 := by
    rw [sp31];unfold spot atByte;rw [BitVec.add_assoc];rfl
  have mem36 : z36.mem = z17.mem.writeSize .q (spot s 896) (32) := by
    rw [← a31];rfl
  have d36 : Delta (bottom s) 896 8 z17.mem.read z36.mem.read := by
    rw [mem36];exact stored _ _ e _ (by decide)
  have f36 : Fixed s z36.mem := f17.next e d36 (by decide)
  have p36 := single36 (s:=z36) (f36.code e) pc36 e.running
  have sp36 : z36.regs.rsp = spot s 848 := sp
  rw [sp36] at p36
  let z45 := op36 z36
  have pc45 : z45.rip = base+45 := by
    change z36.rip+9 = _
    rw [pc36,BitVec.add_assoc];rfl
  have a36 : z36.regs.rsp+32 = spot s 880 := by
    rw [sp36];unfold spot atByte;rw [BitVec.add_assoc];rfl
  have mem45 : z45.mem = z36.mem.writeSize .q (spot s 880) (56) := by
    rw [← a36];rfl
  have d45 : Delta (bottom s) 880 8 z36.mem.read z45.mem.read := by
    rw [mem45];exact stored _ _ e _ (by decide)
  have f45 : Fixed s z45.mem := f36.next e d45 (by decide)
  have p45 := single45 (s:=z45) (f45.code e) pc45 e.running
  have sp45 : z45.regs.rsp = spot s 848 := sp
  rw [sp45] at p45
  let z54 := op45 z45
  have pc54 : z54.rip = base+54 := by
    change z45.rip+9 = _
    rw [pc45,BitVec.add_assoc];rfl
  have a45 : z45.regs.rsp+40 = spot s 888 := by
    rw [sp45];unfold spot atByte;rw [BitVec.add_assoc];rfl
  have mem54 : z54.mem = z45.mem.writeSize .q (spot s 888) (24) := by
    rw [← a45];rfl
  have d54 : Delta (bottom s) 888 8 z45.mem.read z54.mem.read := by
    rw [mem54];exact stored _ _ e _ (by decide)
  have f54 : Fixed s z54.mem := f45.next e d54 (by decide)
  have p54 := single54 (s:=z54) (f54.code e) pc54 e.running
  have sp54 : z54.regs.rsp = spot s 848 := sp
  rw [sp54] at p54
  let z59 := op54 z54
  have pc59 : z59.rip = base+59 := by
    change z54.rip+5 = _
    rw [pc54,BitVec.add_assoc];rfl
  have a54 : z54.regs.rsp+104 = spot s 952 := by
    rw [sp54];unfold spot atByte;rw [BitVec.add_assoc];rfl
  have mem59 : z59.mem = z54.mem.writeSize .q (spot s 952) (32) := by
    rw [← a54];rfl
  have d59 : Delta (bottom s) 952 8 z54.mem.read z59.mem.read := by
    rw [mem59];exact stored _ _ e _ (by decide)
  have f59 : Fixed s z59.mem := f54.next e d59 (by decide)
  have p59 := single59 (s:=z59) (f59.code e) pc59 e.running
  have sp59 : z59.regs.rsp = spot s 848 := sp
  rw [sp59] at p59
  let z68 := op59 z59
  have pc68 : z68.rip = base+68 := by
    change z59.rip+9 = _
    rw [pc59,BitVec.add_assoc];rfl
  have a59 : z59.regs.rsp+88 = spot s 936 := by
    rw [sp59];unfold spot atByte;rw [BitVec.add_assoc];rfl
  have mem68 : z68.mem = z59.mem.writeSize .q (spot s 936) (56) := by
    rw [← a59];rfl
  have d68 : Delta (bottom s) 936 8 z59.mem.read z68.mem.read := by
    rw [mem68];exact stored _ _ e _ (by decide)
  have f68 : Fixed s z68.mem := f59.next e d68 (by decide)
  have p68 := single68 (s:=z68) (f68.code e) pc68 e.running
  have sp68 : z68.regs.rsp = spot s 848 := sp
  rw [sp68] at p68
  let z77 := op68 z68
  have pc77 : z77.rip = base+77 := by
    change z68.rip+9 = _
    rw [pc68,BitVec.add_assoc];rfl
  have a68 : z68.regs.rsp+96 = spot s 944 := by
    rw [sp68];unfold spot atByte;rw [BitVec.add_assoc];rfl
  have mem77 : z77.mem = z68.mem.writeSize .q (spot s 944) (24) := by
    rw [← a68];rfl
  have d77 : Delta (bottom s) 944 8 z68.mem.read z77.mem.read := by
    rw [mem77];exact stored _ _ e _ (by decide)
  have f77 : Fixed s z77.mem := f68.next e d77 (by decide)
  refine ⟨z77,(prefixPath e).trans (p17.trans (p20.trans (p23.trans (p26.trans (p31.trans (p36.trans (p45.trans (p54.trans (p59.trans (p68)))))))))),
    ⟨pc77,e.running,e.forward,sp,rfl,rfl,rfl,f77⟩,⟨?_,?_,?_⟩,⟨?_,?_,?_⟩⟩
  · change z77.mem.readSize .q (spot s 880) = _
    rw [wordKept e d77 (by decide) (by decide) (by decide)]
    rw [wordKept e d68 (by decide) (by decide) (by decide)]
    rw [wordKept e d59 (by decide) (by decide) (by decide)]
    rw [wordKept e d54 (by decide) (by decide) (by decide)]
    rw [mem45,read_write_word]
  · rw [show spot s 880 + 8 = spot s 888 by unfold spot atByte; rw [BitVec.add_assoc];rfl]
    rw [wordKept e d77 (by decide) (by decide) (by decide)]
    rw [wordKept e d68 (by decide) (by decide) (by decide)]
    rw [wordKept e d59 (by decide) (by decide) (by decide)]
    rw [mem54,read_write_word]
  · rw [show spot s 880 + 16 = spot s 896 by unfold spot atByte; rw [BitVec.add_assoc];rfl]
    rw [wordKept e d77 (by decide) (by decide) (by decide)]
    rw [wordKept e d68 (by decide) (by decide) (by decide)]
    rw [wordKept e d59 (by decide) (by decide) (by decide)]
    rw [wordKept e d54 (by decide) (by decide) (by decide)]
    rw [wordKept e d45 (by decide) (by decide) (by decide)]
    rw [mem36,read_write_word]
  · change z77.mem.readSize .q (spot s 936) = _
    rw [wordKept e d77 (by decide) (by decide) (by decide)]
    rw [mem68,read_write_word]
  · rw [show spot s 936 + 8 = spot s 944 by unfold spot atByte; rw [BitVec.add_assoc];rfl]
    rw [mem77,read_write_word]
  · rw [show spot s 936 + 16 = spot s 952 by unfold spot atByte; rw [BitVec.add_assoc];rfl]
    rw [wordKept e d77 (by decide) (by decide) (by decide)]
    rw [wordKept e d68 (by decide) (by decide) (by decide)]
    rw [mem59,read_write_word]

end Quic.HkdfExtract.X86_64
