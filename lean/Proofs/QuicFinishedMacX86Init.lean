import Proofs.QuicFinishedMacX86Zone

namespace Quic.FinishedMac.X86_64
open X86 Quic.TlsHash.X86_64
open Quic.HeapFree.Registered (Event)
open Quic.FinishedMac.Registered
open Quic.HkdfExtract (atByte within Delta Header)

set_option maxRecDepth 24000
set_option maxHeartbeats 2400000
attribute [local irreducible] x86Image x86Sites Crypto.X86_64.image

variable {os : OS} {base : Val} {s t u : Cpu} {a : Val} {m : Mem} {i j k : Nat}
variable {n ret : Nat} {v src : Val} {l : Mem}

structure Headers (s : Cpu) (m : Mem) : Prop where
  salt : Header (m.readSize .q) (spot s 1472)
  ikm : Header (m.readSize .q) (spot s 1528)

theorem Headers.keep (e : Entry os base s) (h : Headers s m)
    (d : Delta (bottom s) i n m.read l.read) (lo : i < 1824)
    (first : i+n ≤ 1472 ∨ 1496 ≤ i) (second : i+n ≤ 1528 ∨ 1552 ≤ i) : Headers s l :=
  ⟨headerKept e d lo (by decide) first h.salt,headerKept e d lo (by decide) second h.ikm⟩

def initLog (base : Val) (s : Cpu) :=
  (saveLog base s.regs.rsp 6 ++ [⟨base+10,7,[]⟩]) ++
  [⟨base+17,3,[]⟩,
   ⟨base+20,3,[]⟩,
   ⟨base+23,5,[]⟩,
   ⟨base+28,5,[(.write,spot s 1440+48,8)]⟩,
   ⟨base+33,9,[(.write,spot s 1440+32,8)]⟩,
   ⟨base+42,9,[(.write,spot s 1440+40,8)]⟩,
   ⟨base+51,5,[(.write,spot s 1440+104,8)]⟩,
   ⟨base+56,9,[(.write,spot s 1440+88,8)]⟩,
   ⟨base+65,9,[(.write,spot s 1440+96,8)]⟩]

theorem initHeaders (e : Entry os base s) :
    ∃ t, Path base s (initLog base s) t ∧ At base s t 74 ∧ Headers s t.mem := by
  let z17 := adjust s
  have pc17 : z17.rip = base+17 := by
    change s.rip+10+7 = _
    rw [e.pc,BitVec.add_assoc];rfl
  have sp : z17.regs.rsp = spot s 1440 := by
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
  let z28 := op23 z23
  have pc28 : z28.rip = base+28 := by
    change z23.rip+5 = _
    rw [pc23,BitVec.add_assoc];rfl
  have p28 := single28 (s:=z28) (f17.code e) pc28 e.running
  have sp28 : z28.regs.rsp = spot s 1440 := sp
  rw [sp28] at p28
  let z33 := op28 z28
  have pc33 : z33.rip = base+33 := by
    change z28.rip+5 = _
    rw [pc28,BitVec.add_assoc];rfl
  have a28 : z28.regs.rsp+48 = spot s 1488 := by
    rw [sp28];unfold spot atByte;rw [BitVec.add_assoc];rfl
  have mem33 : z33.mem = z17.mem.writeSize .q (spot s 1488) (32) := by
    rw [← a28];rfl
  have d33 : Delta (bottom s) 1488 8 z17.mem.read z33.mem.read := by
    rw [mem33];exact stored _ _ e _ (by decide)
  have f33 : Fixed s z33.mem := f17.next e d33 (by decide)
  have p33 := single33 (s:=z33) (f33.code e) pc33 e.running
  have sp33 : z33.regs.rsp = spot s 1440 := sp
  rw [sp33] at p33
  let z42 := op33 z33
  have pc42 : z42.rip = base+42 := by
    change z33.rip+9 = _
    rw [pc33,BitVec.add_assoc];rfl
  have a33 : z33.regs.rsp+32 = spot s 1472 := by
    rw [sp33];unfold spot atByte;rw [BitVec.add_assoc];rfl
  have mem42 : z42.mem = z33.mem.writeSize .q (spot s 1472) (56) := by
    rw [← a33];rfl
  have d42 : Delta (bottom s) 1472 8 z33.mem.read z42.mem.read := by
    rw [mem42];exact stored _ _ e _ (by decide)
  have f42 : Fixed s z42.mem := f33.next e d42 (by decide)
  have p42 := single42 (s:=z42) (f42.code e) pc42 e.running
  have sp42 : z42.regs.rsp = spot s 1440 := sp
  rw [sp42] at p42
  let z51 := op42 z42
  have pc51 : z51.rip = base+51 := by
    change z42.rip+9 = _
    rw [pc42,BitVec.add_assoc];rfl
  have a42 : z42.regs.rsp+40 = spot s 1480 := by
    rw [sp42];unfold spot atByte;rw [BitVec.add_assoc];rfl
  have mem51 : z51.mem = z42.mem.writeSize .q (spot s 1480) (24) := by
    rw [← a42];rfl
  have d51 : Delta (bottom s) 1480 8 z42.mem.read z51.mem.read := by
    rw [mem51];exact stored _ _ e _ (by decide)
  have f51 : Fixed s z51.mem := f42.next e d51 (by decide)
  have p51 := single51 (s:=z51) (f51.code e) pc51 e.running
  have sp51 : z51.regs.rsp = spot s 1440 := sp
  rw [sp51] at p51
  let z56 := op51 z51
  have pc56 : z56.rip = base+56 := by
    change z51.rip+5 = _
    rw [pc51,BitVec.add_assoc];rfl
  have a51 : z51.regs.rsp+104 = spot s 1544 := by
    rw [sp51];unfold spot atByte;rw [BitVec.add_assoc];rfl
  have mem56 : z56.mem = z51.mem.writeSize .q (spot s 1544) (32) := by
    rw [← a51];rfl
  have d56 : Delta (bottom s) 1544 8 z51.mem.read z56.mem.read := by
    rw [mem56];exact stored _ _ e _ (by decide)
  have f56 : Fixed s z56.mem := f51.next e d56 (by decide)
  have p56 := single56 (s:=z56) (f56.code e) pc56 e.running
  have sp56 : z56.regs.rsp = spot s 1440 := sp
  rw [sp56] at p56
  let z65 := op56 z56
  have pc65 : z65.rip = base+65 := by
    change z56.rip+9 = _
    rw [pc56,BitVec.add_assoc];rfl
  have a56 : z56.regs.rsp+88 = spot s 1528 := by
    rw [sp56];unfold spot atByte;rw [BitVec.add_assoc];rfl
  have mem65 : z65.mem = z56.mem.writeSize .q (spot s 1528) (56) := by
    rw [← a56];rfl
  have d65 : Delta (bottom s) 1528 8 z56.mem.read z65.mem.read := by
    rw [mem65];exact stored _ _ e _ (by decide)
  have f65 : Fixed s z65.mem := f56.next e d65 (by decide)
  have p65 := single65 (s:=z65) (f65.code e) pc65 e.running
  have sp65 : z65.regs.rsp = spot s 1440 := sp
  rw [sp65] at p65
  let z74 := op65 z65
  have pc74 : z74.rip = base+74 := by
    change z65.rip+9 = _
    rw [pc65,BitVec.add_assoc];rfl
  have a65 : z65.regs.rsp+96 = spot s 1536 := by
    rw [sp65];unfold spot atByte;rw [BitVec.add_assoc];rfl
  have mem74 : z74.mem = z65.mem.writeSize .q (spot s 1536) (24) := by
    rw [← a65];rfl
  have d74 : Delta (bottom s) 1536 8 z65.mem.read z74.mem.read := by
    rw [mem74];exact stored _ _ e _ (by decide)
  have f74 : Fixed s z74.mem := f65.next e d74 (by decide)
  refine ⟨z74,(prefixPath e).trans (p17.trans (p20.trans (p23.trans (p28.trans (p33.trans (p42.trans (p51.trans (p56.trans (p65))))))))),
    ⟨pc74,e.running,e.forward,sp,rfl,rfl,rfl,f74⟩,⟨?_,?_,?_⟩,⟨?_,?_,?_⟩⟩
  · change z74.mem.readSize .q (spot s 1472) = _
    rw [wordKept e d74 (by decide) (by decide) (by decide)]
    rw [wordKept e d65 (by decide) (by decide) (by decide)]
    rw [wordKept e d56 (by decide) (by decide) (by decide)]
    rw [wordKept e d51 (by decide) (by decide) (by decide)]
    rw [mem42,read_write_word]
  · rw [show spot s 1472 + 8 = spot s 1480 by unfold spot atByte; rw [BitVec.add_assoc];rfl]
    rw [wordKept e d74 (by decide) (by decide) (by decide)]
    rw [wordKept e d65 (by decide) (by decide) (by decide)]
    rw [wordKept e d56 (by decide) (by decide) (by decide)]
    rw [mem51,read_write_word]
  · rw [show spot s 1472 + 16 = spot s 1488 by unfold spot atByte; rw [BitVec.add_assoc];rfl]
    rw [wordKept e d74 (by decide) (by decide) (by decide)]
    rw [wordKept e d65 (by decide) (by decide) (by decide)]
    rw [wordKept e d56 (by decide) (by decide) (by decide)]
    rw [wordKept e d51 (by decide) (by decide) (by decide)]
    rw [wordKept e d42 (by decide) (by decide) (by decide)]
    rw [mem33,read_write_word]
  · change z74.mem.readSize .q (spot s 1528) = _
    rw [wordKept e d74 (by decide) (by decide) (by decide)]
    rw [mem65,read_write_word]
  · rw [show spot s 1528 + 8 = spot s 1536 by unfold spot atByte; rw [BitVec.add_assoc];rfl]
    rw [mem74,read_write_word]
  · rw [show spot s 1528 + 16 = spot s 1544 by unfold spot atByte; rw [BitVec.add_assoc];rfl]
    rw [wordKept e d74 (by decide) (by decide) (by decide)]
    rw [wordKept e d65 (by decide) (by decide) (by decide)]
    rw [mem56,read_write_word]

end Quic.FinishedMac.X86_64
