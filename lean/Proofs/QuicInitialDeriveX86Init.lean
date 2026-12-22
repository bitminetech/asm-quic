import Proofs.QuicInitialDeriveX86Zone

namespace Quic.InitialDerive.X86_64
open X86 Quic.TlsHash.X86_64
open Quic.HeapFree.Registered (Event)
open Quic.InitialDerive.Registered
open Quic.HkdfExtract (atByte within inside plus Delta)

set_option maxRecDepth 24000
set_option maxHeartbeats 2400000
attribute [local irreducible] x86Image x86Sites Crypto.X86_64.image

variable {os : OS} {w : Bool} {base : Val} {s t u : Cpu} {a : Val} {m : Mem} {i j k : Nat}
variable {n ret : Nat} {v src : Val} {l : Mem}

def initLog (base : Val) (s : Cpu) :=
  (saveLog base s.regs.rsp 6 ++ [⟨base+10,7,[]⟩]) ++
  [⟨base+17,3,[]⟩,
   ⟨base+20,3,[]⟩,
   ⟨base+23,3,[(.read,s.regs.rsi,8)]⟩,
   ⟨base+26,5,[]⟩,
   ⟨base+31,5,[(.write,spot s 1536+48,8)]⟩,
   ⟨base+36,9,[(.write,spot s 1536+32,8)]⟩,
   ⟨base+45,9,[(.write,spot s 1536+40,8)]⟩]

theorem initSalt (e : Entry os base s) :
    ∃ t, Path base s (initLog base s) t ∧ At base s t 54 ∧
      Header (t.mem.readSize .q) (spot s 1568) 20 := by
  let z17 := adjust s
  have pc17 : z17.rip = base+17 := by
    change s.rip+10+7 = _
    rw [e.pc,BitVec.add_assoc];rfl
  have sp : z17.regs.rsp = spot s 1536 := by
    change s.regs.rsp-48-344 = _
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
  have addr : z23.regs.rbx = s.regs.rsi := rfl
  rw [addr] at p23
  have len : z23.mem.readSize .q z23.regs.rbx = s.mem.readSize .q s.regs.rsi := by
    rw [addr]
    apply read_word_unchanged
    intro j hj
    exact f17.same e (e.buffers.cid.away (show j < 32 by omega))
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
  have sp31 : z31.regs.rsp = spot s 1536 := sp
  rw [sp31] at p31
  let z36 := op31 z31
  have pc36 : z36.rip = base+36 := by
    change z31.rip+5 = _
    rw [pc31,BitVec.add_assoc];rfl
  have a31 : z31.regs.rsp+48 = spot s 1584 := by
    rw [sp31];unfold spot atByte;rw [BitVec.add_assoc];rfl
  have mem36 : z36.mem = z17.mem.writeSize .q (spot s 1584) (20) := by
    rw [← a31];rfl
  have d36 : Delta (bottom s) 1584 8 z17.mem.read z36.mem.read := by
    rw [mem36];exact stored _ _ e _ (by decide)
  have f36 : Fixed s z36.mem := f17.next e d36 (by decide)
  have p36 := single36 (s:=z36) (f36.code e) pc36 e.running
  have sp36 : z36.regs.rsp = spot s 1536 := sp
  rw [sp36] at p36
  let z45 := op36 z36
  have pc45 : z45.rip = base+45 := by
    change z36.rip+9 = _
    rw [pc36,BitVec.add_assoc];rfl
  have a36 : z36.regs.rsp+32 = spot s 1568 := by
    rw [sp36];unfold spot atByte;rw [BitVec.add_assoc];rfl
  have mem45 : z45.mem = z36.mem.writeSize .q (spot s 1568) (48) := by
    rw [← a36];rfl
  have d45 : Delta (bottom s) 1568 8 z36.mem.read z45.mem.read := by
    rw [mem45];exact stored _ _ e _ (by decide)
  have f45 : Fixed s z45.mem := f36.next e d45 (by decide)
  have p45 := single45 (s:=z45) (f45.code e) pc45 e.running
  have sp45 : z45.regs.rsp = spot s 1536 := sp
  rw [sp45] at p45
  let z54 := op45 z45
  have pc54 : z54.rip = base+54 := by
    change z45.rip+9 = _
    rw [pc45,BitVec.add_assoc];rfl
  have a45 : z45.regs.rsp+40 = spot s 1576 := by
    rw [sp45];unfold spot atByte;rw [BitVec.add_assoc];rfl
  have mem54 : z54.mem = z45.mem.writeSize .q (spot s 1576) (24) := by
    rw [← a45];rfl
  have d54 : Delta (bottom s) 1576 8 z45.mem.read z54.mem.read := by
    rw [mem54];exact stored _ _ e _ (by decide)
  have f54 : Fixed s z54.mem := f45.next e d54 (by decide)
  refine ⟨z54,(prefixPath e).trans (p17.trans (p20.trans (p23.trans (p26.trans
    (p31.trans (p36.trans p45)))))),⟨pc54,e.running,e.forward,sp,len,rfl,rfl,f54⟩,?_,?_,?_⟩
  · rw [wordKept e d54 (by decide) (by decide) (by decide),mem45,read_write_word]
  · rw [show atByte (spot s 1568) 8 = spot s 1576 from plus _ _ _,mem54,read_write_word]
  · rw [show atByte (spot s 1568) 16 = spot s 1584 from plus _ _ _]
    rw [wordKept e d54 (by decide) (by decide) (by decide)]
    rw [wordKept e d45 (by decide) (by decide) (by decide),mem36,read_write_word]
    rfl

#print axioms initSalt
end Quic.InitialDerive.X86_64
