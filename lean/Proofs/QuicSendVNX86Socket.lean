import Proofs.QuicSendVNX86At
namespace Quic.SendVN.X86_64
open X86 Quic.TlsHash.X86_64
open Quic.HeapFree.Registered (Event)
open Quic.SendVN.Registered

set_option maxRecDepth 24000
set_option maxHeartbeats 2400000
attribute [local irreducible] x86Image x86Sites Crypto.X86_64.image

variable {os : OS} {base : Val} {s t u : Cpu} {a : Val} {m : Mem} {i j k : Nat}

def socketLog (base sp : Val) (p : Pointers) (l : Layout) : List Event :=
  [⟨base+83,5,[(.read,sp+64,8)]⟩,⟨base+88,4,[(.read,p.scratch+8,8)]⟩,
   ⟨base+92,4,[(.write,sp,8)]⟩,⟨base+96,5,[(.read,p.event+16,8)]⟩,
   ⟨base+101,4,[(.write,l.slot+16,8)]⟩]

theorem socket (e : Entry os base s) (h : At base s t 83)
    (amount : t.mem.readSize .q (spillAddress s 9) = BitVec.ofNat 64 (data s).used) :
    ∃ v, Path base t (socketLog base (s.regs.rsp-136) (pointers s) (data s)) v ∧
      At base s v 105 ∧ v.regs.rax = (data s).slot ∧
      v.mem.readSize .q (spillAddress s 17) = (data s).slot ∧
      v.mem.readSize .q ((data s).slot+16) = s.mem.readSize .q ((pointers s).event+16) := by
  let z83 := t
  have pc83 : z83.rip = base+83 := h.pc
  have code := h.ready.stable.code e
  have p83 := single83 (s:=z83) code pc83 h.live
  let z88 := op83 z83
  have pc88 : z88.rip = base+88 := by
    change z83.rip+5 = _
    rw [pc83,BitVec.add_assoc];rfl
  have p88 := single88 (s:=z88) code pc88 h.live
  let z92 := op88 z88
  have pc92 : z92.rip = base+92 := by
    change z88.rip+4 = _
    rw [pc88,BitVec.add_assoc];rfl
  have p92 := single92 (s:=z92) code pc92 h.live
  let z96 := op92 z92
  have pc96 : z96.rip = base+96 := by
    change z92.rip+4 = _
    rw [pc92,BitVec.add_assoc];rfl
  have ptr : z92.regs.rax = (data s).slot := by
    change t.mem.readSize .q (t.regs.rsp+64) + t.mem.readSize .q (t.regs.r14+8) = _
    rw [h.sp,show s.regs.rsp-136+64 = spillAddress s 9 by unfold spillAddress;bv_omega,
      amount,h.scratch,show s.regs.r14 = (pointers s).scratch by rfl,h.ready.stable.actions e,BitVec.add_comm];rfl
  have saved : z96.mem = t.mem.writeSize .q (spillAddress s 17) (data s).slot := by
    change t.mem.writeSize .q t.regs.rsp z92.regs.rax = _
    rw [ptr,h.sp];rfl
  have rd : Ready s z96.mem := by
    rw [saved];exact h.ready.spill e (by decide) (by decide) _
  have p96 := single96 (s:=z96) (rd.stable.code e) pc96 h.live
  let z101 := op96 z96
  have pc101 : z101.rip = base+101 := by
    change z96.rip+5 = _
    rw [pc96,BitVec.add_assoc];rfl
  have p101 := single101 (s:=z101) (rd.stable.code e) pc101 h.live
  let z105 := op101 z101
  have pc105 : z105.rip = base+105 := by
    change z101.rip+4 = _
    rw [pc101,BitVec.add_assoc];rfl
  have path := p83.trans (p88.trans (p92.trans (p96.trans (p101))))
  have val : z101.regs.rcx = s.mem.readSize .q ((pointers s).event+16) := by
    change z96.mem.readSize .q (t.regs.r12+16) = _
    rw [h.event];exact rd.stable.socket e
  have stored : z105.mem = z96.mem.writeSize .q (offset (data s).slot 16)
      (s.mem.readSize .q ((pointers s).event+16)) := by
    change z96.mem.writeSize .q (z92.regs.rax+16) z101.regs.rcx = _
    rw [val,ptr];rfl
  change Path base t [⟨base+83,5,[(.read,t.regs.rsp+64,8)]⟩,⟨base+88,4,[(.read,t.regs.r14+8,8)]⟩,
    ⟨base+92,4,[(.write,t.regs.rsp,8)]⟩,⟨base+96,5,[(.read,t.regs.r12+16,8)]⟩,
    ⟨base+101,4,[(.write,z92.regs.rax+16,8)]⟩] z105 at path
  rw [h.sp,h.scratch,h.event,ptr] at path
  refine ⟨z105,path,⟨pc105,h.live,h.df,h.sp,h.bp,h.event,h.size,h.scratch,h.node,?_⟩,ptr,?_,?_⟩
  · rw [stored]
    exact rd.write e (by decide) (by unfold Layout.bodyEnd;omega) _
  · rw [stored,rd.spillRead e (by decide) (by have := rd.slot.low;omega),saved,read_write_word]
  · rw [stored]
    exact read_write_word _ _ _

end Quic.SendVN.X86_64
