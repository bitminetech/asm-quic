import Proofs.QuicSendVNX86Emit
namespace Quic.SendVN.X86_64
open X86 Quic.TlsHash.X86_64
open Quic.HeapFree.Registered (Event)
open Quic.SendVN.Registered

set_option maxRecDepth 24000
set_option maxHeartbeats 2400000
attribute [local irreducible] x86Image x86Sites Crypto.X86_64.image

variable {os : OS} {base : Val} {s t u : Cpu} {a : Val} {m : Mem} {i j k : Nat}


def leadLog (base sp a hdr : Val) : List Event :=
  [⟨base+201,5,[(.read,sp+8,8)]⟩,⟨base+206,3,[(.read,a,1),(.write,a,1)]⟩,
   ⟨base+209,7,[(.write,a+1,4)]⟩,⟨base+216,4,[(.read,hdr+24,8)]⟩,
   ⟨base+220,3,[(.write,a+5,1)]⟩,⟨base+223,4,[]⟩,⟨base+227,4,[(.read,hdr+16,8)]⟩]

theorem masked (m : Mem) (a : Val) :
    UInt8.ofBitVec (((m.readSize .b a ||| 128) &&& 255#64).setWidth 8) =
      UInt8.ofBitVec (m.read a) ||| 128 := by
  apply UInt8.eq_of_toBitVec_eq
  simp [Mem.readSize,Mem.readN,Size.bytes]
  all_goals bv_decide

theorem truncated (n : Nat) :
    UInt8.ofBitVec ((BitVec.ofNat 64 n &&& 255#64).setWidth 8) = UInt8.ofNat n := by
  apply UInt8.eq_of_toBitVec_eq
  simp
  change BitVec.ofNat 8 n &&& 255#8 = BitVec.ofNat 8 n
  bv_decide

theorem startPacket (e : Entry os base s) (d : Drawn base s t) :
    ∃ u, Path base t (leadLog base (s.regs.rsp-136) ((data s).slot+64) s.regs.rdi) u ∧
      At base s u 231 (changed s) ∧ u.regs.rdi = offset (data s).slot 70 ∧
      u.regs.rsi = (data s).scid ∧ u.regs.rdx = BitVec.ofNat 64 (data s).s ∧
      Payload s u.mem 6 (lead (data s) (nonce s)) := by
  have h := d.atSite
  let z201 := t
  have pc201 : z201.rip = base+201 := h.pc
  have code := h.ready.stable.code e
  have p201 := single201 (s:=z201) code pc201 h.live
  let z206 := op201 z201
  have pc206 : z206.rip = base+206 := by
    change z201.rip+5 = _
    rw [pc201,BitVec.add_assoc];rfl
  have ptr : z206.regs.rax = (data s).slot+64 := by
    change t.mem.readSize .q (t.regs.rsp+8) = _
    rw [h.sp,show s.regs.rsp-136+8 = spillAddress s 16 by unfold spillAddress;bv_omega]
    exact d.packet
  have p206 := single206 (s:=z206) code pc206 h.live
  let z209 := op206 z206
  have pc209 : z209.rip = base+209 := by
    change z206.rip+3 = _
    rw [pc206,BitVec.add_assoc];rfl
  have m1 : z209.mem = t.mem.writeSize .b (offset (data s).slot (64+0))
      ((t.mem.readSize .b ((data s).slot+64) ||| 128) &&& 255#64) := by
    change t.mem.writeSize .b z206.regs.rax ((t.mem.readSize .b z206.regs.rax ||| 128) &&& 255#64) = _
    rw [ptr];rfl
  have first : Ready s z209.mem (changed s) ∧ Payload s z209.mem 1 [nonce s ||| 128] := by
    rw [m1]
    have q := h.ready.emitByte e (Filled.start d.prefixData) (by unfold packetSize;omega)
      ((t.mem.readSize .b ((data s).slot+64) ||| 128) &&& 255#64)
    dsimp only at q
    rw [masked,d.firstByte] at q
    exact q
  have p209 := single209 (s:=z209) (first.1.stable.code e) pc209 h.live
  let z216 := op209 z209
  have pc216 : z216.rip = base+216 := by
    change z209.rip+7 = _
    rw [pc209,BitVec.add_assoc];rfl
  have m2 : z216.mem = z209.mem.writeSize .d (offset (data s).slot (64+1)) 0 := by
    change z209.mem.writeSize .d (z206.regs.rax+1) 0 = _
    rw [ptr,BitVec.add_assoc];rfl
  have version : Ready s z216.mem (changed s) ∧ Payload s z216.mem 5 [nonce s ||| 128,0,0,0,0] := by
    rw [m2]
    exact first.1.emitFour e first.2 (by unfold packetSize;omega) 0 (.inl rfl)
  have code2 := version.1.stable.code e
  have p216 := single216 (s:=z216) code2 pc216 h.live
  let z220 := op216 z216
  have pc220 : z220.rip = base+220 := by
    change z216.rip+4 = _
    rw [pc216,BitVec.add_assoc];rfl
  have size : z220.regs.rdx = BitVec.ofNat 64 (data s).s := by
    change z216.mem.readSize .q (t.regs.rbp+24) = _
    rw [h.bp]
    have q := version.1.stable.header e (i:=24) (by decide)
    refine q.trans ?_
    simp [data,layout,offset]
  have p220 := single220 (s:=z220) code2 pc220 h.live
  let z223 := op220 z220
  have pc223 : z223.rip = base+223 := by
    change z220.rip+3 = _
    rw [pc220,BitVec.add_assoc];rfl
  have m3 : z223.mem = z216.mem.writeSize .b (offset (data s).slot (64+5))
      (BitVec.ofNat 64 (data s).s &&& 255#64) := by
    change z216.mem.writeSize .b (z206.regs.rax+5) (z220.regs.rdx &&& 255#64) = _
    rw [size,ptr,BitVec.add_assoc];rfl
  have full : Ready s z223.mem (changed s) ∧ Payload s z223.mem 6 (lead (data s) (nonce s)) := by
    rw [m3]
    have q := version.1.emitByte e version.2 (by unfold packetSize;omega)
      (BitVec.ofNat 64 (data s).s &&& 255#64)
    dsimp only at q
    rw [truncated] at q
    exact q
  have code3 := full.1.stable.code e
  have p223 := single223 (s:=z223) code3 pc223 h.live
  let z227 := op223 z223
  have pc227 : z227.rip = base+227 := by
    change z223.rip+4 = _
    rw [pc223,BitVec.add_assoc];rfl
  have p227 := single227 (s:=z227) code3 pc227 h.live
  let z231 := op227 z227
  have pc231 : z231.rip = base+231 := by
    change z227.rip+4 = _
    rw [pc227,BitVec.add_assoc];rfl
  have path := p201.trans (p206.trans (p209.trans (p216.trans (p220.trans (p223.trans (p227))))))
  have trace : Path base t (leadLog base (s.regs.rsp-136) ((data s).slot+64) s.regs.rdi) z231 := by
    rw [← h.sp,← ptr,← h.bp];exact path
  refine ⟨_,trace,⟨pc231,h.live,h.df,h.sp,h.bp,h.event,h.size,h.scratch,h.node,full.1⟩,?_,?_,size,full.2⟩
  · change z206.regs.rax+6 = _
    rw [ptr,BitVec.add_assoc];rfl
  · change z223.mem.readSize .q (t.regs.rbp+16) = _
    rw [h.bp];exact full.1.stable.header e (i:=16) (by decide)

#print axioms startPacket
end Quic.SendVN.X86_64
