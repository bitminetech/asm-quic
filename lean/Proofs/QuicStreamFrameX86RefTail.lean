import Proofs.QuicStreamFrameGateProtect
import Expected.QuicStreamFrameX86GateImage
import Proofs.QuicStreamFrameX86RefLog

namespace Quic.StreamFrame.X86_64
open X86
open Quic.Baseline Quic.StreamFrame.Registered
open Quic.Put24.Contract (Load Profile)
open Quic.HeapFree.Registered (Event)
open Quic.HeapAlloc (Bytes)

set_option maxRecDepth 50000
set_option maxHeartbeats 6000000

variable {os : OS} {l : Load os.profile} {a : Invocation os}

variable {s : Cpu}
open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_in)
open Quic.StreamFree.Registered (subvalid subinside submem)
variable {ring : Load os.profile}

variable {fit : representable a.b.q}

theorem writeRefTail (e : Loaded l a) (w : RefHead a fit s) :
    ∃ t, Path engine os.profile a.b (refTailLog os.profile a.b) s t ∧ BeforeAdd a fit t := by
  have h := w.exitAt
  have g := e.geometry
  have f0 := h.frame
  have st0 := w.stage
  have p0 : s.rip = a.b.entry+427 := h.pc
  have loc0 : s.regs.rsp+40 = localPtr os.profile a.b 40 := by rw [h.sp];exact localCell 40
  let u1 := inst427 s
  have p1 : u1.rip = a.b.entry+432 := by
    change s.rip+5 = _
    rw [p0,BitVec.add_assoc];rfl
  have r0 := at_inst427 (s := s) e f0 h.live p0
  let u2 := inst432 u1
  have p2 : u2.rip = a.b.entry+436 := by
    change u1.rip+4 = _
    rw [p1,BitVec.add_assoc];rfl
  have r1 := at_inst432 (s := u1) e f0 h.live p1
  have loc2 : s.regs.r13 = a.b.request := w.request
  let u3 := inst436 u2
  have p3 : u3.rip = a.b.entry+440 := by
    change u2.rip+4 = _
    rw [p2,BitVec.add_assoc];rfl
  have r2 := at_inst436 (s := u2) e f0 h.live p2
  have loc3 : s.regs.rsp+72 = localPtr os.profile a.b 72 := by rw [h.sp];exact localCell 72
  let u4 := inst440 u3
  have p4 : u4.rip = a.b.entry+445 := by
    change u3.rip+5 = _
    rw [p3,BitVec.add_assoc];rfl
  have r3 := at_inst440 (s := u3) e f0 h.live p3
  have mem0 : u4.mem = s.mem.writeSize .q (localPtr os.profile a.b 72) (refValue a.b.q fit).offsetLength := by
    have valid : a.b.request.toNat+8 ≤ 2^64 := subvalid g.args (includes (by change 8 ≤ 64;decide))
    have off := st0.offset g e.fields (fun _ ok => Quic.TPWrite.X86_64.read_word _ _ ok)
    rw [← Quic.TPWrite.X86_64.read_word _ _ valid] at off
    have len := st0.keep.count
    rw [← Quic.TPWrite.X86_64.read_word _ _ (g.localValid (n := 8) (by decide) (by decide))] at len
    change s.mem.writeSize .q (s.regs.rsp+72) (u2.regs.rax ||| s.mem.readSize .q s.regs.r13) = _
    have sh : u2.regs.rax = lengthValue a.b.q fit <<< 48 := by
      change Value.trunc .q ((Value.trunc .q (s.mem.readSize .q (s.regs.rsp+40))) <<< 48) = _
      rw [loc0,len];simp [Value.trunc,Size.mask]
      have ones (x : Val) : x &&& 18446744073709551615#64 = x := BitVec.and_allOnes
      rw [ones,ones]
    rw [loc3,loc2,off,sh,BitVec.or_comm];rfl
  obtain ⟨f1,eq⟩ := store_at e f0 (localWrite g (by decide) (by decide)) mem0
  have wr0 : Stored (bytes s.mem) (bytes u4.mem) (localPtr os.profile a.b 72) 8 (refValue a.b.q fit).offsetLength.toNat :=
    Stored.ofWrite eq (refValue a.b.q fit).offsetLength.isLt
  have st1 := st0.store g wr0 (by decide) (by decide)
  let u5 := inst445 u4
  have p5 : u5.rip = a.b.entry+448 := by
    change u4.rip+3 = _
    rw [p4,BitVec.add_assoc];rfl
  have r4 := at_inst445 (s := u4) e f1 h.live p4
  let u6 := inst448 u5
  have p6 : u6.rip = a.b.entry+453 := by
    change u5.rip+5 = _
    rw [p5,BitVec.add_assoc];rfl
  have r5 := at_inst448 (s := u5) e f1 h.live p5
  have route : Path engine os.profile a.b (refTailLog os.profile a.b) s u6 := by
    simp [observe,Ea.addr,Ea.offset,Regs.get,p0] at r0
    change Path engine os.profile a.b [⟨a.b.entry+427,5,[(.read,s.regs.rsp+40,8)]⟩] s u1 at r0
    rw [loc0] at r0
    simp [observe,p1] at r1
    change Path engine os.profile a.b [⟨a.b.entry+432,4,[]⟩] u1 u2 at r1
    simp [observe,Ea.addr,Ea.offset,Regs.get,p2] at r2
    change Path engine os.profile a.b [⟨a.b.entry+436,4,[(.read,s.regs.r13,8)]⟩] u2 u3 at r2
    rw [loc2] at r2
    simp [observe,Ea.addr,Ea.offset,Regs.get,p3] at r3
    change Path engine os.profile a.b [⟨a.b.entry+440,5,[(.write,s.regs.rsp+72,8)]⟩] u3 u4 at r3
    rw [loc3] at r3
    simp [observe,p4] at r4
    change Path engine os.profile a.b [⟨a.b.entry+445,3,[]⟩] u4 u5 at r4
    simp [observe,p5] at r5
    change Path engine os.profile a.b [⟨a.b.entry+448,5,[]⟩] u5 u6 at r5
    exact r0.append (r1.append (r2.append (r3.append (r4.append (r5)))))
  obtain ⟨_,head⟩ := w.head
  have pair := refPair g head wr0
  have arg : u6.regs.rsi = localPtr os.profile a.b 64 := by
    change s.regs.rsp+64 = _
    rw [h.sp];exact localCell 64
  exact ⟨u6,route,⟨f1,h.live,p6,h.sp,h.ambient,st1.keep.bank⟩,st1,pair,
    w.packet,w.report,w.direction,w.packet,arg⟩

end Quic.StreamFrame.X86_64
