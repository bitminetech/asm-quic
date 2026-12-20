import Proofs.QuicStreamFrameGateProtect
import Expected.QuicStreamFrameX86GateImage
import Proofs.QuicStreamFrameX86PairLog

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

theorem loadLow (m : Mem) (x : Address) (prev : Val) :
    (Value.trunc .b (Value.writeView .b prev (m.readSize .b x))).setWidth 8 = m.read x := by
  simp [Value.trunc,Value.writeView,Mem.readSize,Size.mask,BitVec.setWidth_and,Mem.readN]
  all_goals try change _ &&& (BitVec.allOnes 8) &&& (BitVec.allOnes 8) = _
  all_goals try rw [BitVec.and_allOnes,BitVec.and_allOnes]

theorem writePair (e : Loaded l a) (w : Writing a fit s 385 (beforePair a.b.q fit)) :
    ∃ t, Path engine os.profile a.b (pairLog os.profile a.b fit) s t ∧ HeaderReady a fit t := by
  have h := w.exitAt
  have g := e.geometry
  have pair := g.pairRange w.filled.reach
  have dest : s.regs.rdi = pairPtr a.b fit := w.dest
  have src : s.regs.rsp+48 = localPtr os.profile a.b 48 := by rw [h.sp];exact localCell 48
  have next : s.regs.rsp+49 = localPtr os.profile a.b 48+1 := by
    rw [← src,BitVec.add_assoc];rfl
  have p0 : s.rip = a.b.entry+385 := h.pc
  let u := inst385 s
  let v := inst389 u
  have p1 : u.rip = a.b.entry+389 := by
    change s.rip+4 = _
    rw [p0,BitVec.add_assoc];rfl
  have p2 : v.rip = a.b.entry+391 := by
    change u.rip+2 = _
    rw [p1,BitVec.add_assoc];rfl
  have r0 := at_inst385 (s := s) e h.frame h.live p0
  have r1 := at_inst389 (s := u) e h.frame h.live p1
  have hit0 : Writable os.profile a.b (pairPtr a.b fit) :=
    .inr (.inl (by simpa using offset_in g.wire pair.1 (d := 0) (by decide)))
  have store0 : v.mem = s.mem.write (pairPtr a.b fit) (s.mem.read (localPtr os.profile a.b 48)) := by
    change s.mem.write s.regs.rdi
      ((Value.trunc .b (Value.writeView .b s.regs.rax (s.mem.readSize .b (s.regs.rsp+48)))).setWidth 8) = _
    rw [loadLow,dest,src]
  have f0 : Framed a v := h.frame.extend (by rw [store0];exact byteFrame _ hit0 _)
  have wrote0 : ByteWrite (bytes s.mem) (bytes v.mem) (pairPtr a.b fit)
      (bytes s.mem (localPtr os.profile a.b 48).toNat) := by
    rw [store0,byteAtAddress];exact byteWrite _ _ _
  let z := inst391 v
  let t := inst395 z
  have p3 : z.rip = a.b.entry+395 := by
    change v.rip+4 = _
    rw [p2,BitVec.add_assoc];rfl
  have p4 : t.rip = a.b.entry+398 := by
    change z.rip+3 = _
    rw [p3,BitVec.add_assoc];rfl
  have r2 := at_inst391 (s := v) e f0 h.live p2
  have r3 := at_inst395 (s := z) e f0 h.live p3
  have hit1 : Writable os.profile a.b (pairPtr a.b fit+1) :=
    .inr (.inl (by simpa using offset_in g.wire pair.2 (d := 0) (by decide)))
  have store1 : t.mem = v.mem.write (pairPtr a.b fit+1) (v.mem.read (localPtr os.profile a.b 48+1)) := by
    change v.mem.write (s.regs.rdi+1)
      ((Value.trunc .b (Value.writeView .b v.regs.rax (v.mem.readSize .b (s.regs.rsp+49)))).setWidth 8) = _
    rw [loadLow,dest,next]
  have f1 : Framed a t := f0.extend (by rw [store1];exact byteFrame _ hit1 _)
  have wrote1 : ByteWrite (bytes v.mem) (bytes t.mem) (pairPtr a.b fit+1)
      (bytes v.mem (localPtr os.profile a.b 48+1).toNat) := by
    rw [store1,byteAtAddress];exact byteWrite _ _ _
  have filled := w.filled.finish g wrote0 wrote1
  have path : Path engine os.profile a.b (pairLog os.profile a.b fit) s t := by
    have a1 : u.regs.rdi = pairPtr a.b fit := dest
    have a2 : v.regs.rsp+49 = localPtr os.profile a.b 48+1 := next
    have a3 : z.regs.rdi = pairPtr a.b fit := dest
    simp [observe,Ea.addr,Ea.offset,Regs.get,p0,p1,p2,p3] at r0 r1 r2 r3
    change Path engine os.profile a.b [⟨a.b.entry+385,4,[(.read,s.regs.rsp+48,1)]⟩] s u at r0
    change Path engine os.profile a.b [⟨a.b.entry+391,4,[(.read,v.regs.rsp+49,1)]⟩] v z at r2
    rw [src] at r0
    rw [a2] at r2
    rw [a1] at r1
    rw [a3] at r3
    exact r0.append (r1.append (r2.append r3))
  exact ⟨t,path,⟨f1,h.live,p4,h.sp,h.ambient,filled.restore g⟩,filled,
    w.stream,w.request,w.packet,w.report,w.direction⟩

end Quic.StreamFrame.X86_64
