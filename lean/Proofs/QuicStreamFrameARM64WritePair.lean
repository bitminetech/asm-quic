import Proofs.QuicStreamFrameGateProtect
import Expected.QuicStreamFrameARM64GateImage
import Proofs.QuicStreamFrameARM64PairLog

namespace Quic.StreamFrame.ARM64
open Quic.Baseline Quic.StreamFrame.Registered
open Quic.Put24.Contract (Load Profile)
open Quic.HeapFree.Registered (Event)
open Quic.HeapAlloc (Bytes)

set_option maxRecDepth 50000
set_option maxHeartbeats 5000000

variable {os : OS} {l : Load os.profile} {a : Invocation os}

variable {s : Arm64.State}
open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_in)
open Quic.StreamFree.Registered (subvalid subinside submem)
variable {ring : Load os.profile}

variable {fit : representable a.b.q}

theorem writePair (e : Loaded l a) (w : Writing a fit s 384 (beforePair a.b.q fit)) :
    ∃ t, Path engine os.profile a.b (pairLog os.profile a.b fit) s t ∧ HeaderReady a fit t := by
  have h := w.exitAt
  have g := e.geometry
  have pair := g.pairRange w.filled.reach
  have dest : reg s 21 = pairPtr a.b fit := w.dest
  have src : s.sp+48 = localPtr os.profile a.b 48 := by rw [h.sp];exact localCell 48
  have next : s.sp+49 = localPtr os.profile a.b 48+1 := by
    rw [← src,BitVec.add_assoc];rfl
  have al : s.spAligned = true := by
    apply Quic.StreamAdvance.ARM64.spAligned_of_mod
    rw [h.sp];exact g.fp_aligned
  have p0 : s.pc = a.b.entry+384 := h.pc
  let u := inst384 s
  let v := inst388 u
  have p1 : u.pc = a.b.entry+388 := by
    change s.pc+4 = _
    rw [p0,BitVec.add_assoc];rfl
  have p2 : v.pc = a.b.entry+392 := by
    change u.pc+4 = _
    rw [p1,BitVec.add_assoc];rfl
  have r0 := at_inst384 (s := s) e h.frame h.live p0 al (h.frame.read e _ _ (by
    change reads os.profile a.b (s.sp+48) 1
    rw [src];exact .inr (.inr (.inr (.inr g.pairRead.1)))))
  have r1 := at_inst388 (s := u) e h.frame h.live p1 (h.frame.write e _ _ (by
    change writes os.profile a.b (reg s 21) 1
    rw [dest];exact .inr (.inl pair.1)))
  have hit0 : Writable os.profile a.b (pairPtr a.b fit) :=
    .inr (.inl (by simpa using offset_in g.wire pair.1 (d := 0) (by decide)))
  have store0 : v.mem = s.mem.write8 (pairPtr a.b fit) (s.mem.read8 (localPtr os.profile a.b 48)) := by
    change s.mem.write8 (reg s 21) (((s.mem.read8 (s.sp+48)).setWidth 64).setWidth 8) = _
    rw [dest,src];simp
  have f0 : Framed a v := h.frame.extend (by rw [store0];exact byteFrame _ hit0 _)
  have wrote0 : ByteWrite (bytes s.mem) (bytes v.mem) (pairPtr a.b fit)
      (bytes s.mem (localPtr os.profile a.b 48).toNat) := by
    rw [store0,byteAtAddress];exact byteWrite _ _ _
  let z := inst392 v
  let t := inst396 z
  have p3 : z.pc = a.b.entry+396 := by
    change v.pc+4 = _
    rw [p2,BitVec.add_assoc];rfl
  have p4 : t.pc = a.b.entry+400 := by
    change z.pc+4 = _
    rw [p3,BitVec.add_assoc];rfl
  have r2 := at_inst392 (s := v) e f0 h.live p2 al (f0.read e _ _ (by
    change reads os.profile a.b (s.sp+49) 1
    rw [next];exact .inr (.inr (.inr (.inr g.pairRead.2)))))
  have r3 := at_inst396 (s := z) e f0 h.live p3 (f0.write e _ _ (by
    change writes os.profile a.b (reg s 21+1) 1
    rw [dest];exact .inr (.inl pair.2)))
  have hit1 : Writable os.profile a.b (pairPtr a.b fit+1) :=
    .inr (.inl (by simpa using offset_in g.wire pair.2 (d := 0) (by decide)))
  have store1 : t.mem = v.mem.write8 (pairPtr a.b fit+1) (v.mem.read8 (localPtr os.profile a.b 48+1)) := by
    change v.mem.write8 (reg s 21+1) (((v.mem.read8 (s.sp+49)).setWidth 64).setWidth 8) = _
    rw [dest,next];simp
  have f1 : Framed a t := f0.extend (by rw [store1];exact byteFrame _ hit1 _)
  have wrote1 : ByteWrite (bytes v.mem) (bytes t.mem) (pairPtr a.b fit+1)
      (bytes v.mem (localPtr os.profile a.b 48+1).toNat) := by
    rw [store1,byteAtAddress];exact byteWrite _ _ _
  have filled := w.filled.finish g wrote0 wrote1
  have path : Path engine os.profile a.b (pairLog os.profile a.b fit) s t := by
    change Path engine os.profile a.b [⟨a.b.entry+384,4,[(.read,s.sp+48,1)]⟩] s u at r0
    change Path engine os.profile a.b [⟨a.b.entry+388,4,[(.write,reg s 21,1)]⟩] u v at r1
    change Path engine os.profile a.b [⟨a.b.entry+392,4,[(.read,s.sp+49,1)]⟩] v z at r2
    change Path engine os.profile a.b [⟨a.b.entry+396,4,[(.write,reg s 21+1,1)]⟩] z t at r3
    rw [src] at r0
    rw [next] at r2
    rw [dest] at r1 r3
    exact r0.append (r1.append (r2.append r3))
  exact ⟨t,path,⟨f1,h.live,p4,h.sp,h.ambient,filled.restore g⟩,filled,
    w.stream,w.request,w.packet,w.report,w.count,w.total,w.selectedFin⟩

end Quic.StreamFrame.ARM64
