import Proofs.QuicStreamFrameGateProtect
import Expected.QuicStreamFrameARM64GateImage
import Proofs.QuicStreamFrameARM64RefLog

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

theorem writeRefTail (e : Loaded l a) (w : RefHead a fit s) :
    ∃ t, Path engine os.profile a.b (refTailLog os.profile a.b) s t ∧ BeforeAdd a fit t := by
  have h := w.exitAt
  have g := e.geometry
  have f0 := h.frame
  have st0 := w.stage
  have p0 : s.pc = a.b.entry+428 := h.pc
  have al : s.spAligned = true := by
    apply Quic.StreamAdvance.ARM64.spAligned_of_mod
    rw [h.sp];exact g.fp_aligned
  have loc0 : reg s 22 = a.b.request := w.request
  let u1 := inst428 s
  have p1 : u1.pc = a.b.entry+432 := by
    change s.pc+4 = _
    rw [p0,BitVec.add_assoc];rfl
  have r0 := at_inst428 (s := s) e f0 h.live p0 (f0.read e _ _ (by
    change reads os.profile a.b (reg s 22) 8
    rw [loc0];exact .inr (.inr (.inl (includes (by change 8 ≤ 64;decide))))))
  let u2 := inst432 u1
  have p2 : u2.pc = a.b.entry+436 := by
    change u1.pc+4 = _
    rw [p1,BitVec.add_assoc];rfl
  have r1 := at_inst432 (s := u1) e f0 h.live p1
  have loc2 : s.sp+72 = localPtr os.profile a.b 72 := by rw [h.sp];exact localCell 72
  let u3 := inst436 u2
  have p3 : u3.pc = a.b.entry+440 := by
    change u2.pc+4 = _
    rw [p2,BitVec.add_assoc];rfl
  have r2 := at_inst436 (s := u2) e f0 h.live p2 al (f0.write e _ _ (by
    change writes os.profile a.b (s.sp+72) 8
    rw [loc2];exact localWrite g (by decide) (by decide)))
  have mem0 : u3.mem = s.mem.write64 (localPtr os.profile a.b 72) (refValue a.b.q fit).offsetLength := by
    have valid : a.b.request.toNat+8 ≤ 2^64 := subvalid g.args (includes (by change 8 ≤ 64;decide))
    have off := st0.offset g e.fields (fun _ ok => Quic.TPWrite.ARM64.read_word _ _ ok)
    rw [← Quic.TPWrite.ARM64.read_word _ _ valid] at off
    change s.mem.write64 (s.sp+72) (((s.mem.read64 (reg s 22)).setWidth 64) ||| (reg s 26 <<< 48)) = _
    rw [loc2,loc0,w.count,off,BitVec.setWidth_eq];rfl
  obtain ⟨f1,eq⟩ := store_at e f0 (localWrite g (by decide) (by decide)) mem0
  have wr0 : Stored (bytes s.mem) (bytes u3.mem) (localPtr os.profile a.b 72) 8 (refValue a.b.q fit).offsetLength.toNat :=
    Stored.ofWrite eq (refValue a.b.q fit).offsetLength.isLt
  have st1 := st0.store g wr0 (by decide) (by decide)
  let u4 := inst440 u3
  have p4 : u4.pc = a.b.entry+444 := by
    change u3.pc+4 = _
    rw [p3,BitVec.add_assoc];rfl
  have r3 := at_inst440 (s := u3) e f1 h.live p3
  let u5 := inst444 u4
  have p5 : u5.pc = a.b.entry+448 := by
    change u4.pc+4 = _
    rw [p4,BitVec.add_assoc];rfl
  have r4 := at_inst444 (s := u4) e f1 h.live p4 al
  have route : Path engine os.profile a.b (refTailLog os.profile a.b) s u5 := by
    change Path engine os.profile a.b [⟨a.b.entry+428,4,[(.read,reg s 22,8)]⟩] s u1 at r0
    rw [loc0] at r0
    change Path engine os.profile a.b [⟨a.b.entry+432,4,[]⟩] u1 u2 at r1
    change Path engine os.profile a.b [⟨a.b.entry+436,4,[(.write,s.sp+72,8)]⟩] u2 u3 at r2
    rw [loc2] at r2
    change Path engine os.profile a.b [⟨a.b.entry+440,4,[]⟩] u3 u4 at r3
    change Path engine os.profile a.b [⟨a.b.entry+444,4,[]⟩] u4 u5 at r4
    exact r0.append (r1.append (r2.append (r3.append (r4))))
  obtain ⟨_,head⟩ := w.head
  have pair := refPair g head wr0
  have arg : reg u5 1 = localPtr os.profile a.b 64 := by
    change s.sp+64 = _
    rw [h.sp];exact localCell 64
  exact ⟨u5,route,⟨f1,h.live,p5,h.sp,h.ambient,st1.keep.bank⟩,st1,pair,
    w.packet,w.report,w.count,w.total,w.packet,arg⟩

end Quic.StreamFrame.ARM64
