import Proofs.QuicStreamFrameGateProtect
import Expected.QuicStreamFrameARM64GateImage
import Proofs.QuicStreamFrameARM64RefLog

namespace Quic.StreamFrame.ARM64
open Quic.Baseline Quic.StreamFrame.Registered
open Quic.Put24.Contract (Load Profile)
open Quic.HeapFree.Registered (Event)
open Quic.HeapAlloc (Bytes)

set_option maxRecDepth 50000
set_option maxHeartbeats 400000

variable {os : OS} {l : Load os.profile} {a : Invocation os}

variable {s : Arm64.State}
open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_in)
open Quic.StreamFree.Registered (subvalid subinside submem)
variable {ring : Load os.profile}

variable {fit : representable a.b.q}

theorem writeRefHead (e : Loaded l a) (w : HeaderReady a fit s) :
    ∃ t, Path engine os.profile a.b (refHeadLog os.profile a.b) s t ∧ RefHead a fit t := by
  have h := w.exitAt
  have g := e.geometry
  have f0 := h.frame
  have st0 := w.staging e
  have p0 : s.pc = a.b.entry+400 := h.pc
  have al : s.spAligned = true := by
    apply Quic.StreamAdvance.ARM64.spAligned_of_mod
    rw [h.sp];exact g.fp_aligned
  let u1 := inst400 s
  have p1 : u1.pc = a.b.entry+404 := by
    change s.pc+4 = _
    rw [p0,BitVec.add_assoc];rfl
  have r0 := at_inst400 (s := s) e f0 h.live p0
  have loc1 : s.sp+64 = localPtr os.profile a.b 64 := by rw [h.sp];exact localCell 64
  let u2 := inst404 u1
  have p2 : u2.pc = a.b.entry+408 := by
    change u1.pc+4 = _
    rw [p1,BitVec.add_assoc];rfl
  have r1 := at_inst404 (s := u1) e f0 h.live p1 al (f0.write e _ _ (by
    change writes os.profile a.b (s.sp+64) 1
    rw [loc1];exact localWrite g (by decide) (by decide)))
  have mem0 : u2.mem = s.mem.write8 (localPtr os.profile a.b 64) 2 := by
    change s.mem.write8 (s.sp+64) 2 = _
    rw [loc1]
  have f1 : Framed a u2 := f0.extend (by
    have ok : Writable os.profile a.b (localPtr os.profile a.b 64) := by
      simpa using g.localWritable (d := 64) (n := 1) (by decide) (by decide) 0 (by decide)
    rw [mem0];exact byteFrame _ ok _)
  have wr0 : Stored (bytes s.mem) (bytes u2.mem) (localPtr os.profile a.b 64) 1 2 := by
    rw [mem0];exact (byteWrite _ _ _).stored
  have st1 := st0.store g wr0 (by decide) (by decide)
  have loc2 : s.sp+65 = localPtr os.profile a.b 65 := by rw [h.sp];exact localCell 65
  let u3 := inst408 u2
  have p3 : u3.pc = a.b.entry+412 := by
    change u2.pc+4 = _
    rw [p2,BitVec.add_assoc];rfl
  have r2 := at_inst408 (s := u2) e f1 h.live p2 al (f1.write e _ _ (by
    change writes os.profile a.b (s.sp+65) 1
    rw [loc2];exact localWrite g (by decide) (by decide)))
  have mem1 : u3.mem = u2.mem.write8 (localPtr os.profile a.b 65) (refValue a.b.q fit).flags := by
    change u2.mem.write8 (s.sp+65) ((reg s 10).setWidth 8) = _
    rw [loc2,w.selectedFin,refFlags]
  have f2 : Framed a u3 := f1.extend (by
    have ok : Writable os.profile a.b (localPtr os.profile a.b 65) := by
      simpa using g.localWritable (d := 65) (n := 1) (by decide) (by decide) 0 (by decide)
    rw [mem1];exact byteFrame _ ok _)
  have wr1 : Stored (bytes u2.mem) (bytes u3.mem) (localPtr os.profile a.b 65) 1 (refValue a.b.q fit).flags.toNat := by
    rw [mem1];exact (byteWrite _ _ _).stored
  have st2 := st1.store g wr1 (by decide) (by decide)
  have loc3 : reg s 20 = a.b.stream := w.stream
  let u4 := inst412 u3
  have p4 : u4.pc = a.b.entry+416 := by
    change u3.pc+4 = _
    rw [p3,BitVec.add_assoc];rfl
  have r3 := at_inst412 (s := u3) e f2 h.live p3 (f2.read e _ _ (by
    change reads os.profile a.b (reg s 20) 4
    rw [loc3];exact .inr (.inl (includes (by change 4 ≤ 352;decide)))))
  have loc4 : s.sp+66 = localPtr os.profile a.b 66 := by rw [h.sp];exact localCell 66
  let u5 := inst416 u4
  have p5 : u5.pc = a.b.entry+420 := by
    change u4.pc+4 = _
    rw [p4,BitVec.add_assoc];rfl
  have r4 := at_inst416 (s := u4) e f2 h.live p4 al (f2.write e _ _ (by
    change writes os.profile a.b (s.sp+66) 2
    rw [loc4];exact localWrite g (by decide) (by decide)))
  have mem2 : u5.mem = u3.mem.write16 (localPtr os.profile a.b 66) (a.b.q.generation.toBitVec.setWidth 16) := by
    have valid : a.b.stream.toNat+4 ≤ 2^64 :=
      subvalid g.slot (includes (by change 4 ≤ 352;decide))
    have eq := st2.generation g e.fields (fun _ ok => Quic.TPWrite.ARM64.read_word _ _ ok)
    rw [← readFour _ _ valid] at eq
    change u3.mem.write16 (s.sp+66) (((u3.mem.read32 (reg s 20)).setWidth 64).setWidth 16) = _
    rw [loc4,loc3,← eq]
    simp
  have parts2 := storeHalf u3.mem (d := 66) g (by decide) (a.b.q.generation.toBitVec.setWidth 16)
  have f3 : Framed a u5 := f2.extend (by rw [mem2];exact parts2.1)
  have wr2 : Stored (bytes u3.mem) (bytes u5.mem) (localPtr os.profile a.b 66) 2 (a.b.q.generation.toBitVec.setWidth 16).toNat := by
    rw [mem2]
    exact parts2.2
  have st3 := st2.store g wr2 (by decide) (by decide)
  have loc5 : reg s 22+24 = a.b.request+24 := by rw [w.request]
  let u6 := inst420 u5
  have p6 : u6.pc = a.b.entry+424 := by
    change u5.pc+4 = _
    rw [p5,BitVec.add_assoc];rfl
  have r5 := at_inst420 (s := u5) e f3 h.live p5 (f3.read e _ _ (by
    change reads os.profile a.b (reg s 22+24) 4
    rw [loc5];exact .inr (.inr (.inl (inside_offset g.args (d := 24) (w := 4) (by change 24+4 ≤ 64;decide) (by decide))))))
  have loc6 : s.sp+68 = localPtr os.profile a.b 68 := by rw [h.sp];exact localCell 68
  let u7 := inst424 u6
  have p7 : u7.pc = a.b.entry+428 := by
    change u6.pc+4 = _
    rw [p6,BitVec.add_assoc];rfl
  have f3' : Framed a u6 := by
    simp only [Framed,u6,inst420]
    exact f3
  have access6 : u6.mem.canWrite (u6.sp+68) 4 = true := by
    apply f3'.write e
    rw [show u6.sp = s.sp from rfl,loc6]
    exact localWrite g (by decide) (by decide)
  have r6 := at_inst424 (s := u6) e f3' h.live p6 al access6
  have mem3 : u7.mem = u5.mem.write32 (localPtr os.profile a.b 68) a.b.q.slot.toBitVec := by
    have valid : (a.b.request+24).toNat+4 ≤ 2^64 :=
      subvalid g.args (inside_offset g.args (d := 24) (by change 24+4 ≤ 64;decide) (by decide))
    have eq := st3.slot g e.fields (fun _ ok => Quic.TPWrite.ARM64.read_word _ _ ok)
    rw [← readFour _ _ valid] at eq
    change u5.mem.write32 (s.sp+68) (((u5.mem.read32 (reg s 22+24)).setWidth 64).setWidth 32) = _
    rw [loc6,loc5,← eq]
    simp
  have parts3 := storeFour u5.mem (d := 68) g (by decide) a.b.q.slot.toBitVec
  have f4 : Framed a u7 := f3.extend (by rw [mem3];exact parts3.1)
  have wr3 : Stored (bytes u5.mem) (bytes u7.mem) (localPtr os.profile a.b 68) 4 a.b.q.slot.toBitVec.toNat := by
    rw [mem3]
    exact parts3.2
  have st4 := st3.store g wr3 (by decide) (by decide)
  have route : Path engine os.profile a.b (refHeadLog os.profile a.b) s u7 := by
    change Path engine os.profile a.b [⟨a.b.entry+400,4,[]⟩] s u1 at r0
    change Path engine os.profile a.b [⟨a.b.entry+404,4,[(.write,s.sp+64,1)]⟩] u1 u2 at r1
    rw [loc1] at r1
    change Path engine os.profile a.b [⟨a.b.entry+408,4,[(.write,s.sp+65,1)]⟩] u2 u3 at r2
    rw [loc2] at r2
    change Path engine os.profile a.b [⟨a.b.entry+412,4,[(.read,reg s 20,4)]⟩] u3 u4 at r3
    rw [loc3] at r3
    change Path engine os.profile a.b [⟨a.b.entry+416,4,[(.write,s.sp+66,2)]⟩] u4 u5 at r4
    rw [loc4] at r4
    change Path engine os.profile a.b [⟨a.b.entry+420,4,[(.read,reg s 22+24,4)]⟩] u5 u6 at r5
    rw [loc5] at r5
    change Path engine os.profile a.b [⟨a.b.entry+424,4,[(.write,s.sp+68,4)]⟩] u6 u7 at r6
    rw [loc6] at r6
    exact r0.append (r1.append (r2.append (r3.append (r4.append (r5.append (r6))))))
  refine ⟨u7,route,⟨f4,h.live,p7,h.sp,h.ambient,st4.keep.bank⟩,st4,⟨bytes s.mem,?_⟩,
    w.request,w.packet,w.report,w.count,w.total⟩
  refine storeHeader (r := bytes u3.mem) (t := bytes u5.mem) (refValue a.b.q fit)
    (g.localValid (by decide) (by decide)) wr0 ?_ ?_ ?_
  · rw [show localPtr os.profile a.b 64 + 1 = localPtr os.profile a.b (64+1) from localPlus _ _ 64 1]
    exact wr1
  · rw [show localPtr os.profile a.b 64 + 2 = localPtr os.profile a.b (64+2) from localPlus _ _ 64 2]
    exact wr2
  · rw [show localPtr os.profile a.b 64 + 4 = localPtr os.profile a.b (64+4) from localPlus _ _ 64 4]
    exact wr3

end Quic.StreamFrame.ARM64
