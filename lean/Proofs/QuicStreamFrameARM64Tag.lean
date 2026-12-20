import Proofs.QuicStreamFrameGateProtect
import Expected.QuicStreamFrameARM64GateImage
import Proofs.QuicStreamFrameARM64Writing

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

theorem writeTag (e : Loaded l a) (res : CheckedReader a fit s 0) (reach : reachesReader a.b.q fit) :
    ∃ t, Path engine os.profile a.b (tagLog os.profile a.b) s t ∧
      Writing a fit t 336 [tag a.b.q fit] := by
  have g := e.geometry
  have h := res.exitAt
  have fill := res.beginHeader reach
  have vals := fill.requestWords g e.fields (fun _ valid => Quic.TPWrite.ARM64.read_word _ _ valid)
  have slot : s.sp+56 = localPtr os.profile a.b 56 := by rw [h.sp];exact localCell 56
  have stack := g.localInside (off := 56) (n := 8) (by decide) (by decide)
  have arg := g.requestRead (d := 56) (by decide)
  have fin : s.mem.read64 (s.sp+56) = finWord (plan a.b.q fit).fin := by
    rw [slot,Quic.TPWrite.ARM64.read_word _ _ (subvalid g.stack stack)]
    exact fill.get g (by simp [stagedReader,sizeSlots,lengthSlots])
  have start : s.mem.read64 (reg s 22+56) = startWord a.b.q := by
    rw [res.request]
    erw [Quic.TPWrite.ARM64.read_word _ _ (subvalid g.args arg)]
    exact vals.start
  have cursor := cursorSlot g reach
  have hit : Writable os.profile a.b a.b.cursor :=
    .inr (.inl (by simpa using offset_in g.wire cursor (d := 0) (by decide)))
  have argRead : s.mem.canRead (reg s 22+56) 8 = true :=
    h.frame.read e _ _ (by rw [res.request];exact .inr (.inr (.inl arg)))
  have al : s.spAligned = true := by
    apply Quic.StreamAdvance.ARM64.spAligned_of_mod
    rw [h.sp];exact g.fp_aligned
  have spRead : s.mem.canRead (s.sp+56) 8 = true :=
    h.frame.read e _ _ (by rw [slot];exact .inr (.inr (.inr (.inr stack))))
  have p0 : s.pc = a.b.entry+312 := h.pc
  let u1 := inst312 s
  have r0 := at_inst312 (s := s) e h.frame h.live p0 argRead
  have p1 : u1.pc = a.b.entry+316 := by
    change s.pc+4 = _
    rw [p0,BitVec.add_assoc];rfl
  let u2 := inst316 u1
  have r1 := at_inst316 (s := u1) e h.frame h.live p1
  have p2 : u2.pc = a.b.entry+320 := by
    change u1.pc+4 = _
    rw [p1,BitVec.add_assoc];rfl
  let u3 := inst320 u2
  have r2 := at_inst320 (s := u2) e h.frame h.live p2 al spRead
  have p3 : u3.pc = a.b.entry+324 := by
    change u2.pc+4 = _
    rw [p2,BitVec.add_assoc];rfl
  let u4 := inst324 u3
  have r3 := at_inst324 (s := u3) e h.frame h.live p3
  have p4 : u4.pc = a.b.entry+328 := by
    change u3.pc+4 = _
    rw [p3,BitVec.add_assoc];rfl
  let u5 := inst328 u4
  have r4 := at_inst328 (s := u4) e h.frame h.live p4
  have p5 : u5.pc = a.b.entry+332 := by
    change u4.pc+4 = _
    rw [p4,BitVec.add_assoc];rfl
  have dest : reg u5 21 = a.b.cursor := by
    change reg s 21+s.mem.read64 (reg s 22+56) = _
    rw [start,res.output];rfl
  have value : (reg u5 9).setWidth 8 = (tag a.b.q fit).toBitVec := by
    change ((14 : Address) ||| s.mem.read64 (s.sp+56)).setWidth 8 = _
    rw [fin,tag]
    cases (plan a.b.q fit).fin <;> rfl
  have wireWrite : u5.mem.canWrite (reg u5 21) 1 = true :=
    h.frame.write e _ _ (by rw [dest];exact .inr (.inl cursor))
  let u6 := inst332 u5
  have r5 := at_inst332 (s := u5) e h.frame h.live p5 wireWrite
  have p6 : u6.pc = a.b.entry+336 := by
    change u5.pc+4 = _
    rw [p5,BitVec.add_assoc];rfl
  have store : u6.mem = s.mem.write8 a.b.cursor (tag a.b.q fit).toBitVec := by
    change s.mem.write8 (reg u5 21) ((reg u5 9).setWidth 8) = _
    rw [dest,value]
  have after : Framed a u6 := h.frame.extend (by rw [store];exact byteFrame _ hit _)
  have wrote : ByteWrite (bytes s.mem) (bytes u6.mem) a.b.cursor (tag a.b.q fit) := by
    rw [store];exact byteWrite _ _ _
  have filled := fill.append g (ys := [tag a.b.q fit]) (by
    change 1 ≤ overhead _ _;have := (overheadBound a.b.q fit).1;omega)
    (by simpa [StreamRead.address] using wrote.single)
  have path : Path engine os.profile a.b (tagLog os.profile a.b) s u6 := by
    change Path engine os.profile a.b [⟨a.b.entry+312,4,[(.read,reg s 22+56,8)]⟩] s u1 at r0
    change Path engine os.profile a.b [⟨a.b.entry+320,4,[(.read,s.sp+56,8)]⟩] u2 u3 at r2
    change Path engine os.profile a.b [⟨a.b.entry+332,4,[(.write,reg u5 21,1)]⟩] u5 u6 at r5
    rw [res.request] at r0
    rw [slot] at r2
    rw [dest] at r5
    exact r0.append (r1.append (r2.append (r3.append (r4.append r5))))
  refine ⟨u6,path,⟨after,h.live,p6,h.sp,h.ambient,filled.restore g⟩,filled,?_,
    res.stream,res.request,res.packet,res.report,res.count,res.total,fin⟩
  exact congrArg (fun v : Address => v+1) dest

end Quic.StreamFrame.ARM64
