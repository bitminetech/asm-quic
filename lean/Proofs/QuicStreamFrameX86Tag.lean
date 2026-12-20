import Proofs.QuicStreamFrameGateProtect
import Expected.QuicStreamFrameX86GateImage
import Proofs.QuicStreamFrameX86Writing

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

private theorem lowByte (m : Mem) (v : Address) :
    (m.readSize .d v).setWidth 8 = (m.readSize .q v).setWidth 8 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp [Mem.readSize,Mem.readN,Size.bytes,hi]

private theorem combined (u v : Val) :
    (Value.trunc .b (Value.writeView .d u
      (Value.trunc .d (Value.writeView .d u v) ||| 14))).setWidth 8 =
      (v.setWidth 8 ||| 14) := by
  have mask (v : BitVec 8) : v &&& 255#8 = v := BitVec.and_allOnes
  simp [mask,Value.writeView,Value.trunc,Size.mask,BitVec.setWidth_and,BitVec.setWidth_or]

theorem writeTag (e : Loaded l a) (res : CheckedReader a fit s 0) (reach : reachesReader a.b.q fit) :
    ∃ t, Path engine os.profile a.b (tagLog os.profile a.b) s t ∧
      Writing a fit t 361 [tag a.b.q fit] := by
  have g := e.geometry
  have h := res.exitAt
  have fill := res.beginHeader reach
  have vals := fill.requestWords g e.fields (fun _ valid => Quic.TPWrite.X86_64.read_word _ _ valid)
  have slot : s.regs.rsp+56 = localPtr os.profile a.b 56 := by rw [h.sp];exact localCell 56
  have stack := g.localInside (off := 56) (n := 8) (by decide) (by decide)
  have arg := g.requestRead (d := 56) (by decide)
  have fin : s.mem.readSize .q (s.regs.rsp+56) = finWord (plan a.b.q fit).fin := by
    rw [slot,Quic.TPWrite.X86_64.read_word _ _ (subvalid g.stack stack)]
    exact fill.get g (by simp [stagedReader,sizeSlots,lengthSlots])
  have start : s.mem.readSize .q (s.regs.r13+56) = startWord a.b.q := by
    rw [res.request]
    erw [Quic.TPWrite.X86_64.read_word _ _ (subvalid g.args arg)]
    exact vals.start
  have cursor := cursorSlot g reach
  have hit : Writable os.profile a.b a.b.cursor :=
    .inr (.inl (by simpa using offset_in g.wire cursor (d := 0) (by decide)))
  have p0 : s.rip = a.b.entry+342 := h.pc
  let u1 := inst342 s
  have r0 := at_inst342 (s := s) e h.frame h.live p0
  have p1 : u1.rip = a.b.entry+346 := by
    change s.rip+4 = _
    rw [p0,BitVec.add_assoc];rfl
  let u2 := inst346 u1
  have r1 := at_inst346 (s := u1) e h.frame h.live p1
  have p2 : u2.rip = a.b.entry+349 := by
    change u1.rip+3 = _
    rw [p1,BitVec.add_assoc];rfl
  let u3 := inst349 u2
  have r2 := at_inst349 (s := u2) e h.frame h.live p2
  have p3 : u3.rip = a.b.entry+353 := by
    change u2.rip+4 = _
    rw [p2,BitVec.add_assoc];rfl
  let u4 := inst353 u3
  have r3 := at_inst353 (s := u3) e h.frame h.live p3
  have p4 : u4.rip = a.b.entry+356 := by
    change u3.rip+3 = _
    rw [p3,BitVec.add_assoc];rfl
  have dest : u4.regs.rdi = a.b.cursor := by
    change s.mem.readSize .q (s.regs.r13+56)+s.regs.r12 = _
    rw [start,res.output,BitVec.add_comm];rfl
  have value : (Value.trunc .b u4.regs.rax).setWidth 8 = (tag a.b.q fit).toBitVec := by
    change (Value.trunc .b (Value.writeView .d s.regs.rax
      (Value.trunc .d (Value.writeView .d s.regs.rax (s.mem.readSize .d (s.regs.rsp+56))) ||| 14))).setWidth 8 = _
    rw [combined,lowByte,fin,tag]
    cases (plan a.b.q fit).fin <;> rfl
  let u5 := inst356 u4
  have r4 := at_inst356 (s := u4) e h.frame h.live p4
  have p5 : u5.rip = a.b.entry+358 := by
    change u4.rip+2 = _
    rw [p4,BitVec.add_assoc];rfl
  have store : u5.mem = s.mem.write a.b.cursor (tag a.b.q fit).toBitVec := by
    change s.mem.write u4.regs.rdi ((Value.trunc .b u4.regs.rax).setWidth 8) = _
    rw [dest,value]
  have after : Framed a u5 := h.frame.extend (by rw [store];exact byteFrame _ hit _)
  let u6 := inst358 u5
  have r5 := at_inst358 (s := u5) e after h.live p5
  have p6 : u6.rip = a.b.entry+361 := by
    change u5.rip+3 = _
    rw [p5,BitVec.add_assoc];rfl
  have wrote : ByteWrite (bytes s.mem) (bytes u6.mem) a.b.cursor (tag a.b.q fit) := by
    change ByteWrite _ (bytes u5.mem) _ _
    rw [store];exact byteWrite _ _ _
  have filled := fill.append g (ys := [tag a.b.q fit]) (by
    change 1 ≤ overhead _ _;have := (overheadBound a.b.q fit).1;omega)
    (by simpa [StreamRead.address] using wrote.single)
  have path : Path engine os.profile a.b (tagLog os.profile a.b) s u6 := by
    have req : u2.regs.r13 = a.b.request := res.request
    rw [tagLog,← slot]
    simpa [observe,Ea.addr,Ea.offset,Regs.get,p0,p1,p2,p3,p4,p5,req,dest] using
      r0.append (r1.append (r2.append (r3.append (r4.append r5))))
  refine ⟨u6,path,⟨after,h.live,p6,h.sp,h.ambient,filled.restore g⟩,filled,?_,
    res.stream,res.request,res.packet,res.report,res.direction⟩
  exact congrArg (fun v : Address => v+1) dest

end Quic.StreamFrame.X86_64
