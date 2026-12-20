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

private theorem truncGeneration (x y : Val) :
    Value.trunc .w (Value.writeView .d x y) = ((y.setWidth 32).setWidth 16).setWidth 64 := by
  simp [Value.trunc,Value.writeView,Size.mask]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_and,BitVec.toNat_setWidth,
    show (4294967295#64).toNat = 2^32-1 from rfl,show (65535#64).toNat = 2^16-1 from rfl,
    Nat.and_two_pow_sub_one_eq_mod]
  omega

private theorem truncSlot (x y : Val) :
    Value.trunc .d (Value.writeView .d x y) = (y.setWidth 32).setWidth 64 := by
  simp [Value.trunc,Value.writeView,Size.mask]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_and,BitVec.toNat_setWidth,
    show (4294967295#64).toNat = 2^32-1 from rfl,show (65535#64).toNat = 2^16-1 from rfl,
    Nat.and_two_pow_sub_one_eq_mod]
  omega

theorem writeRefHead (e : Loaded l a) (w : HeaderReady a fit s) :
    ∃ t, Path engine os.profile a.b (refHeadLog os.profile a.b) s t ∧ RefHead a fit t := by
  have h := w.exitAt
  have g := e.geometry
  have f0 := h.frame
  have st0 := w.staging e
  have p0 : s.rip = a.b.entry+398 := h.pc
  have loc0 : s.regs.rsp+64 = localPtr os.profile a.b 64 := by rw [h.sp];exact localCell 64
  let u1 := inst398 s
  have p1 : u1.rip = a.b.entry+403 := by
    change s.rip+5 = _
    rw [p0,BitVec.add_assoc];rfl
  have r0 := at_inst398 (s := s) e f0 h.live p0
  have mem0 : u1.mem = s.mem.write (localPtr os.profile a.b 64) 2 := by
    change s.mem.write (s.regs.rsp+64) 2 = _
    rw [loc0]
  have f1 : Framed a u1 := f0.extend (by
    have ok : Writable os.profile a.b (localPtr os.profile a.b 64) := by
      simpa using g.localWritable (d := 64) (n := 1) (by decide) (by decide) 0 (by decide)
    rw [mem0];exact byteFrame _ ok _)
  have wr0 : Stored (bytes s.mem) (bytes u1.mem) (localPtr os.profile a.b 64) 1 2 := by
    rw [mem0];exact (byteWrite _ _ _).stored
  have st1 := st0.store g wr0 (by decide) (by decide)
  have loc1 : s.regs.rsp+56 = localPtr os.profile a.b 56 := by rw [h.sp];exact localCell 56
  let u2 := inst403 u1
  have p2 : u2.rip = a.b.entry+407 := by
    change u1.rip+4 = _
    rw [p1,BitVec.add_assoc];rfl
  have r1 := at_inst403 (s := u1) e f1 h.live p1
  have loc2 : s.regs.rsp+65 = localPtr os.profile a.b 65 := by rw [h.sp];exact localCell 65
  let u3 := inst407 u2
  have p3 : u3.rip = a.b.entry+411 := by
    change u2.rip+4 = _
    rw [p2,BitVec.add_assoc];rfl
  have r2 := at_inst407 (s := u2) e f1 h.live p2
  have mem1 : u3.mem = u1.mem.write (localPtr os.profile a.b 65) (refValue a.b.q fit).flags := by
    have fin := st1.keep.fin
    rw [← refFlags,← fin,lowOne,byteAtAddress]
    change u1.mem.write (s.regs.rsp+65)
      ((Value.trunc .b (Value.writeView .b u1.regs.rax (u1.mem.readSize .b (s.regs.rsp+56)))).setWidth 8) = _
    rw [loadLow,loc1,loc2]
  have f2 : Framed a u3 := f1.extend (by
    have ok : Writable os.profile a.b (localPtr os.profile a.b 65) := by
      simpa using g.localWritable (d := 65) (n := 1) (by decide) (by decide) 0 (by decide)
    rw [mem1];exact byteFrame _ ok _)
  have wr1 : Stored (bytes u1.mem) (bytes u3.mem) (localPtr os.profile a.b 65) 1 (refValue a.b.q fit).flags.toNat := by
    rw [mem1];exact (byteWrite _ _ _).stored
  have st2 := st1.store g wr1 (by decide) (by decide)
  have loc3 : s.regs.rbp = a.b.stream := w.stream
  let u4 := inst411 u3
  have p4 : u4.rip = a.b.entry+414 := by
    change u3.rip+3 = _
    rw [p3,BitVec.add_assoc];rfl
  have r3 := at_inst411 (s := u3) e f2 h.live p3
  have loc4 : s.regs.rsp+66 = localPtr os.profile a.b 66 := by rw [h.sp];exact localCell 66
  let u5 := inst414 u4
  have p5 : u5.rip = a.b.entry+419 := by
    change u4.rip+5 = _
    rw [p4,BitVec.add_assoc];rfl
  have r4 := at_inst414 (s := u4) e f2 h.live p4
  have mem2 : u5.mem = u3.mem.writeSize .w (localPtr os.profile a.b 66) ((a.b.q.generation.toBitVec.setWidth 16).setWidth 64) := by
    have valid : a.b.stream.toNat+4 ≤ 2^64 :=
      subvalid g.slot (includes (by change 4 ≤ 352;decide))
    have eq := st2.generation g e.fields (fun _ ok => Quic.TPWrite.X86_64.read_word _ _ ok)
    rw [← readFour _ _ valid] at eq
    change u3.mem.writeSize .w (s.regs.rsp+66) (Value.trunc .w (Value.writeView .d u3.regs.rdx (u3.mem.readSize .d (s.regs.rbp)))) = _
    rw [loc4,loc3,← eq]
    rw [truncGeneration]
  have parts2 := storeSmall u3.mem (d := 66) (n := 2) g (by decide) (by decide) (by decide) ((a.b.q.generation.toBitVec.setWidth 16).setWidth 64)
    (by simp only [BitVec.toNat_setWidth];have := (a.b.q.generation.toBitVec.setWidth 16).isLt;omega)
  have f3 : Framed a u5 := f2.extend (by rw [mem2];exact parts2.1)
  have wr2 : Stored (bytes u3.mem) (bytes u5.mem) (localPtr os.profile a.b 66) 2 (a.b.q.generation.toBitVec.setWidth 16).toNat := by
    rw [mem2]
    apply parts2.2.changeValue;rw [BitVec.toNat_setWidth,Nat.mod_eq_of_lt (by have := (a.b.q.generation.toBitVec.setWidth 16).isLt;omega)]
  have st3 := st2.store g wr2 (by decide) (by decide)
  have loc5 : s.regs.r13+24 = a.b.request+24 := by rw [w.request]
  let u6 := inst419 u5
  have p6 : u6.rip = a.b.entry+423 := by
    change u5.rip+4 = _
    rw [p5,BitVec.add_assoc];rfl
  have r5 := at_inst419 (s := u5) e f3 h.live p5
  have loc6 : s.regs.rsp+68 = localPtr os.profile a.b 68 := by rw [h.sp];exact localCell 68
  let u7 := inst423 u6
  have p7 : u7.rip = a.b.entry+427 := by
    change u6.rip+4 = _
    rw [p6,BitVec.add_assoc];rfl
  have r6 := at_inst423 (s := u6) e f3 h.live p6
  have mem3 : u7.mem = u5.mem.writeSize .d (localPtr os.profile a.b 68) (a.b.q.slot.toBitVec.setWidth 64) := by
    have valid : (a.b.request+24).toNat+4 ≤ 2^64 :=
      subvalid g.args (inside_offset g.args (d := 24) (by change 24+4 ≤ 64;decide) (by decide))
    have eq := st3.slot g e.fields (fun _ ok => Quic.TPWrite.X86_64.read_word _ _ ok)
    rw [← readFour _ _ valid] at eq
    change u5.mem.writeSize .d (s.regs.rsp+68) (Value.trunc .d (Value.writeView .d u5.regs.rax (u5.mem.readSize .d (s.regs.r13+24)))) = _
    rw [loc6,loc5,← eq]
    rw [truncSlot]
  have parts3 := storeSmall u5.mem (d := 68) (n := 4) g (by decide) (by decide) (by decide) (a.b.q.slot.toBitVec.setWidth 64)
    (by simp only [BitVec.toNat_setWidth];have := a.b.q.slot.toBitVec.isLt;omega)
  have f4 : Framed a u7 := f3.extend (by rw [mem3];exact parts3.1)
  have wr3 : Stored (bytes u5.mem) (bytes u7.mem) (localPtr os.profile a.b 68) 4 a.b.q.slot.toBitVec.toNat := by
    rw [mem3]
    apply parts3.2.changeValue;rw [BitVec.toNat_setWidth,Nat.mod_eq_of_lt (by have := a.b.q.slot.toBitVec.isLt;omega)]
  have st4 := st3.store g wr3 (by decide) (by decide)
  have route : Path engine os.profile a.b (refHeadLog os.profile a.b) s u7 := by
    simp [observe,Ea.addr,Ea.offset,Regs.get,p0] at r0
    change Path engine os.profile a.b [⟨a.b.entry+398,5,[(.write,s.regs.rsp+64,1)]⟩] s u1 at r0
    rw [loc0] at r0
    simp [observe,Ea.addr,Ea.offset,Regs.get,p1] at r1
    change Path engine os.profile a.b [⟨a.b.entry+403,4,[(.read,s.regs.rsp+56,1)]⟩] u1 u2 at r1
    rw [loc1] at r1
    simp [observe,Ea.addr,Ea.offset,Regs.get,p2] at r2
    change Path engine os.profile a.b [⟨a.b.entry+407,4,[(.write,s.regs.rsp+65,1)]⟩] u2 u3 at r2
    rw [loc2] at r2
    simp [observe,Ea.addr,Ea.offset,Regs.get,p3] at r3
    change Path engine os.profile a.b [⟨a.b.entry+411,3,[(.read,s.regs.rbp,4)]⟩] u3 u4 at r3
    rw [loc3] at r3
    simp [observe,Ea.addr,Ea.offset,Regs.get,p4] at r4
    change Path engine os.profile a.b [⟨a.b.entry+414,5,[(.write,s.regs.rsp+66,2)]⟩] u4 u5 at r4
    rw [loc4] at r4
    simp [observe,Ea.addr,Ea.offset,Regs.get,p5] at r5
    change Path engine os.profile a.b [⟨a.b.entry+419,4,[(.read,s.regs.r13+24,4)]⟩] u5 u6 at r5
    rw [loc5] at r5
    simp [observe,Ea.addr,Ea.offset,Regs.get,p6] at r6
    change Path engine os.profile a.b [⟨a.b.entry+423,4,[(.write,s.regs.rsp+68,4)]⟩] u6 u7 at r6
    rw [loc6] at r6
    exact r0.append (r1.append (r2.append (r3.append (r4.append (r5.append (r6))))))
  refine ⟨u7,route,⟨f4,h.live,p7,h.sp,h.ambient,st4.keep.bank⟩,st4,⟨bytes s.mem,?_⟩,
    w.request,w.packet,w.report,w.direction⟩
  refine storeHeader (r := bytes u3.mem) (t := bytes u5.mem) (refValue a.b.q fit)
    (g.localValid (by decide) (by decide)) wr0 ?_ ?_ ?_
  · rw [show localPtr os.profile a.b 64 + 1 = localPtr os.profile a.b (64+1) from localPlus _ _ 64 1]
    exact wr1
  · rw [show localPtr os.profile a.b 64 + 2 = localPtr os.profile a.b (64+2) from localPlus _ _ 64 2]
    exact wr2
  · rw [show localPtr os.profile a.b 64 + 4 = localPtr os.profile a.b (64+4) from localPlus _ _ 64 4]
    exact wr3

end Quic.StreamFrame.X86_64
