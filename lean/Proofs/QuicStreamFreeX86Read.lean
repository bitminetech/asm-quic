import Proofs.QuicStreamFreeX86Obtain
import Proofs.QuicStreamFreeX86Fetch
import Proofs.QuicStreamFreeX86Bound
import Proofs.QuicStreamAdvanceX86Memory
import Proofs.QuicStreamFreeFence

namespace Quic.StreamFree.X86_64

open X86
open Quic.Baseline Quic.StreamFree.Registered
open Quic.StreamAdvance.X86_64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 3500000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : Cpu}

variable {m : Bytes} {i j : Nat} {v : Address}

structure ReadHead (a : Invocation os) (m : Bytes) (s : Cpu) (j : Nat) : Prop where
  control : Control a m s
  pc : s.rip = (buffers a).entry + BitVec.ofNat 64 186
  wanted : Wanted a s
  link : s.regs.rax = (BitVec.ofNat 64 j)

theorem read_head (e : Loaded load a) (c : Control a m s)
    (pc : s.rip = (buffers a).entry + BitVec.ofNat 64 173) (value : s.mem.readSize .q (outputCell (buffers a)) = (BitVec.ofNat 64 a.input.layout.index))
    (link : readLE m a.input.layout.root 8 = j) :
    ∃ t, Runs a ((compareLog (buffers a) a.input.layout).take 2) s t ∧ ReadHead a m t j := by
  have fit : a.input.layout.root + 8 ≤ (buffers a).extent := by
    have bound : a.input.layout.conn + 2520 ≤ (buffers a).extent := a.input.room.connection
    unfold Layout.root; omega
  have p45 : At a s 173 := c.atPC pc
  let u46 : Cpu := {s with regs := {s.regs with r13 := s.mem.readSize .q (s.regs.rsp+40)}, rip := s.rip+5}
  have r45 := site45 e p45
  have p46 : At a u46 178 := by
    refine ⟨?_,c.live,c.frame⟩
    change s.rip + 5 = _
    rw [p45.pc,BitVec.add_assoc]
    rfl
  let u47 : Cpu := {u46 with regs := {u46.regs with rax := u46.mem.readSize .q (u46.regs.r12+2184)}, rip := u46.rip+8}
  have base : u46.regs.r12 = ptr (buffers a) a.input.layout.conn := c.conn
  have field : u46.regs.r12 + 2184 = ptr (buffers a) a.input.layout.root := by
    rw [base]
    exact ptr_add _ _ 2184
  have r46 := site46 e p46
  have seen : u47.regs.rax = BitVec.ofNat 64 j := by
    change s.mem.readSize .q (u46.regs.r12 + 2184) = _
    rw [field,c.read e fit,link]
  have goal : Wanted a u47 := by
    change s.mem.readSize .q (s.regs.rsp+40) = _
    rw [c.sp]; exact value
  refine ⟨u47,?_,⟨c.frame,c.view,c.spill,c.live,c.ambient,c.sp,c.state,c.stream,c.conn⟩,?_,goal,seen⟩
  · have path := (r45.append r46)
    simp [observe,Ea.addr,Ea.offset,Regs.get,Size.bytes,c.sp,base,p45.pc,p46.pc] at path
    exact path
  · change u46.rip + 8 = _
    rw [p46.pc,BitVec.add_assoc]
    rfl

structure ReadNext (a : Invocation os) (m : Bytes) (s : Cpu) (i j : Nat) : Prop where
  control : Control a m s
  pc : s.rip = (buffers a).entry + BitVec.ofNat 64 254
  wanted : Wanted a s
  link : s.regs.rcx = (BitVec.ofNat 64 j)
  slot : s.regs.rax = (ptr (buffers a) (a.input.layout.slot i))

theorem read_next (e : Loaded load a) (c : Control a m s)
    (pc : s.rip = (buffers a).entry + BitVec.ofNat 64 241) (value : s.mem.readSize .q (outputCell (buffers a)) = (BitVec.ofNat 64 (a.input.layout.slot i)))
    (valid : i < a.input.layout.streams) (wanted : Wanted a s)
    (link : readLE m (a.input.layout.next i) 8 = j) :
    ∃ t, Runs a ((nextLog (buffers a) a.input.layout i).take 3) s t ∧ ReadNext a m t i j := by
  have fit : a.input.layout.next i + 8 ≤ (buffers a).extent := by
    have bound : a.input.layout.slot i + 352 ≤ (buffers a).extent := a.input.room.slot i valid
    unfold Layout.next; omega
  have p60 : At a s 241 := c.atPC pc
  let u61 : Cpu := {s with regs := {s.regs with rax := s.mem.readSize .q (s.regs.rsp+40)}, rip := s.rip+5}
  have r60 := site60 e p60
  have p61 : At a u61 246 := by
    refine ⟨?_,c.live,c.frame⟩
    change s.rip + 5 = _
    rw [p60.pc,BitVec.add_assoc]
    rfl
  let u62 : Cpu := {u61 with regs := {u61.regs with rax := u61.regs.r15 + u61.regs.rax}, rip := u61.rip+4}
  have r61 := site61 e p61
  have p62 : At a u62 250 := by
    refine ⟨?_,c.live,c.frame⟩
    change u61.rip + 4 = _
    rw [p61.pc,BitVec.add_assoc]
    rfl
  let u63 : Cpu := {u62 with regs := {u62.regs with rcx := u62.mem.readSize .q (u62.regs.rax+24)}, rip := u62.rip+4}
  have base : u62.regs.rax = ptr (buffers a) (a.input.layout.slot i) := by
    change s.regs.r15 + s.mem.readSize .q (s.regs.rsp+40) = _
    rw [c.state,c.sp]
    exact congrArg ((buffers a).state + ·) value
  have field : u62.regs.rax + 24 = ptr (buffers a) (a.input.layout.next i) := by
    rw [base]
    exact ptr_add _ _ 24
  have r62 := site62 e p62
  have seen : u63.regs.rcx = BitVec.ofNat 64 j := by
    change s.mem.readSize .q (u62.regs.rax + 24) = _
    rw [field,c.read e fit,link]
  have goal : Wanted a u63 := wanted
  refine ⟨u63,?_,⟨c.frame,c.view,c.spill,c.live,c.ambient,c.sp,c.state,c.stream,c.conn⟩,?_,goal,seen,base⟩
  · have path := ((r60.append r61).append r62)
    simp [observe,Ea.addr,Ea.offset,Regs.get,Size.bytes,c.sp,base,p60.pc,p61.pc,p62.pc] at path
    exact path
  · change u62.rip + 4 = _
    rw [p62.pc,BitVec.add_assoc]
    rfl

end Quic.StreamFree.X86_64
