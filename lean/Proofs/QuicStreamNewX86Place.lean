import Proofs.QuicStreamNewX86Locate
import Proofs.QuicStreamNewX86ConnIndexRun
import Proofs.QuicStreamNewX86StreamIndexRun

namespace Quic.StreamNew.X86_64

open X86
open Quic.Baseline Quic.StreamNew.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)
open Quic.StreamAdvance.X86_64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 3500000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : Cpu}

set_option maxHeartbeats 4500000
set_option maxRecDepth 48000
set_option linter.unusedSimpArgs false

variable {m : Bytes} {i : Nat}
variable {v : Address}

def connStageLog (p : Buffers) : List Event :=
  [⟨p.entry + 86, 5, [(.write, inputCell p, 8)]⟩]

theorem stage_conn (e : Loaded load a) (c : Control a m s)
    (pc : s.rip = (buffers a).entry + BitVec.ofNat 64 86)
    (x : s.regs.rax = v)
    (conn : s.regs.rbx = ptr (buffers a) a.input.layout.base.conn)
    (req : s.regs.rbp = (buffers a).offset)
    (slot : s.regs.r13 = ptr (buffers a) (a.input.layout.base.slot i)) :
    ∃ t, Runs a (connStageLog (buffers a)) s t ∧
      Staged a m t 91 v ∧
      t.regs.rbx = ptr (buffers a) a.input.layout.base.conn ∧
      t.regs.rbp = (buffers a).offset ∧
      t.regs.r13 = ptr (buffers a) (a.input.layout.base.slot i) := by
  have p0 := c.atPC (off := 86) pc
  have cell := inputCell_fit e
  have loc : s.regs.rsp + 32 = inputCell (buffers a) := congrArg (· + 32) c.sp
  have grant : inside ((buffers a).stackWrite os.profile) (s.regs.rsp + 32) 8 := loc.symm ▸ cell.write
  let u1 : Cpu := {s with mem := s.mem.writeSize .q (s.regs.rsp+32) s.regs.rax, rip := s.rip+5}
  have r0 := site23 e p0
  obtain ⟨f,mem⟩ := store_at e c.frame (t := u1) (w := s.regs.rax) (.inr grant) rfl
  rw [loc,x] at mem
  obtain ⟨view,spill,input⟩ := c.stage_mem e (t := u1) mem
  have p1 : At a u1 91 := by
    refine ⟨?_,c.live,f⟩
    change s.rip + 5 = _
    rw [p0.pc,BitVec.add_assoc]
    rfl
  refine ⟨u1,?_,⟨⟨f,view,spill,c.live,c.ambient,c.sp,c.state⟩,p1.pc,input⟩,conn,req,slot⟩
  simp [observe,Ea.addr,Ea.offset,Regs.get,Size.bytes] at r0; erw [p0.pc,loc] at r0
  exact r0

def indexStageLog (p : Buffers) : List Event :=
  [⟨p.entry + 214, 5, [(.write, inputCell p, 8)]⟩]

theorem stage_index (e : Loaded load a) (c : Control a m s)
    (pc : s.rip = (buffers a).entry + BitVec.ofNat 64 214)
    (x : s.regs.rax = v)
    (conn : s.regs.rbx = ptr (buffers a) a.input.layout.base.conn) :
    ∃ t, Runs a (indexStageLog (buffers a)) s t ∧
      Staged a m t 219 v ∧
      t.regs.rbx = ptr (buffers a) a.input.layout.base.conn := by
  have p0 := c.atPC (off := 214) pc
  have cell := inputCell_fit e
  have loc : s.regs.rsp + 32 = inputCell (buffers a) := congrArg (· + 32) c.sp
  have grant : inside ((buffers a).stackWrite os.profile) (s.regs.rsp + 32) 8 := loc.symm ▸ cell.write
  let u1 : Cpu := {s with mem := s.mem.writeSize .q (s.regs.rsp+32) s.regs.rax, rip := s.rip+5}
  have r0 := site50 e p0
  obtain ⟨f,mem⟩ := store_at e c.frame (t := u1) (w := s.regs.rax) (.inr grant) rfl
  rw [loc,x] at mem
  obtain ⟨view,spill,input⟩ := c.stage_mem e (t := u1) mem
  have p1 : At a u1 219 := by
    refine ⟨?_,c.live,f⟩
    change s.rip + 5 = _
    rw [p0.pc,BitVec.add_assoc]
    rfl
  refine ⟨u1,?_,⟨⟨f,view,spill,c.live,c.ambient,c.sp,c.state⟩,p1.pc,input⟩,conn⟩
  simp [observe,Ea.addr,Ea.offset,Regs.get,Size.bytes] at r0; erw [p0.pc,loc] at r0
  exact r0

end Quic.StreamNew.X86_64
