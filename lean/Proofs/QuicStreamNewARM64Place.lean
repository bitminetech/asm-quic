import Proofs.QuicStreamNewARM64Locate
import Proofs.QuicStreamNewARM64ConnIndexRun
import Proofs.QuicStreamNewARM64StreamIndexRun

namespace Quic.StreamNew.ARM64

open Arm64
open Quic.Baseline Quic.StreamNew.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)
open Quic.StreamAdvance.ARM64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 3500000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : State}

set_option maxHeartbeats 4500000
set_option maxRecDepth 48000
set_option linter.unusedSimpArgs false

variable {m : Bytes} {i : Nat}
variable {v : Address}

def connStageLog (p : Buffers) : List Event :=
  [⟨p.entry + 96, 4, [(.write, inputCell p, 8)]⟩]

theorem stage_conn (e : Loaded load a) (c : Control a m s)
    (pc : s.pc = (buffers a).entry + BitVec.ofNat 64 96) (x : reg s 9 = v)
    (conn : reg s 19 = ptr (buffers a) a.input.layout.base.conn)
    (req : reg s 21 = (buffers a).offset)
    (slot : reg s 22 = ptr (buffers a) (a.input.layout.base.slot i)) :
    ∃ t, Runs a (connStageLog (buffers a)) s t ∧
      Staged a m t 100 v ∧
      reg t 19 = ptr (buffers a) a.input.layout.base.conn ∧
      reg t 21 = (buffers a).offset ∧
      reg t 22 = ptr (buffers a) (a.input.layout.base.slot i) := by
  have p0 := c.atPC (off := 96) pc
  have cell := inputCell_fit e
  have loc : s.sp + 96 = inputCell (buffers a) := congrArg (· + 96) c.sp
  have grant : inside ((buffers a).stackWrite os.profile) (s.sp + 96) 8 := loc.symm ▸ cell.write
  let u1 := opf90033e9 s
  have r0 := site24 e p0 (aligned_sp e c.sp) (c.frame.write e _ _ (.inr grant))
  obtain ⟨f,mem⟩ := store_at e c.frame (t := u1) (w := reg s 9) (.inr grant) rfl
  rw [loc,x] at mem
  obtain ⟨view,spill,input⟩ := c.stage_mem e (t := u1) mem
  have p1 : At a u1 100 := by
    refine ⟨?_,c.live,f⟩
    change s.pc + 4 = _
    rw [p0.pc,BitVec.add_assoc]
    rfl
  refine ⟨u1,?_,⟨⟨f,view,spill,c.live,c.vector,c.thread,c.fpsr,c.reserved,c.sp,c.state⟩,p1.pc,input⟩,conn,req,slot⟩
  simp only [observe,loc] at r0
  exact r0

def indexStageLog (p : Buffers) : List Event :=
  [⟨p.entry + 200, 4, [(.write, inputCell p, 8)]⟩]

theorem stage_index (e : Loaded load a) (c : Control a m s)
    (pc : s.pc = (buffers a).entry + BitVec.ofNat 64 200) (x : reg s 9 = v)
    (conn : reg s 19 = ptr (buffers a) a.input.layout.base.conn) :
    ∃ t, Runs a (indexStageLog (buffers a)) s t ∧
      Staged a m t 204 v ∧
      reg t 19 = ptr (buffers a) a.input.layout.base.conn := by
  have p0 := c.atPC (off := 200) pc
  have cell := inputCell_fit e
  have loc : s.sp + 96 = inputCell (buffers a) := congrArg (· + 96) c.sp
  have grant : inside ((buffers a).stackWrite os.profile) (s.sp + 96) 8 := loc.symm ▸ cell.write
  let u1 := opf90033e9 s
  have r0 := site50 e p0 (aligned_sp e c.sp) (c.frame.write e _ _ (.inr grant))
  obtain ⟨f,mem⟩ := store_at e c.frame (t := u1) (w := reg s 9) (.inr grant) rfl
  rw [loc,x] at mem
  obtain ⟨view,spill,input⟩ := c.stage_mem e (t := u1) mem
  have p1 : At a u1 204 := by
    refine ⟨?_,c.live,f⟩
    change s.pc + 4 = _
    rw [p0.pc,BitVec.add_assoc]
    rfl
  refine ⟨u1,?_,⟨⟨f,view,spill,c.live,c.vector,c.thread,c.fpsr,c.reserved,c.sp,c.state⟩,p1.pc,input⟩,conn⟩
  simp only [observe,loc] at r0
  exact r0

end Quic.StreamNew.ARM64
