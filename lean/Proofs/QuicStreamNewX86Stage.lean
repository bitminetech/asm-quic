import Proofs.QuicStreamNewX86Table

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

def strideLog (p : Buffers) : List Event :=
  [⟨p.entry + 40, 9, [(.write, inputCell p, 8)]⟩]

variable {m : Bytes} {i j : Nat} {v : Address}

structure Staged (a : Invocation os) (m : Bytes) (s : Cpu) (d : Nat) (v : Address) : Prop where
  control : Control a m s
  pc : s.rip = (buffers a).entry + BitVec.ofNat 64 d
  arg : wordAt (bytes s.mem) (inputCell (buffers a)) = v

theorem Control.stage_mem (e : Loaded load a) (c : Control a m s)
    (mem : bytes t.mem = written (bytes s.mem) (inputCell (buffers a)) v) :
    View (buffers a) (bytes t.mem) m ∧
      Spill (saveBase (buffers a)) (saved a) (bytes t.mem) ∧
      wordAt (bytes t.mem) (inputCell (buffers a)) = v := by
  rw [mem]
  exact ⟨c.view.stack e.geometry (inputCell_fit e).read _,inputCell_store e c.spill _,wordWritten _ _ _⟩

theorem stage_stride (e : Loaded load a) (c : Control a m s)
    (pc : s.rip = (buffers a).entry + BitVec.ofNat 64 40)
    (req : s.regs.rbp = (buffers a).offset)
    (base : s.regs.r13 = ptr (buffers a) a.input.layout.base.table)
    (a0 : s.regs.rdi = ptr (buffers a) a.input.layout.base.table)
    (a1 : s.regs.rsi = (buffers a).state + 936)
    (conn : s.regs.rbx = BitVec.ofNat 64 a.input.layout.base.conn) :
    ∃ t, Runs a (strideLog (buffers a)) s t ∧
      Staged a m t 49 352#64 ∧
      t.regs.rbp = (buffers a).offset ∧
      t.regs.r13 = ptr (buffers a) a.input.layout.base.table ∧
      t.regs.rdi = ptr (buffers a) a.input.layout.base.table ∧
      t.regs.rsi = (buffers a).state + 936 ∧
      t.regs.rbx = BitVec.ofNat 64 a.input.layout.base.conn := by
  have p0 := c.atPC (off := 40) pc
  have cell := inputCell_fit e
  have loc : s.regs.rsp + 32 = inputCell (buffers a) := congrArg (· + 32) c.sp
  have grant : inside ((buffers a).stackWrite os.profile) (s.regs.rsp + 32) 8 := loc.symm ▸ cell.write
  let u1 : Cpu := {s with mem := s.mem.writeSize .q (s.regs.rsp+32) 352, rip := s.rip+9}
  have r0 := site13 e p0
  obtain ⟨f,mem⟩ := store_at e c.frame (t := u1) (w := 352#64) (.inr grant) rfl
  rw [loc] at mem
  obtain ⟨view,spill,input⟩ := c.stage_mem e (t := u1) mem
  have p1 : At a u1 49 := by
    refine ⟨?_,c.live,f⟩
    change s.rip + 9 = _
    rw [p0.pc,BitVec.add_assoc]
    rfl
  refine ⟨u1,?_,⟨⟨f,view,spill,c.live,c.ambient,c.sp,c.state⟩,p1.pc,input⟩,req,base,a0,a1,conn⟩
  simp [observe,Ea.addr,Ea.offset,Regs.get,Size.bytes] at r0; erw [p0.pc,loc] at r0
  exact r0

end Quic.StreamNew.X86_64
