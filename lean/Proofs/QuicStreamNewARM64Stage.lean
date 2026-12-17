import Proofs.QuicStreamNewARM64Table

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

def strideLog (p : Buffers) : List Event :=
  [⟨p.entry + 56, 4, [(.write, inputCell p, 8)]⟩]

variable {m : Bytes} {i j : Nat} {v : Address}

structure Staged (a : Invocation os) (m : Bytes) (s : State) (d : Nat) (v : Address) : Prop where
  control : Control a m s
  pc : s.pc = (buffers a).entry + BitVec.ofNat 64 d
  arg : wordAt (bytes s.mem) (inputCell (buffers a)) = v

theorem Control.stage_mem (e : Loaded load a) (c : Control a m s)
    (mem : bytes t.mem = written (bytes s.mem) (inputCell (buffers a)) v) :
    View (buffers a) (bytes t.mem) m ∧
      Spill (saveBase (buffers a)) (saved a) (bytes t.mem) ∧
      wordAt (bytes t.mem) (inputCell (buffers a)) = v := by
  rw [mem]
  exact ⟨c.view.stack e.geometry (inputCell_fit e).read _,inputCell_store e c.spill _,wordWritten _ _ _⟩

theorem stage_stride (e : Loaded load a) (c : Control a m s)
    (pc : s.pc = (buffers a).entry + BitVec.ofNat 64 56) (x : reg s 9 = 352#64)
    (req : reg s 21 = (buffers a).offset)
    (base : reg s 22 = ptr (buffers a) a.input.layout.base.table)
    (a0 : reg s 0 = ptr (buffers a) a.input.layout.base.table)
    (a1 : reg s 1 = (buffers a).state + 936) :
    ∃ t, Runs a (strideLog (buffers a)) s t ∧
      Staged a m t 60 352#64 ∧
      reg t 21 = (buffers a).offset ∧
      reg t 22 = ptr (buffers a) a.input.layout.base.table ∧
      reg t 0 = ptr (buffers a) a.input.layout.base.table ∧
      reg t 1 = (buffers a).state + 936 := by
  have p0 := c.atPC (off := 56) pc
  have cell := inputCell_fit e
  have loc : s.sp + 96 = inputCell (buffers a) := congrArg (· + 96) c.sp
  have grant : inside ((buffers a).stackWrite os.profile) (s.sp + 96) 8 := loc.symm ▸ cell.write
  let u1 := opf90033e9 s
  have r0 := site14 e p0 (aligned_sp e c.sp) (c.frame.write e _ _ (.inr grant))
  obtain ⟨f,mem⟩ := store_at e c.frame (t := u1) (w := reg s 9) (.inr grant) rfl
  rw [loc,x] at mem
  obtain ⟨view,spill,input⟩ := c.stage_mem e (t := u1) mem
  have p1 : At a u1 60 := by
    refine ⟨?_,c.live,f⟩
    change s.pc + 4 = _
    rw [p0.pc,BitVec.add_assoc]
    rfl
  refine ⟨u1,?_,⟨⟨f,view,spill,c.live,c.vector,c.thread,c.fpsr,c.reserved,c.sp,c.state⟩,p1.pc,input⟩,req,base,a0,a1⟩
  simp only [observe,loc] at r0
  exact r0

end Quic.StreamNew.ARM64
