import Proofs.QuicPacketBuildX86RetrySites
import Proofs.QuicPacketBuildRetry

namespace Quic.PacketBuild.X86_64
open X86
open Quic.Baseline Quic.PacketBuild.Registered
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
variable {m : Bytes}

open Quic.StreamFree.Registered (wordAt)
open Quic.TPWrite.X86_64 (read_word)
variable {n : Nat}

open Quic.StreamFrame.Registered (ByteWrite)

structure Positioned (a : Invocation os) (s : Cpu) (pc : Nat) : Prop where
  active : Active a s pc a.b.cursor
  placed : Prefix os.profile a.b (bytes a.initial.mem) (bytes s.mem) ((8,longCursor a.b) :: kept a)
    (longBytes a.b (bytes a.initial.mem))
  dst : s.regs.rax = longCursor a.b

def initialLog (b : Buffers) : List Event :=
  [⟨b.entry+198,4,[]⟩,
   ⟨b.entry+202,6,[]⟩]

theorem initialScope (e : Loaded l a) : Scoped os.profile a.b (initialLog a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 198)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 202)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

theorem initialBranch (e : Loaded l a) (c : LongHead a s) :
    ∃ t, Path engine os.profile a.b (initialLog a.b) s t ∧
      Positioned a t (if a.b.space = 0 then 208 else 363) := by
  have h := c.active
  have g := e.geometry
  let v := inst198 s
  have r0 := at_inst198 e h.frame h.live h.pc
  have p1 : v.rip = a.b.entry+202 := by
    change s.rip+4 = _
    rw [h.pc,BitVec.add_assoc];rfl
  have r1 := at_inst202 (s := v) e h.frame h.live p1
  have path : Path engine os.profile a.b (initialLog a.b) s (inst202 v) := by
    simpa [observe,p1,h.pc,initialLog] using r0.append r1
  have flag : Cc.ne.eval v.flags = !decide (BitVec.ofNat 64 a.b.space = 0) := by
    change (!Cc.e.eval (Flags.sub .q s.regs.rbp 0 s.flags)) = _
    rw [h.space,cmpEq]
  rw [inst202,flag] at path
  by_cases init : a.b.space = 0
  · have target : v.rip+6 = a.b.entry+208 := by rw [p1,BitVec.add_assoc];rfl
    simp only [g.spaceZero.mpr init,decide_true,Bool.not_true,if_false] at path
    erw [target] at path
    rw [if_pos init]
    exact ⟨_,path,⟨h.frame,rfl,h.sp,h.arena,h.packet,h.space,h.connection,h.cursor,h.output,h.live,h.direction,h.ambient⟩,c.placed,c.dst⟩
  · have target : v.rip+6+155 = a.b.entry+363 := by rw [p1];simp only [BitVec.add_assoc];rfl
    have canon : canonical (a.b.entry+363) = true :=
      (e.executable _ (g.site (d := 363) (by rw [size os];decide))).2
    simp only [decide_eq_false (mt g.spaceZero.mp init),Bool.not_false,if_true] at path
    erw [target,Cpu.setRipChecked,if_pos canon] at path
    rw [if_neg init]
    exact ⟨_,path,⟨h.frame,rfl,h.sp,h.arena,h.packet,h.space,h.connection,h.cursor,h.output,h.live,h.direction,h.ambient⟩,c.placed,c.dst⟩

end Quic.PacketBuild.X86_64
