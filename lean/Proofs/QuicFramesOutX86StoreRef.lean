import Proofs.QuicFramesOutX86CommitCursor
import Proofs.QuicFramesOutCryptoPlan

namespace Quic.FramesOut.X86_64
open X86
open Quic.Baseline Quic.FramesOut.Registered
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

variable {q : Quic.FramesOut.State}


open Quic.StreamFree.Registered (written)
variable {t : Cpu}

def storeRefLog (p : Profile) (b : Buffers) : List Event :=
  [⟨b.entry+988,9,[(.write,cell p b 112,8)]⟩,
   ⟨b.entry+997,5,[(.write,cell p b 120,8)]⟩]

theorem storeRefScope (e : Loaded l a) : Scoped os.profile a.b (storeRefLog os.profile a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 988)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.write,cell os.profile a.b 112,8)) (g.cellWrite (i := 112) (by cases os <;> decide)))) ?_
  refine Scoped.cons (g.observed (d := 997)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.write,cell os.profile a.b 120,8)) (g.cellWrite (i := 120) (by cases os <;> decide)))) ?_
  exact .empty

theorem storeRef (e : Loaded l a) (h : Active a s 988 n)
    (bank : Installed os.profile a.b m (bytes s.mem) (dataSlots a))
    {c : Address} (value : s.regs.rdx = c) :
    ∃ t, Path engine os.profile a.b (storeRefLog os.profile a.b) s t ∧
      Active a t 1002 n ∧ Installed os.profile a.b m (bytes t.mem) (refSlots a c) := by
  have g := e.geometry
  have wr0 := g.cellWrite (i := 112) (by cases os <;> decide)
  have loc0 : s.regs.rsp+112 = cell os.profile a.b 112 := by
    rw [h.sp];rfl
  have wr1 := g.cellWrite (i := 120) (by cases os <;> decide)
  have loc1 : s.regs.rsp+120 = cell os.profile a.b 120 := by
    rw [h.sp];rfl
  have p0 : s.rip = a.b.entry+988 := h.pc
  let u1 := inst988 s
  have r0 := at_inst988 (s := s) e h.frame h.live p0
  simp [observe,Ea.addr,Ea.offset,Regs.get] at r0
  change Path engine os.profile a.b [⟨s.rip,9,[(.write,s.regs.rsp+112,8)]⟩] s u1 at r0
  rw [p0,loc0] at r0
  obtain ⟨fr0,mem0⟩ := store_at e h.frame (t := u1) (w := (1 : Address)) wr0
    (by rw [← loc0] <;> rfl)
  have bank0 := bank.push (i := 112) (w := (1 : Address)) g
    (by cases os <;> decide) (by decide) (by simp [dataSlots,saved]) mem0
  have p1 : u1.rip = a.b.entry+997 := by
    change s.rip+9 = _
    rw [p0,BitVec.add_assoc];rfl
  let u2 := inst997 u1
  have r1 := at_inst997 (s := u1) e fr0 h.live p1
  simp [observe,Ea.addr,Ea.offset,Regs.get] at r1
  change Path engine os.profile a.b [⟨u1.rip,5,[(.write,s.regs.rsp+120,8)]⟩] u1 u2 at r1
  rw [p1,loc1] at r1
  obtain ⟨fr1,mem1⟩ := store_at e fr0 (t := u2) (w := c) wr1
    (by rw [← loc1,← value] <;> rfl)
  have bank1 := bank0.push (i := 120) (w := c) g
    (by cases os <;> decide) (by decide) (by simp [dataSlots,saved]) mem1
  have p2 : u2.rip = a.b.entry+1002 := by
    change u1.rip+5 = _
    rw [p1,BitVec.add_assoc];rfl
  exact ⟨u2,r0.append r1,⟨fr1,p2,h.sp,h.arena,h.sprec,h.space,h.connection,h.cursor,h.limit,h.live,h.direction,h.ambient⟩,bank1⟩

end Quic.FramesOut.X86_64
