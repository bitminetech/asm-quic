import Proofs.QuicFramesOutARM64CommitCursor
import Proofs.QuicFramesOutCryptoPlan

namespace Quic.FramesOut.ARM64
open Quic.Baseline Quic.FramesOut.Registered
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
variable {m : Bytes}

open Quic.StreamFree.Registered (wordAt)
open Quic.TPWrite.ARM64 (read_word)
open Arm64 (ConditionHolds AddWithCarry64)
variable {n : Nat}

variable {q : Quic.FramesOut.State}


open Quic.StreamFree.Registered (written)
variable {t : Arm64.State}

def storeRefLog (p : Profile) (b : Buffers) : List Event :=
  [⟨b.entry+928,4,[(.write,cell p b 80,16)]⟩]

theorem storeRefScope (e : Loaded l a) : Scoped os.profile a.b (storeRefLog os.profile a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 928)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.write,cell os.profile a.b 80,16)) (.inr (.inr (.inr (.inr (g.frameWord (off := 80) (w := 16) (by cases os <;> decide) (by decide)))))))) ?_
  exact .empty

theorem storeRef (e : Loaded l a) (h : Active a s 928 n)
    (bank : Installed os.profile a.b m (bytes s.mem) (dataSlots a))
    {c : Address} (one : reg s 0 = 1) (value : reg s 4 = c) :
    ∃ t, Path engine os.profile a.b (storeRefLog os.profile a.b) s t ∧
      Active a t 932 n ∧ Installed os.profile a.b m (bytes t.mem) (refSlots a c) := by
  have g := e.geometry
  have wr0 := g.cellWrite (i := 80) (by cases os <;> decide)
  have loc0 : s.sp+80 = cell os.profile a.b 80 := by
    rw [h.sp];rfl
  have wr1 := g.cellWrite (i := 88) (by cases os <;> decide)
  have loc1 : s.sp+88 = cell os.profile a.b 88 := by
    rw [h.sp];rfl
  have al : s.spAligned = true := by
    apply Quic.StreamAdvance.ARM64.spAligned_of_mod
    rw [h.sp];exact g.fp_aligned
  let mid := {s with mem := s.mem.write64 (s.sp+80) (reg s 0)}
  have p0 : s.pc = a.b.entry+928 := h.pc
  let u1 := inst928 s
  have r0 := at_inst928 (s := s) e h.frame h.live p0 al (h.frame.write e _ _ (by rw [loc0];exact wr0)) (h.frame.write e _ _ (by rw [loc1];exact wr1))
  change Path engine os.profile a.b [⟨a.b.entry+928,4,[(.write,s.sp+80,16)]⟩] s u1 at r0
  rw [loc0] at r0
  obtain ⟨fr0,mem0⟩ := store_at e h.frame (t := mid) (w := (1 : Address)) wr0
    (by rw [← loc0,← one] <;> rfl)
  have bank0 := bank.push (i := 80) (w := (1 : Address)) g
    (by cases os <;> decide) (by decide) (by simp [dataSlots,saved]) mem0
  obtain ⟨fr1,mem1⟩ := store_at e fr0 (t := u1) (w := c) wr1
    (by rw [← loc1,← value] <;> rfl)
  have bank1 := bank0.push (i := 88) (w := c) g
    (by cases os <;> decide) (by decide) (by simp [dataSlots,saved]) mem1
  have p1 : u1.pc = a.b.entry+932 := by
    change s.pc+4 = _
    rw [p0,BitVec.add_assoc];rfl
  exact ⟨u1,r0,⟨fr1,p1,h.sp,h.arena,h.packet,h.connection,h.cursor,h.limit,h.start,h.report,h.sprec,h.space,h.live,h.vectors,h.platform⟩,bank1⟩

end Quic.FramesOut.ARM64
