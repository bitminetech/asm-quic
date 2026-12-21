import Proofs.QuicFramesOutARM64Staging
import Proofs.QuicFramesOutARM64Transfer
import Proofs.QuicFramesOutARM64CryptoTag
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


def cryptoSlots (a : Invocation os) (q : Quic.FramesOut.State) :=
  (88,sendWord a.b q)::(80,q.sent.toBitVec)::dataSlots a

theorem cryptoPutRoom (a : Invocation os) (q : Quic.FramesOut.State) : putRoom os.profile (cryptoSlots a q) := by
  cases os <;> simp [putRoom,cryptoSlots,dataSlots,saved,bodyStart,Quic.HeapAlloc.ARM64.OS.profile]

def saveCryptoLog (p : Profile) (b : Buffers) : List Event :=
  [⟨b.entry+660,4,[(.write,cell p b 80,16)]⟩,
   ⟨b.entry+664,4,[]⟩,
   ⟨b.entry+668,4,[]⟩]

theorem saveCryptoScope (e : Loaded l a) : Scoped os.profile a.b (saveCryptoLog os.profile a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 660)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.write,cell os.profile a.b 80,16)) (.inr (.inr (.inr (.inr (g.frameWord (off := 80) (by cases os <;> decide) (by decide)))))))) ?_
  refine Scoped.cons (g.observed (d := 664)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 668)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

theorem saveCrypto (e : Loaded l a) (h : Active a s 660 n)
    (bank : Installed os.profile a.b m (bytes s.mem) (dataSlots a)) (picked : Chosen a.b s q) :
    ∃ t, Path engine os.profile a.b (saveCryptoLog os.profile a.b) s t ∧
      Active a t 672 n ∧ Installed os.profile a.b m (bytes t.mem) (cryptoSlots a q) ∧
      reg t 0 = a.b.atByte n ∧ reg t 1 = q.sent.toBitVec := by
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
  let mid := {s with mem := s.mem.write64 (s.sp+80) (reg s 9)}
  have p0 : s.pc = a.b.entry+660 := h.pc
  let u1 := inst660 s
  have r0 := at_inst660 (s := s) e h.frame h.live p0 al (h.frame.write e _ _ (by rw [loc0];exact wr0)) (h.frame.write e _ _ (by rw [loc1];exact wr1))
  change Path engine os.profile a.b [⟨a.b.entry+660,4,[(.write,s.sp+80,16)]⟩] s u1 at r0
  rw [loc0] at r0
  obtain ⟨fr0,mem0⟩ := store_at e h.frame (t := mid) (w := q.sent.toBitVec) wr0
    (by rw [← loc0,← picked.1] <;> rfl)
  have bank0 := bank.push (i := 80) (w := q.sent.toBitVec) g
    (by cases os <;> decide) (by decide) (by simp [dataSlots,saved]) mem0
  obtain ⟨fr1,mem1⟩ := store_at e fr0 (t := u1) (w := sendWord a.b q) wr1
    (by rw [← loc1,← picked.2] <;> rfl)
  have bank1 := bank0.push (i := 88) (w := sendWord a.b q) g
    (by cases os <;> decide) (by decide) (by simp [dataSlots,saved]) mem1
  have p1 : u1.pc = a.b.entry+664 := by
    change s.pc+4 = _
    rw [p0,BitVec.add_assoc];rfl
  let u2 := inst664 u1
  have r1 := at_inst664 (s := u1) e fr1 h.live p1
  change Path engine os.profile a.b [⟨a.b.entry+664,4,[]⟩] u1 u2 at r1
  have p2 : u2.pc = a.b.entry+668 := by
    change u1.pc+4 = _
    rw [p1,BitVec.add_assoc];rfl
  let u3 := inst668 u2
  have r2 := at_inst668 (s := u2) e fr1 h.live p2
  change Path engine os.profile a.b [⟨a.b.entry+668,4,[]⟩] u2 u3 at r2
  have p3 : u3.pc = a.b.entry+672 := by
    change u2.pc+4 = _
    rw [p2,BitVec.add_assoc];rfl
  exact ⟨u3,r0.append (r1.append (r2)),⟨fr1,p3,h.sp,h.arena,h.packet,h.connection,h.cursor,h.limit,h.start,h.report,h.sprec,h.space,h.live,h.vectors,h.platform⟩,bank1,h.cursor,picked.1⟩

end Quic.FramesOut.ARM64
