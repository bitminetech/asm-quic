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

def sentWriteLog (p : Profile) (b : Buffers) : List Event :=
  [⟨b.entry+908,4,[(.read,cell p b 80,16)]⟩,
   ⟨b.entry+912,4,[]⟩,
   ⟨b.entry+916,4,[(.write,b.sprec+384,8)]⟩]

theorem sentWriteScope (e : Loaded l a) : Scoped os.profile a.b (sentWriteLog os.profile a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 908)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.read,cell os.profile a.b 80,16)) (.inr (.inr (.inr (subinside (Geometry.scratchStack os.profile a.b) (g.frameWord (off := 80) (w := 16) (by cases os <;> decide) (by decide)))))))) ?_
  refine Scoped.cons (g.observed (d := 912)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 916)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.write,a.b.sprec+384,8)) (Field.crypto.write a.b os.profile))) ?_
  exact .empty

theorem sentWrite (e : Loaded l a) (h : Active a s 908 (payloadEnd a.b q))
    (bank : Installed os.profile a.b m (bytes s.mem) (cryptoSlots a q)) :
    ∃ t, Path engine os.profile a.b (sentWriteLog os.profile a.b) s t ∧
      Active a t 920 (payloadEnd a.b q) ∧
      reg t 9 = q.sent.toBitVec ∧ reg t 12 = (sendWord a.b q) ∧
      Installed os.profile a.b (written m (a.b.sprec+384) (q.sent.toBitVec + sendWord a.b q)) (bytes t.mem) (dataSlots a) := by
  have g := e.geometry
  have wr : writes os.profile a.b (a.b.sprec+384) 8 := Field.crypto.write _ _
  have hit0 : (80,q.sent.toBitVec) ∈ cryptoSlots a q := .tail _ (.head _)
  have hit1 : (88,sendWord a.b q) ∈ cryptoSlots a q := .head _
  have loc0 : s.sp+80 = cell os.profile a.b 80 := by rw [h.sp];rfl
  have load0 : s.mem.read64 (s.sp+80) = q.sent.toBitVec := by
    rw [loc0,read_word _ _ (bank.cellValid g hit0)]
    exact bank.value _ _ hit0
  have loc1 : s.sp+88 = cell os.profile a.b 88 := by rw [h.sp];rfl
  have load1 : s.mem.read64 (s.sp+80+8) = sendWord a.b q := by
    rw [BitVec.add_assoc,show (80:Address)+8 = 88 from rfl,loc1,read_word _ _ (bank.cellValid g hit1)]
    exact bank.value _ _ hit1
  have al : s.spAligned = true := by
    apply Quic.StreamAdvance.ARM64.spAligned_of_mod
    rw [h.sp];exact g.fp_aligned
  have lo : s.mem.canRead (s.sp+80) 8 = true := by
    rw [loc0];exact h.frame.read e _ _ (bank.cellRead g hit0)
  have hi : s.mem.canRead (s.sp+80+8) 8 = true := by
    rw [BitVec.add_assoc,show (80:Address)+8 = 88 from rfl,loc1];exact h.frame.read e _ _ (bank.cellRead g hit1)
  have p0 : s.pc = a.b.entry+908 := h.pc
  let u1 := inst908 s
  have r0 := at_inst908 (s := s) e h.frame h.live p0 al lo hi
  change Path engine os.profile a.b [⟨a.b.entry+908,4,[(.read,s.sp+80,16)]⟩] s u1 at r0
  rw [loc0] at r0
  have p1 : u1.pc = a.b.entry+912 := by
    change s.pc+4 = _
    rw [p0,BitVec.add_assoc];rfl
  let u2 := inst912 u1
  have r1 := at_inst912 (s := u1) e h.frame h.live p1
  change Path engine os.profile a.b [⟨a.b.entry+912,4,[]⟩] u1 u2 at r1
  have p2 : u2.pc = a.b.entry+916 := by
    change u1.pc+4 = _
    rw [p1,BitVec.add_assoc];rfl
  let u3 := inst916 u2
  have r2 := at_inst916 (s := u2) e h.frame h.live p2 (h.frame.write e (reg s 26+384) _ (by rw [h.sprec];exact wr))
  change Path engine os.profile a.b [⟨a.b.entry+916,4,[(.write,reg s 26+384,8)]⟩] u2 u3 at r2
  rw [h.sprec] at r2
  have p3 : u3.pc = a.b.entry+920 := by
    change u2.pc+4 = _
    rw [p2,BitVec.add_assoc];rfl
  have store : u3.mem = s.mem.write64 (a.b.sprec+384) (q.sent.toBitVec + sendWord a.b q) := by
    rw [← h.sprec,← load0,← load1]
    rfl
  obtain ⟨frame,wrote⟩ := store_at (t := u3) e h.frame wr store
  exact ⟨_,r0.append (r1.append (r2)),⟨frame,p3,h.sp,h.arena,h.packet,h.connection,h.cursor,h.limit,h.start,h.report,h.sprec,h.space,h.live,h.vectors,h.platform⟩,load0,load1,
    bank.drop.drop.writeState g (Field.crypto.valid g) wrote⟩

end Quic.FramesOut.ARM64
