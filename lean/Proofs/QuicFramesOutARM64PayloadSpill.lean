import Proofs.QuicFramesOutPayloadMask
import Proofs.QuicFramesOutARM64PayloadArgs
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


structure Pointers (a : Invocation os) (s : Arm64.State) (i : Nat) (q : Quic.FramesOut.State) : Prop where
  active : Active a s i (sizeCursor a.b q)
  dst : reg s 0 = (a.b.atByte (payloadStart a.b q))
  src : reg s 1 = (sourceAt a.b q)
  state : ∃ m, Installed os.profile a.b m (bytes s.mem) (copySlots a q) ∧
    DataView os.profile a.b (bytes a.initial.mem) m (headerState a.b q)

theorem sumPointer (b : Buffers) (q : Quic.FramesOut.State) :
    b.atByte (payloadStart b q) + sendWord b q = b.atByte (payloadEnd b q) :=
  atByte_add b (payloadStart b q) (sendCount b q)

def spillLog (p : Profile) (b : Buffers) : List Event :=
  [⟨b.entry+816,4,[(.write,cell p b 208,8)]⟩,
   ⟨b.entry+820,4,[]⟩,
   ⟨b.entry+824,4,[(.write,cell p b 216,8)]⟩]

theorem spillScope (e : Loaded l a) : Scoped os.profile a.b (spillLog os.profile a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 816)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.write,cell os.profile a.b 208,8)) (g.cellWrite (i := 208) (by cases os <;> decide)))) ?_
  refine Scoped.cons (g.observed (d := 820)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 824)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.write,cell os.profile a.b 216,8)) (g.cellWrite (i := 216) (by cases os <;> decide)))) ?_
  exact .empty

theorem spill (e : Loaded l a) (before : PayloadArgs a s q) :
    ∃ t, Path engine os.profile a.b (spillLog os.profile a.b) s t ∧ Pointers a t 828 q := by
  have h := before.active
  have g := e.geometry
  obtain ⟨m,bank,view⟩ := before.state
  have al : s.spAligned = true := by
    apply Quic.StreamAdvance.ARM64.spAligned_of_mod
    rw [h.sp];exact g.fp_aligned
  have wr0 := g.cellWrite (i := 208) (by cases os <;> decide)
  have loc0 : s.sp+208 = cell os.profile a.b 208 := by
    rw [h.sp];rfl
  have wr1 := g.cellWrite (i := 216) (by cases os <;> decide)
  have loc1 : s.sp+216 = cell os.profile a.b 216 := by
    rw [h.sp];rfl
  have p0 : s.pc = a.b.entry+816 := h.pc
  let u1 := inst816 s
  have r0 := at_inst816 (s := s) e h.frame h.live p0 al (h.frame.write e (s.sp+208) 8 (by rw [loc0];exact wr0))
  change Path engine os.profile a.b [⟨a.b.entry+816,4,[(.write,s.sp+208,8)]⟩] s u1 at r0
  rw [loc0] at r0
  obtain ⟨fr0,mem0⟩ := store_at e h.frame (t := u1) (w := sendWord a.b q) wr0
    (by rw [← loc0,← before.count] <;> rfl)
  have bank0 := bank.push (i := 208) (w := sendWord a.b q) g
    (by cases os <;> decide) (by decide) (by simp [cryptoSlots,dataSlots,saved]) mem0
  have p1 : u1.pc = a.b.entry+820 := by
    change s.pc+4 = _
    rw [p0,BitVec.add_assoc];rfl
  let u2 := inst820 u1
  have r1 := at_inst820 (s := u1) e fr0 h.live p1
  change Path engine os.profile a.b [⟨a.b.entry+820,4,[]⟩] u1 u2 at r1
  have p2 : u2.pc = a.b.entry+824 := by
    change u1.pc+4 = _
    rw [p1,BitVec.add_assoc];rfl
  let u3 := inst824 u2
  have r2 := at_inst824 (s := u2) e fr0 h.live p2 al (fr0.write e (s.sp+216) 8 (by rw [loc1];exact wr1))
  change Path engine os.profile a.b [⟨a.b.entry+824,4,[(.write,s.sp+216,8)]⟩] u2 u3 at r2
  rw [loc1] at r2
  obtain ⟨fr1,mem1⟩ := store_at e fr0 (t := u3) (w := a.b.atByte (payloadEnd a.b q)) wr1
    (by rw [← loc1,← sumPointer,← before.dst,← before.count] <;> rfl)
  have bank1 := bank0.push (i := 216) (w := a.b.atByte (payloadEnd a.b q)) g
    (by cases os <;> decide) (by decide) (by simp [cryptoSlots,dataSlots,saved]) mem1
  have p3 : u3.pc = a.b.entry+828 := by
    change u2.pc+4 = _
    rw [p2,BitVec.add_assoc];rfl
  exact ⟨u3,r0.append (r1.append (r2)),⟨fr1,p3,h.sp,h.arena,h.packet,h.connection,h.cursor,h.limit,h.start,h.report,h.sprec,h.space,h.live,h.vectors,h.platform⟩,before.dst,before.src,m,bank1,view⟩

end Quic.FramesOut.ARM64
