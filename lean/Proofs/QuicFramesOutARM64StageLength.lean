import Proofs.QuicFramesOutARM64ThroughOffset
import Proofs.QuicFramesOutARM64LengthSites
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


def sizeCursor (_b : Buffers) (q : Quic.FramesOut.State) :=
  q.app.wire.length + 1

def sizeSlots (a : Invocation os) (q : Quic.FramesOut.State) :=
  (16,a.b.atByte (offsetEnd a.b q))::(0,sendWord a.b q)::cryptoSlots a q

structure BeforeLength (a : Invocation os) (s : Arm64.State) (q : Quic.FramesOut.State) : Prop where
  active : Active a s 768 (sizeCursor a.b q)
  arg : reg s 0 = (scratchAt os.profile a.b 0)
  out : reg s 1 = (scratchAt os.profile a.b 8)
  state : ∃ m, Installed os.profile a.b m (bytes s.mem) (sizeSlots a q) ∧
    DataView os.profile a.b (bytes a.initial.mem) m (offsetState a.b q)

def stageLengthLog (p : Profile) (b : Buffers) : List Event :=
  [⟨b.entry+744,4,[(.read,cell p b 80,16)]⟩,
   ⟨b.entry+748,4,[]⟩,
   ⟨b.entry+752,4,[(.write,cell p b 0,8)]⟩,
   ⟨b.entry+756,4,[(.write,cell p b 16,8)]⟩,
   ⟨b.entry+760,4,[]⟩,
   ⟨b.entry+764,4,[]⟩]

theorem stageLengthScope (e : Loaded l a) : Scoped os.profile a.b (stageLengthLog os.profile a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 744)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.read,cell os.profile a.b 80,16)) (.inr (.inr (.inr (subinside (Geometry.scratchStack os.profile a.b) (g.frameWord (off := 80) (by cases os <;> decide) (by decide)))))))) ?_
  refine Scoped.cons (g.observed (d := 748)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 752)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.write,cell os.profile a.b 0,8)) (g.cellWrite (i := 0) (by cases os <;> decide)))) ?_
  refine Scoped.cons (g.observed (d := 756)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.write,cell os.profile a.b 16,8)) (g.cellWrite (i := 16) (by cases os <;> decide)))) ?_
  refine Scoped.cons (g.observed (d := 760)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 764)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

theorem stageLength (e : Loaded l a) (ready : AfterOffset a s q) :
    ∃ t, Path engine os.profile a.b (stageLengthLog os.profile a.b) s t ∧ BeforeLength a t q := by
  have g := e.geometry
  have h := ready.active
  obtain ⟨m,bank,view⟩ := ready.state
  have hit : (88,sendWord a.b q) ∈ cryptoSlots a q := .head _
  have addr : s.sp+88 = cell os.profile a.b 88 := by rw [h.sp];rfl
  have get : s.mem.read64 (s.sp+80+8) = sendWord a.b q := by
    rw [BitVec.add_assoc,show (80:Address)+8 = 88 from rfl,addr,read_word _ _ (bank.cellValid g hit)]
    exact bank.value _ _ hit
  have al : s.spAligned = true := by
    apply Quic.StreamAdvance.ARM64.spAligned_of_mod
    rw [h.sp];exact g.fp_aligned
  have addr0 : s.sp+80 = cell os.profile a.b 80 := by rw [h.sp];rfl
  have lo : s.mem.canRead (s.sp+80) 8 = true := by
    rw [addr0];exact h.frame.read e _ _ (bank.cellRead g (w := q.sent.toBitVec) (.tail _ (.head _)))
  have hi : s.mem.canRead (s.sp+80+8) 8 = true := by
    rw [BitVec.add_assoc,show (80:Address)+8 = 88 from rfl,addr];exact h.frame.read e _ _ (bank.cellRead g hit)
  have wr0 := g.cellWrite (i := 0) (by cases os <;> decide)
  have loc0 : s.sp = cell os.profile a.b 0 := by
    simp [h.sp,cell]
  have wr1 := g.cellWrite (i := 16) (by cases os <;> decide)
  have loc1 : s.sp+16 = cell os.profile a.b 16 := by
    rw [h.sp];rfl
  have p0 : s.pc = a.b.entry+744 := h.pc
  let u1 := inst744 s
  have r0 := at_inst744 (s := s) e h.frame h.live p0 al lo hi
  change Path engine os.profile a.b [⟨a.b.entry+744,4,[(.read,s.sp+80,16)]⟩] s u1 at r0
  rw [addr0] at r0
  have p1 : u1.pc = a.b.entry+748 := by
    change s.pc+4 = _
    rw [p0,BitVec.add_assoc];rfl
  let u2 := inst748 u1
  have r1 := at_inst748 (s := u1) e h.frame h.live p1
  change Path engine os.profile a.b [⟨a.b.entry+748,4,[]⟩] u1 u2 at r1
  have p2 : u2.pc = a.b.entry+752 := by
    change u1.pc+4 = _
    rw [p1,BitVec.add_assoc];rfl
  let u3 := inst752 u2
  have r2 := at_inst752 (s := u2) e h.frame h.live p2 al (h.frame.write e s.sp 8 (by rw [loc0];exact wr0))
  change Path engine os.profile a.b [⟨a.b.entry+752,4,[(.write,s.sp,8)]⟩] u2 u3 at r2
  rw [loc0] at r2
  obtain ⟨fr0,mem0⟩ := store_at e h.frame (t := u3) (w := sendWord a.b q) wr0
    (by rw [← loc0,← get] <;> rfl)
  have bank0 := bank.push (i := 0) (w := sendWord a.b q) g
    (by cases os <;> decide) (by decide) (by simp [cryptoSlots,dataSlots,saved]) mem0
  have p3 : u3.pc = a.b.entry+756 := by
    change u2.pc+4 = _
    rw [p2,BitVec.add_assoc];rfl
  let u4 := inst756 u3
  have r3 := at_inst756 (s := u3) e fr0 h.live p3 al (fr0.write e (s.sp+16) 8 (by rw [loc1];exact wr1))
  change Path engine os.profile a.b [⟨a.b.entry+756,4,[(.write,s.sp+16,8)]⟩] u3 u4 at r3
  rw [loc1] at r3
  obtain ⟨fr1,mem1⟩ := store_at e fr0 (t := u4) (w := a.b.atByte (offsetEnd a.b q)) wr1
    (by rw [← loc1,← ready.dst] <;> rfl)
  have bank1 := bank0.push (i := 16) (w := a.b.atByte (offsetEnd a.b q)) g
    (by cases os <;> decide) (by decide) (by simp [cryptoSlots,dataSlots,saved]) mem1
  have p4 : u4.pc = a.b.entry+760 := by
    change u3.pc+4 = _
    rw [p3,BitVec.add_assoc];rfl
  let u5 := inst760 u4
  have r4 := at_inst760 (s := u4) e fr1 h.live p4
  change Path engine os.profile a.b [⟨a.b.entry+760,4,[]⟩] u4 u5 at r4
  have p5 : u5.pc = a.b.entry+764 := by
    change u4.pc+4 = _
    rw [p4,BitVec.add_assoc];rfl
  let u6 := inst764 u5
  have r5 := at_inst764 (s := u5) e fr1 h.live p5
  change Path engine os.profile a.b [⟨a.b.entry+764,4,[]⟩] u5 u6 at r5
  have p6 : u6.pc = a.b.entry+768 := by
    change u5.pc+4 = _
    rw [p5,BitVec.add_assoc];rfl
  refine ⟨u6,r0.append (r1.append (r2.append (r3.append (r4.append (r5))))),⟨fr1,p6,h.sp,h.arena,h.packet,h.connection,h.cursor,h.limit,h.start,h.report,h.sprec,h.space,h.live,h.vectors,h.platform⟩,?_,?_,m,bank1,view⟩
  · change s.sp+0 = _
    rw [h.sp];cases os <;> rfl
  · change s.sp+8 = _
    rw [h.sp];cases os <;> rfl

end Quic.FramesOut.ARM64
