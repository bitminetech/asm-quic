import Proofs.QuicFramesOutARM64AckCallSites
import Proofs.QuicFramesOutARM64CloseEnd
import Proofs.QuicFramesOutARM64Invoke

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

variable {n : Nat}

def ackSetupLog (p : Profile) (b : Buffers) : List Event :=
  [⟨b.entry+176,4,[]⟩,
   ⟨b.entry+180,4,[]⟩,
   ⟨b.entry+184,4,[(.read,b.arena+208,8)]⟩,
   ⟨b.entry+188,4,[(.write,cell p b 0,16)]⟩,
   ⟨b.entry+192,4,[(.write,cell p b 16,8)]⟩,
   ⟨b.entry+196,4,[]⟩,
   ⟨b.entry+200,4,[]⟩,
   ⟨b.entry+204,4,[]⟩]

theorem ackSetupScope (e : Loaded l a) : Scoped os.profile a.b (ackSetupLog os.profile a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 176)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 180)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 184)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.read,a.b.arena+208,8)) (show reads os.profile a.b (a.b.arena+208) 8 from .inl g.clockRead))) ?_
  refine Scoped.cons (g.observed (d := 188)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.write,cell os.profile a.b 0,16)) (.inr (.inr (.inr (.inr (g.frameWord (off := 0) (by cases os <;> decide) (by decide)))))))) ?_
  refine Scoped.cons (g.observed (d := 192)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.write,cell os.profile a.b 16,8)) (g.cellWrite (i := 16) (by cases os <;> decide)))) ?_
  refine Scoped.cons (g.observed (d := 196)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 200)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 204)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

theorem ackSetup (e : Loaded l a) (start : Opened a s 176) :
    ∃ t, Path engine os.profile a.b (ackSetupLog os.profile a.b) s t ∧
      Active a t 208 0 ∧
      Installed os.profile a.b (bytes a.initial.mem) (bytes t.mem) (ackSlots os.profile a.b (dataSlots a)) ∧
      reg t 0 = a.b.sprec ∧
      reg t 1 = (scratchAt os.profile a.b 0) ∧
      reg t 2 = a.b.output ∧
      reg t 3 = (scratchAt os.profile a.b 24) := by
  have g := e.geometry
  have h := start.1
  have bank := start.2
  have p0 : s.pc = a.b.entry+176 := h.pc
  have wr0 := g.cellWrite (i := 0) (by cases os <;> decide)
  have wr1 := g.cellWrite (i := 8) (by cases os <;> decide)
  have wr2 := g.cellWrite (i := 16) (by cases os <;> decide)
  have base : reg s 22 - 1184 = a.b.output := by rw [h.limit,ackOutput]
  have al : s.spAligned = true := by
    apply Quic.StreamAdvance.ARM64.spAligned_of_mod
    rw [h.sp];exact g.fp_aligned
  let u1 := inst176 s
  have r0 := at_inst176 (s := s) e h.frame h.live p0
  change Path engine os.profile a.b [⟨a.b.entry+176,4,[]⟩] s u1 at r0
  have p1 : u1.pc = a.b.entry+180 := by
    change s.pc+4 = _
    rw [p0,BitVec.add_assoc];rfl
  let u2 := inst180 u1
  have r1 := at_inst180 (s := u1) e h.frame h.live p1
  change Path engine os.profile a.b [⟨a.b.entry+180,4,[]⟩] u1 u2 at r1
  have p2 : u2.pc = a.b.entry+184 := by
    change u1.pc+4 = _
    rw [p1,BitVec.add_assoc];rfl
  let u3 := inst184 u2
  have r2 := at_inst184 (s := u2) e h.frame h.live p2 (h.frame.read e _ _ (by change reads os.profile a.b (reg s 27+208) 8;rw [h.arena];exact .inl g.clockRead))
  change Path engine os.profile a.b [⟨a.b.entry+184,4,[(.read,reg s 27+208,8)]⟩] u2 u3 at r2
  rw [h.arena] at r2
  have p3 : u3.pc = a.b.entry+188 := by
    change u2.pc+4 = _
    rw [p2,BitVec.add_assoc];rfl
  let u4 := inst188 u3
  have loc0 : u3.sp = cell os.profile a.b 0 := by
    change s.sp = _
    rw [h.sp];simp [cell]
  have value0 : reg u3 9 = BitVec.ofNat 64 a.b.start := by
    change reg s 21 - (reg s 22 - 1184) = _
    rw [h.cursor,base,ackStart]
  have loc1 : u3.sp+8 = cell os.profile a.b 8 := by
    change s.sp+8 = _
    rw [h.sp];rfl
  have value1 : reg u3 10 = BitVec.ofNat 64 a.b.now := by
    change s.mem.read64 (reg s 27+208) = _
    rw [h.arena,Quic.TPWrite.ARM64.read_word _ _ (subvalid g.state g.clockRead)]
    exact bank.ackClock g (fun v fit => Quic.TPWrite.ARM64.read_word _ _ fit) e.fields
  have r3 := at_inst188 (s := u3) e h.frame h.live p3 al (h.frame.write e _ _ (by rw [loc0];exact wr0)) (h.frame.write e _ _ (by rw [loc1];exact wr1))
  change Path engine os.profile a.b [⟨a.b.entry+188,4,[(.write,u3.sp,16)]⟩] u3 u4 at r3
  rw [loc0] at r3
  let mid := {u3 with mem := u3.mem.write64 u3.sp (reg u3 9)}
  obtain ⟨fr0,mem0⟩ := store_at e h.frame (t := mid) (w := BitVec.ofNat 64 a.b.start) wr0
    (by rw [← loc0,← value0] <;> rfl)
  have bank0 := bank.push (i := 0) (w := BitVec.ofNat 64 a.b.start) g
    (by cases os <;> decide) (by decide) (by simp [dataSlots,saved]) mem0
  obtain ⟨fr1,mem1⟩ := store_at e fr0 (t := u4) (w := BitVec.ofNat 64 a.b.now) wr1
    (by rw [← loc1,← value1] <;> rfl)
  have bank1 := bank0.push (i := 8) (w := BitVec.ofNat 64 a.b.now) g
    (by cases os <;> decide) (by decide) (by simp [dataSlots,saved]) mem1
  have p4 : u4.pc = a.b.entry+192 := by
    change u3.pc+4 = _
    rw [p3,BitVec.add_assoc];rfl
  let u5 := inst192 u4
  have loc2 : u4.sp+16 = cell os.profile a.b 16 := by
    change s.sp+16 = _
    rw [h.sp];rfl
  have value2 : reg u4 20 = BitVec.ofNat 64 a.b.space := h.space
  have r4 := at_inst192 (s := u4) e fr1 h.live p4 al (fr1.write e _ _ (by rw [loc2];exact wr2))
  change Path engine os.profile a.b [⟨a.b.entry+192,4,[(.write,u4.sp+16,8)]⟩] u4 u5 at r4
  rw [loc2] at r4
  obtain ⟨fr2,mem2⟩ := store_at e fr1 (t := u5) (w := BitVec.ofNat 64 a.b.space) wr2
    (by rw [← loc2,← value2] <;> rfl)
  have bank2 := bank1.push (i := 16) (w := BitVec.ofNat 64 a.b.space) g
    (by cases os <;> decide) (by decide) (by simp [dataSlots,saved]) mem2
  have p5 : u5.pc = a.b.entry+196 := by
    change u4.pc+4 = _
    rw [p4,BitVec.add_assoc];rfl
  let u6 := inst196 u5
  have r5 := at_inst196 (s := u5) e fr2 h.live p5
  change Path engine os.profile a.b [⟨a.b.entry+196,4,[]⟩] u5 u6 at r5
  have p6 : u6.pc = a.b.entry+200 := by
    change u5.pc+4 = _
    rw [p5,BitVec.add_assoc];rfl
  let u7 := inst200 u6
  have r6 := at_inst200 (s := u6) e fr2 h.live p6
  change Path engine os.profile a.b [⟨a.b.entry+200,4,[]⟩] u6 u7 at r6
  have p7 : u7.pc = a.b.entry+204 := by
    change u6.pc+4 = _
    rw [p6,BitVec.add_assoc];rfl
  let u8 := inst204 u7
  have r7 := at_inst204 (s := u7) e fr2 h.live p7
  change Path engine os.profile a.b [⟨a.b.entry+204,4,[]⟩] u7 u8 at r7
  have p8 : u8.pc = a.b.entry+208 := by
    change u7.pc+4 = _
    rw [p7,BitVec.add_assoc];rfl
  refine ⟨u8,r0.append (r1.append (r2.append (r3.append (r4.append (r5.append (r6.append (r7))))))),
    ⟨fr2,p8,h.sp,h.arena,h.packet,h.connection,h.cursor,h.limit,h.start,h.report,h.sprec,h.space,h.live,h.vectors,h.platform⟩,?_,h.sprec,?_,base,?_⟩
  · cases os <;> exact bank2
  · change s.sp = _
    rw [h.sp];cases os <;> simp [scratchAt,sharedOffset,Quic.HeapAlloc.ARM64.OS.profile,cell]
  · change s.sp+24 = _
    rw [h.sp];cases os <;> rfl

end Quic.FramesOut.ARM64
