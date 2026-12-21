import Proofs.QuicOnAckARM64PlaceLatest
import Proofs.QuicOnAckSampleArgs

namespace Quic.OnAck.ARM64
open Quic.Baseline Quic.OnAck.Registered
open Quic.Put24.Contract (Load Profile)
open Quic.HeapFree.Registered (Event)
open Quic.HeapAlloc (Bytes)

set_option maxRecDepth 50000
set_option maxHeartbeats 5000000

variable {os : OS} {l : Load os.profile} {a : Invocation os}

open Quic.TPWrite.ARM64 (read_word)
open Quic.StreamFree.Registered (subvalid)

open Arm64
variable {s : Arm64.State}


open Quic.StreamFree.Registered (wordAt)
variable {q : Request} {k : SpaceID} {m : Bytes}

variable {u : Bytes} {z : Evidence} {v n : Address} {row : Receipt} {rs : List Range}


structure SampleRegs (a : Invocation os) (s : Arm64.State) : Prop where
  conn : reg s 0 = a.b.connection
  latest : reg s 1 = (latestPtr os.profile a.b)
  delay : reg s 2 = (delayPtr os.profile a.b)
  now : reg s 3 = a.b.clock

def prepareSampleLog (p : Profile) (b : Buffers) : List Event :=
  [⟨b.entry+592,4,[(.write,cell p b 24,8)]⟩,
   ⟨b.entry+596,4,[]⟩,
   ⟨b.entry+600,4,[]⟩,
   ⟨b.entry+604,4,[]⟩,
   ⟨b.entry+608,4,[]⟩]

theorem prepareSampleScope (e : Loaded l a) : Scoped os.profile a.b (prepareSampleLog os.profile a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 592)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.write,cell os.profile a.b 24,8)) (.inr (g.frameWord (off := 24) (by cases os <;> decide) (by decide))))) ?_
  refine Scoped.cons (g.observed (d := 596)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 600)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 604)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 608)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty


theorem prepareSample (e : Loaded l a) (h : Sampled a q k m u z v s 592)
    (due : reg s 10 = (ackDelay q)) :
    ∃ t, Path engine os.profile a.b (prepareSampleLog os.profile a.b) s t ∧
      Active a q t 612 ∧
      Installed os.profile a.b u (bytes t.mem)
        (sampleSlots os.profile v (ackDelay q) (localSlots a q k m z)) ∧
      SampleRegs a t ∧ reg t 25 = z.flags ∧ reg t 26 = k.ptr a.b := by
  have g := e.geometry
  have act := h.active
  let u0 := s
  have p0 : u0.pc = a.b.entry+592 := act.pc
  have wr : writes os.profile a.b (cell os.profile a.b 24) 8 :=
    .inr (g.frameWord (by cases os <;> decide) (by decide))
  have al : s.spAligned = true := by
    apply Quic.StreamAdvance.ARM64.spAligned_of_mod
    rw [act.sp];exact g.fp_aligned
  have r0 := at_inst592 (s := u0) e act.frame act.live p0 al (act.frame.write e _ _ (by rw [act.sp];exact wr))
  let u1 := inst592 u0
  change Path engine os.profile a.b [⟨a.b.entry+592,4,[(.write,u0.sp+24,8)]⟩] u0 u1 at r0
  rw [act.sp] at r0
  have p1 : u1.pc = a.b.entry+596 := by
    change u0.pc+4 = _
    rw [p0,BitVec.add_assoc];rfl
  obtain ⟨fr,mem0⟩ := store_at e act.frame (s := s) (t := u1) (w := ackDelay q) wr (by
    change s.mem.write64 (s.sp+24) (reg s 10) = _
    rw [act.sp,due];rfl)
  have bank := h.bank.push g (i := 24) (w := ackDelay q)
    (by cases os <;> decide) (by decide) (by unfold localSlots;split <;> simp [stageSlots,frozen,saved]) mem0
  have r1 := at_inst596 (s := u1) e fr act.live p1
  let u2 := inst596 u1
  change Path engine os.profile a.b [⟨a.b.entry+596,4,[]⟩] u1 u2 at r1
  have p2 : u2.pc = a.b.entry+600 := by
    change u1.pc+4 = _
    rw [p1,BitVec.add_assoc];rfl
  have r2 := at_inst600 (s := u2) e fr act.live p2
  let u3 := inst600 u2
  change Path engine os.profile a.b [⟨a.b.entry+600,4,[]⟩] u2 u3 at r2
  have p3 : u3.pc = a.b.entry+604 := by
    change u2.pc+4 = _
    rw [p2,BitVec.add_assoc];rfl
  have r3 := at_inst604 (s := u3) e fr act.live p3
  let u4 := inst604 u3
  change Path engine os.profile a.b [⟨a.b.entry+604,4,[]⟩] u3 u4 at r3
  have p4 : u4.pc = a.b.entry+608 := by
    change u3.pc+4 = _
    rw [p3,BitVec.add_assoc];rfl
  have r4 := at_inst608 (s := u4) e fr act.live p4
  let u5 := inst608 u4
  change Path engine os.profile a.b [⟨a.b.entry+608,4,[]⟩] u4 u5 at r4
  have p5 : u5.pc = a.b.entry+612 := by
    change u4.pc+4 = _
    rw [p4,BitVec.add_assoc];rfl
  refine ⟨u5,r0.append (r1.append (r2.append (r3.append (r4)))),⟨fr,p5,act.sp,act.arena,act.ranges,act.space,act.count,
      act.delay,act.connection,act.live,act.vectors,act.platform⟩,?_,
    ⟨act.connection,?_,?_,?_⟩,h.batch,h.selected⟩
  · cases os <;> exact bank
  · change s.sp+16 = _
    rw [act.sp];cases os <;> rfl
  · change s.sp+24 = _
    rw [act.sp];cases os <;> rfl
  · change reg s 27+208 = _
    rw [act.arena];rfl

end Quic.OnAck.ARM64
