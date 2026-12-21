import Proofs.QuicOnAckARM64ResetTests
import Proofs.QuicOnAckARM64ThroughSpace

namespace Quic.OnAck.ARM64
open Quic.Baseline Quic.OnAck.Registered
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

open Quic.TPWrite.ARM64 (read_word)
open Arm64
variable {n : Nat} {slots : List (Nat × Address)} {t : Arm64.State}

variable {q : Request} {k : SpaceID} {u : Bytes} {z : Evidence}

theorem Sweep.savedBank (h : Sweep a q k m u z s i) :
    Installed os.profile a.b u (bytes s.mem) (saved a.initial) := by
  apply h.bank.select
  intro pair mem
  unfold localSlots
  split <;> simp [stageSlots,frozen,mem]

def askPeerLog (p : Profile) (b : Buffers) : List Event :=
  [⟨b.entry+780,4,[]⟩,
   ⟨b.entry+784,4,[(.write,cell p b 160,8)]⟩,
   ⟨b.entry+788,4,[]⟩,
   ⟨b.entry+792,4,[]⟩]

theorem askPeerScope (e : Loaded l a) : Scoped os.profile a.b (askPeerLog os.profile a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 780)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 784)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.write,cell os.profile a.b 160,8)) (.inr (g.frameWord (off := 160) (by cases os <;> decide) (by decide))))) ?_
  refine Scoped.cons (g.observed (d := 788)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 792)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty


theorem askPeer (e : Loaded l a) (h : Sweep a q k m u z s 780) :
    ∃ t, Path engine os.profile a.b (askPeerLog os.profile a.b) s t ∧
      Active a q t 796 ∧
      Installed os.profile a.b u (bytes t.mem) ((160,1)::saved a.initial) ∧
      reg t 0 = (spaceIn os.profile a.b) ∧ reg t 1 = (spaceOut os.profile a.b) := by
  have g := e.geometry
  have act := h.active
  let u3 := s
  have p3 : u3.pc = a.b.entry+780 := act.pc
  have al : s.spAligned = true := by
    apply Quic.StreamAdvance.ARM64.spAligned_of_mod
    rw [act.sp];exact g.fp_aligned
  have r3 := at_inst780 (s := u3) e act.frame act.live p3
  let u4 := inst780 u3
  change Path engine os.profile a.b [⟨a.b.entry+780,4,[]⟩] u3 u4 at r3
  have p4 : u4.pc = a.b.entry+784 := by
    change u3.pc+4 = _
    rw [p3,BitVec.add_assoc];rfl
  have sp4 : u4.sp = a.b.fp os.profile := act.sp
  have wr4 : writes os.profile a.b (cell os.profile a.b 160) 8 := .inr (g.frameWord (off := 160) (by cases os <;> decide) (by decide))
  have val4 : reg u4 1 = 1 := by
    rfl
  have r4 := at_inst784 (s := u4) e act.frame act.live p4 al (act.frame.write e _ _ (by rw [sp4];exact wr4))
  let u5 := inst784 u4
  change Path engine os.profile a.b [⟨a.b.entry+784,4,[(.write,u4.sp+160,8)]⟩] u4 u5 at r4
  rw [sp4] at r4
  have p5 : u5.pc = a.b.entry+788 := by
    change u4.pc+4 = _
    rw [p4,BitVec.add_assoc];rfl
  obtain ⟨f5,mem5⟩ := store_at e act.frame (s := u4) (t := u5) (w := 1) wr4 (by
    change u4.mem.write64 (u4.sp+160) (reg u4 1) = _
    rw [sp4,val4];rfl)
  have b5 := h.savedBank.push (i := 160) (w := 1) g
    (by cases os <;> decide) (by decide) (by simp [saved]) mem5
  have r5 := at_inst788 (s := u5) e f5 act.live p5
  let u6 := inst788 u5
  change Path engine os.profile a.b [⟨a.b.entry+788,4,[]⟩] u5 u6 at r5
  have p6 : u6.pc = a.b.entry+792 := by
    change u5.pc+4 = _
    rw [p5,BitVec.add_assoc];rfl
  have r6 := at_inst792 (s := u6) e f5 act.live p6
  let u7 := inst792 u6
  change Path engine os.profile a.b [⟨a.b.entry+792,4,[]⟩] u6 u7 at r6
  have p7 : u7.pc = a.b.entry+796 := by
    change u6.pc+4 = _
    rw [p6,BitVec.add_assoc];rfl
  refine ⟨u7,r3.append (r4.append (r5.append r6)),⟨f5,p7,act.sp,act.arena,act.ranges,act.space,act.count,
    act.delay,act.connection,act.live,act.vectors,act.platform⟩,b5,?_,?_⟩
  · change s.sp+160 = _
    rw [act.sp];cases os <;> rfl
  · change s.sp+168 = _
    rw [act.sp];cases os <;> rfl

end Quic.OnAck.ARM64
