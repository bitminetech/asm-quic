import Proofs.QuicStreamTellARM64CopySites
import Proofs.QuicStreamTellMoved

namespace Quic.StreamTell.ARM64
open Quic.Baseline Quic.StreamTell.Registered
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
def copySetupLog (p : Profile) (b : Buffers) (record : Address) : List Event :=
  [⟨b.entry+384,4,[(.write,record+24,8)]⟩,
   ⟨b.entry+388,4,[]⟩,
   ⟨b.entry+392,4,[]⟩,
   ⟨b.entry+396,4,[(.write,cell p b 96,8)]⟩,
   ⟨b.entry+400,4,[]⟩]

theorem copySetupScope (e : Loaded l a) {record : Address}
    (field : inside a.b.list (record+24) 8) : Scoped os.profile a.b (copySetupLog os.profile a.b record) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 384)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.write,record+24,8)) (show writes os.profile a.b (record+24) 8 from .inr (.inl field)))) ?_
  refine Scoped.cons (g.observed (d := 388)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 392)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 396)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.write,cell os.profile a.b 96,8)) (g.cellWrite (i := 96) (by cases os <;> decide)))) ?_
  refine Scoped.cons (g.observed (d := 400)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

variable {m : Bytes} {n count : Nat} {x : Segment} {record ptr off : Address}

structure CopyArgs (a : Invocation os) (q : Move) (n : Nat) (s : Arm64.State) : Prop where
  active : Active a s (callOffset .moveData)
  destination : reg s 0 = q.dst
  source : reg s 1 = q.src
  size : reg s 2 = cell os.profile a.b (countSlot os.profile)
  selected : Selected s n

def copySlots (a : Invocation os) (n : Nat) :=
  (countSlot os.profile,BitVec.ofNat 64 n)::staged a

open Arm64

theorem setupCopy (e : Loaded l a)
    (act : Active a s (callOffset NoticeSite.data.handleCall + 4))
    (bank : Installed os.profile a.b m (bytes s.mem) (dataSlots record n (staged a)))
    (head : HeadReg s off) (base : BlockReg s ptr) (amount : Selected s n)
    (dest : DataRecord s record) (field : inside a.b.list (record+24) 8) :
    ∃ t, Path engine os.profile a.b (copySetupLog os.profile a.b record) s t ∧
      CopyArgs a ⟨record+32,ptr+24⟩ n t ∧
      Installed os.profile a.b (Quic.StreamFree.Registered.written m (record+24) (BitVec.ofNat 64 n))
        (bytes t.mem) (copySlots a n) ∧ HeadReg t off ∧ BlockReg t ptr := by
  have g := e.geometry
  let u0 := s
  have p0 : u0.pc = a.b.entry+384 := act.pc
  have r25 : reg u0 25 = record := dest
  have r24 : reg u0 24 = BitVec.ofNat 64 n := amount
  have r0 := at_inst384 (s := u0) e act.frame act.live p0 (act.frame.write e _ _ (by rw [r25];exact .inr (.inl field)))
  let u1 := inst384 u0
  change Path engine os.profile a.b [⟨a.b.entry+384,4,[(.write,reg u0 25+24,8)]⟩] u0 u1 at r0
  rw [r25] at r0
  have p1 : u1.pc = a.b.entry+388 := by
    change u0.pc+4 = _
    rw [p0,BitVec.add_assoc];rfl
  obtain ⟨frame,store⟩ := store_at e act.frame (t := u1) (w := BitVec.ofNat 64 n)
    (.inr (.inl field)) (by rw [← r25,← r24];rfl)
  have after := bank.writeList g field store
  have r1 := at_inst388 (s := u1) e frame act.live p1
  let u2 := inst388 u1
  change Path engine os.profile a.b [⟨a.b.entry+388,4,[]⟩] u1 u2 at r1
  have p2 : u2.pc = a.b.entry+392 := by
    change u1.pc+4 = _
    rw [p1,BitVec.add_assoc];rfl
  have r2 := at_inst392 (s := u2) e frame act.live p2
  let u3 := inst392 u2
  change Path engine os.profile a.b [⟨a.b.entry+392,4,[]⟩] u2 u3 at r2
  have p3 : u3.pc = a.b.entry+396 := by
    change u2.pc+4 = _
    rw [p2,BitVec.add_assoc];rfl
  have d96 : u3.sp+96 = cell os.profile a.b 96 := by rw [show u3.sp = _ from act.sp];rfl
  have al : u3.spAligned = true := by
    apply Quic.StreamAdvance.ARM64.spAligned_of_mod
    change u3.sp.toNat % 16 = 0
    rw [show u3.sp = _ from act.sp];exact g.fp_aligned
  have wr := g.cellWrite (i := 96) (by cases os <;> decide)
  have access : u3.mem.canWrite (u3.sp+96) 8 = true := frame.write e _ _ (by rw [d96];exact wr)
  have r3 := at_inst396 (s := u3) e frame act.live p3 al access
  let u4 := inst396 u3
  change Path engine os.profile a.b [⟨a.b.entry+396,4,[(.write,u3.sp+96,8)]⟩] u3 u4 at r3
  rw [d96] at r3
  have p4 : u4.pc = a.b.entry+400 := by
    change u3.pc+4 = _
    rw [p3,BitVec.add_assoc];rfl
  obtain ⟨f4,push⟩ := store_at e frame (t := u4) (w := BitVec.ofNat 64 n) wr (by rw [← d96,← r24];rfl)
  have kept := after.push g (i := 96) (by cases os <;> decide) (by decide)
    (by cases os <;> simp [dataSlots,sizeSlots,staged,initialSlots,saved] <;> decide) push
  have r4 := at_inst400 (s := u4) e f4 act.live p4
  let u5 := inst400 u4
  change Path engine os.profile a.b [⟨a.b.entry+400,4,[]⟩] u4 u5 at r4
  have p5 : u5.pc = a.b.entry+404 := by
    change u4.pc+4 = _
    rw [p4,BitVec.add_assoc];rfl
  have slot : countSlot os.profile = 96 := by cases os <;> rfl
  refine ⟨u5,r0.append (r1.append (r2.append (r3.append r4))),
    ⟨⟨f4,p5,act.sp,act.arena,act.actions,act.stream,act.connection,act.freed,act.live,act.vectors,act.platform⟩,
      ?_,?_,?_,amount⟩,?_,head,base⟩
  · exact congrArg (fun v => v+32) r25
  · exact congrArg (fun v => v+24) (show reg s 22 = ptr from base)
  · rw [slot];exact d96
  · rw [copySlots,slot];exact kept

end Quic.StreamTell.ARM64
