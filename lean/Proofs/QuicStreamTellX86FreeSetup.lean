import Proofs.QuicStreamTellX86Unlink
import Proofs.QuicStreamTellRetained

namespace Quic.StreamTell.X86_64
open X86
open Quic.Baseline Quic.StreamTell.Registered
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

variable {j : NoticeSite} {slots : List (Nat × Address)}

variable {q : Request} {state : Quic.StreamTell.State} {t : Cpu} {es : RoomLog}

open Quic.StreamFree.Registered (wordAt)

variable {x : Segment} {xs : List Segment}

variable {inner : Load os.profile} {n count : Nat}

def freeSetupLog (p : Profile) (b : Buffers) : List Event :=
  [⟨b.entry+464,3,[]⟩,
   ⟨b.entry+467,5,[(.write,cell p b 48,8)]⟩,
   ⟨b.entry+472,5,[]⟩,
   ⟨b.entry+477,3,[]⟩]

theorem freeSetupScope (e : Loaded l a) : Scoped os.profile a.b (freeSetupLog os.profile a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 464)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 467)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.write,cell os.profile a.b 48,8)) (g.cellWrite (i := 48) (by cases os <;> decide)))) ?_
  refine Scoped.cons (g.observed (d := 472)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 477)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

theorem setupFree (e : Loaded l a) (act : Active a s 464)
    (bank : Installed os.profile a.b m (bytes s.mem) (staged a))
    (head : HeadReg s (BitVec.ofNat 64 x.block)) :
    ∃ t, Path engine os.profile a.b (freeSetupLog os.profile a.b) s t ∧
      Active a t (callOffset .releaseBlock) ∧
      Installed os.profile a.b m (bytes t.mem) (freeSlots a x.block) ∧
      t.regs.rdi = a.b.arena ∧
      t.regs.rsi = cell os.profile a.b (releaseSlot os.profile) := by
  have g := e.geometry
  let u0 := s
  have p0 : u0.rip = a.b.entry+464 := act.pc
  have r0 := at_inst464 (s := u0) e act.frame act.live p0
  let u1 := inst464 u0
  change Path engine os.profile a.b [⟨u0.rip,3,[]⟩] u0 u1 at r0
  rw [p0] at r0
  have p1 : u1.rip = a.b.entry+467 := by
    change u0.rip+3 = _
    rw [p0,BitVec.add_assoc];rfl
  have delta : u1.regs.rsp+48 = cell os.profile a.b 48 := by rw [show u1.regs.rsp = _ from act.sp];rfl
  have wr := g.cellWrite (i := 48) (by cases os <;> decide)
  have value : u1.regs.rdi = BitVec.ofNat 64 x.block := head
  have r1 := at_inst467 (s := u1) e act.frame act.live p1
  let u2 := inst467 u1
  simp [observe,Ea.addr,Ea.offset,Regs.get] at r1
  change Path engine os.profile a.b [⟨u1.rip,5,[(.write,u1.regs.rsp+48,8)]⟩] u1 u2 at r1
  rw [p1,delta] at r1
  have p2 : u2.rip = a.b.entry+472 := by
    change u1.rip+5 = _
    rw [p1,BitVec.add_assoc];rfl
  obtain ⟨frame,push⟩ := store_at e act.frame (t := u2) (w := BitVec.ofNat 64 x.block) wr
    (by rw [← delta,← value];rfl)
  have ready := bank.push g (i := 48) (by cases os <;> decide) (by decide)
    (by cases os <;> simp [staged,initialSlots,saved] <;> decide) push
  have r2 := at_inst472 (s := u2) e frame act.live p2
  let u3 := inst472 u2
  change Path engine os.profile a.b [⟨u2.rip,5,[]⟩] u2 u3 at r2
  rw [p2] at r2
  have p3 : u3.rip = a.b.entry+477 := by
    change u2.rip+5 = _
    rw [p2,BitVec.add_assoc];rfl
  have r3 := at_inst477 (s := u3) e frame act.live p3
  let u4 := inst477 u3
  change Path engine os.profile a.b [⟨u3.rip,3,[]⟩] u3 u4 at r3
  rw [p3] at r3
  have p4 : u4.rip = a.b.entry+480 := by
    change u3.rip+3 = _
    rw [p3,BitVec.add_assoc];rfl
  have slot : releaseSlot os.profile = 48 := by cases os <;> rfl
  refine ⟨u4,r0.append (r1.append (r2.append r3)),
    ⟨frame,p4,act.sp,act.arena,act.actions,act.stream,act.connection,
      act.live,act.direction,act.ambient⟩,
    ?_,act.arena,?_⟩
  · rw [freeSlots,slot];exact ready
  · rw [slot];exact delta

end Quic.StreamTell.X86_64
