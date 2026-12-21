import Proofs.QuicStreamTellX86CopySites
import Proofs.QuicStreamTellMoved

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
def copySetupLog (p : Profile) (b : Buffers) (record : Address) : List Event :=
  [⟨b.entry+393,5,[(.read,cell p b 16,8)]⟩,
   ⟨b.entry+398,5,[(.read,cell p b 8,8)]⟩,
   ⟨b.entry+403,4,[(.write,record+24,8)]⟩,
   ⟨b.entry+407,4,[]⟩,
   ⟨b.entry+411,4,[]⟩,
   ⟨b.entry+415,5,[]⟩]

theorem copySetupScope (e : Loaded l a) {record : Address}
    (field : inside a.b.list (record+24) 8) : Scoped os.profile a.b (copySetupLog os.profile a.b record) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 393)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.read,cell os.profile a.b 16,8)) (show reads os.profile a.b (cell os.profile a.b 16) 8 from .inr (.inr (.inr (g.frameRead (d := 16) (by cases os <;> decide) (by decide))))))) ?_
  refine Scoped.cons (g.observed (d := 398)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.read,cell os.profile a.b 8,8)) (show reads os.profile a.b (cell os.profile a.b 8) 8 from .inr (.inr (.inr (g.frameRead (d := 8) (by cases os <;> decide) (by decide))))))) ?_
  refine Scoped.cons (g.observed (d := 403)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.write,record+24,8)) (show writes os.profile a.b (record+24) 8 from .inr (.inl field)))) ?_
  refine Scoped.cons (g.observed (d := 407)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 411)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 415)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

variable {m : Bytes} {n count : Nat} {x : Segment} {record ptr off : Address}

structure CopyArgs (a : Invocation os) (q : Move) (n : Nat) (s : Cpu) : Prop where
  active : Active a s (callOffset .moveData)
  destination : s.regs.rdi = q.dst
  source : s.regs.rsi = q.src
  size : s.regs.rdx = cell os.profile a.b (countSlot os.profile)
  selected : Selected s n

def copySlots (a : Invocation os) (n : Nat) :=
  (countSlot os.profile,BitVec.ofNat 64 n)::staged a

open Quic.TPWrite.X86_64 (read_word)

theorem setupCopy (e : Loaded l a)
    (act : Active a s (callOffset NoticeSite.data.handleCall + 5))
    (bank : Installed os.profile a.b m (bytes s.mem) (dataSlots record n (staged a)))
    (head : HeadReg s off) (base : BlockReg s ptr) (amount : Selected s n)
    (dest : DataRecord s record) (field : inside a.b.list (record+24) 8) :
    ∃ t, Path engine os.profile a.b (copySetupLog os.profile a.b record) s t ∧
      CopyArgs a ⟨record+32,ptr+24⟩ n t ∧
      Installed os.profile a.b (Quic.StreamFree.Registered.written m (record+24) (BitVec.ofNat 64 n))
        (bytes t.mem) (copySlots a n) ∧ HeadReg t off ∧ BlockReg t ptr := by
  have g := e.geometry
  have p0 : s.rip = a.b.entry+393 := act.pc
  let u0 := s
  have d16 : u0.regs.rsp+16 = cell os.profile a.b 16 := by rw [show u0.regs.rsp = _ from act.sp];rfl
  have d8 : u0.regs.rsp+8 = cell os.profile a.b 8 := by rw [show u0.regs.rsp = _ from act.sp];rfl
  have address : u0.mem.readSize .q (u0.regs.rsp+16) = record := by
    rw [d16,read_word _ _ (g.frameFit (d := 16) (by cases os <;> decide))]
    exact bank.value _ _ List.mem_cons_self
  have length : u0.mem.readSize .q (u0.regs.rsp+8) = BitVec.ofNat 64 n := by
    rw [d8,read_word _ _ (g.frameFit (d := 8) (by cases os <;> decide))]
    exact bank.value _ _ (List.mem_cons_of_mem _ List.mem_cons_self)
  have r0 := at_inst393 (s := u0) e act.frame act.live p0
  let u1 := inst393 u0
  simp [observe,Ea.addr,Ea.offset,Regs.get] at r0
  change Path engine os.profile a.b [⟨u0.rip,5,[(.read,u0.regs.rsp+16,8)]⟩] u0 u1 at r0
  rw [p0,d16] at r0
  have p1 : u1.rip = a.b.entry+398 := by
    change u0.rip+5 = _
    rw [p0,BitVec.add_assoc];rfl
  have r1 := at_inst398 (s := u1) e act.frame act.live p1
  let u2 := inst398 u1
  simp [observe,Ea.addr,Ea.offset,Regs.get] at r1
  change Path engine os.profile a.b [⟨u1.rip,5,[(.read,u0.regs.rsp+8,8)]⟩] u1 u2 at r1
  rw [p1,d8] at r1
  have p2 : u2.rip = a.b.entry+403 := by
    change u1.rip+5 = _
    rw [p1,BitVec.add_assoc];rfl
  have rcx : u2.regs.rcx = record := address
  have rdx : u2.regs.rdx = BitVec.ofNat 64 n := length
  have r2 := at_inst403 (s := u2) e act.frame act.live p2
  let u3 := inst403 u2
  simp [observe,Ea.addr,Ea.offset,Regs.get] at r2
  change Path engine os.profile a.b [⟨u2.rip,4,[(.write,u2.regs.rcx+24,8)]⟩] u2 u3 at r2
  rw [p2,rcx] at r2
  have p3 : u3.rip = a.b.entry+407 := by
    change u2.rip+4 = _
    rw [p2,BitVec.add_assoc];rfl
  obtain ⟨frame,store⟩ := store_at e act.frame (t := u3) (w := BitVec.ofNat 64 n)
    (.inr (.inl field)) (by rw [← rcx,← rdx];rfl)
  have after := bank.writeList g field store
  have r3 := at_inst407 (s := u3) e frame act.live p3
  let u4 := inst407 u3
  change Path engine os.profile a.b [⟨u3.rip,4,[]⟩] u3 u4 at r3
  rw [p3] at r3
  have p4 : u4.rip = a.b.entry+411 := by
    change u3.rip+4 = _
    rw [p3,BitVec.add_assoc];rfl
  have r4 := at_inst411 (s := u4) e frame act.live p4
  let u5 := inst411 u4
  change Path engine os.profile a.b [⟨u4.rip,4,[]⟩] u4 u5 at r4
  rw [p4] at r4
  have p5 : u5.rip = a.b.entry+415 := by
    change u4.rip+4 = _
    rw [p4,BitVec.add_assoc];rfl
  have r5 := at_inst415 (s := u5) e frame act.live p5
  let u6 := inst415 u5
  change Path engine os.profile a.b [⟨u5.rip,5,[]⟩] u5 u6 at r5
  rw [p5] at r5
  have p6 : u6.rip = a.b.entry+420 := by
    change u5.rip+5 = _
    rw [p5,BitVec.add_assoc];rfl
  refine ⟨u6,r0.append (r1.append (r2.append (r3.append (r4.append r5)))),
    ⟨⟨frame,p6,act.sp,act.arena,act.actions,act.stream,act.connection,act.live,act.direction,act.ambient⟩,
      ?_,?_,?_,trivial⟩,?_,head,base⟩
  · exact congrArg (fun v => v+32) rcx
  · exact congrArg (fun v => v+24) (show s.regs.r13 = ptr from base)
  · rw [show countSlot os.profile = 8 by cases os <;> rfl];exact d8
  · have slots : copySlots a n = (8,BitVec.ofNat 64 n)::staged a := by cases os <;> rfl
    rw [slots]
    exact after.forget (fun _ h => List.mem_cons_of_mem _ h)

end Quic.StreamTell.X86_64
