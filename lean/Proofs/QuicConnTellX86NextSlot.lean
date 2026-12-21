import Proofs.QuicConnTellX86FindSlot

namespace Quic.ConnTell.X86_64
open X86
open Quic.Baseline Quic.ConnTell.Registered
open Quic.Put24.Contract (Load Profile)
open Quic.HeapFree.Registered (Event)
open Quic.HeapAlloc (Bytes)

set_option maxRecDepth 50000
set_option maxHeartbeats 7000000

variable {os : OS} {l : Load os.profile} {a : Invocation os}

open Quic.TPWrite.X86_64 (read_word)
open Quic.StreamFree.Registered (subvalid)

variable {s : Cpu}

def nextSlotLog (p : Profile) (b : Buffers) (i : Nat) : List Event :=
  [⟨b.entry+343,5,[(.read,scratchAt p b 24,8)]⟩,
   ⟨b.entry+348,4,[]⟩,
   ⟨b.entry+352,4,[(.read,streamPtr b i+24,8)]⟩]

theorem nextSlotScope (e : Loaded l a) {i : Nat} {m : Bytes} {xs : List Stream}
    (data : SlotData a.b m i xs) : Scoped os.profile a.b (nextSlotLog os.profile a.b i) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 343)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.read,scratchAt os.profile a.b 24,8)) (.inr (.inr (.inr (.inr (g.frameRead (outputFit _) (by decide)))))))) ?_
  refine Scoped.cons (g.observed (d := 348)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 352)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.read,streamPtr a.b i+24,8)) (.inl data.read))) ?_
  exact .empty

variable {i : Nat} {xs : List Stream} {m : Bytes} {slots : List (Nat × Address)}

theorem nextSlot (e : Loaded l a) (act : Active a s 343)
    (bank : Installed os.profile a.b m (bytes s.mem) ((sharedOffset os.profile+24,streamWord a.b i)::slots))
    (data : SlotData a.b (bytes s.mem) i xs) :
    ∃ t, Path engine os.profile a.b (nextSlotLog os.profile a.b i) s t ∧
      Active a t 356 ∧ t.regs.rbp = (successor xs) ∧ bytes t.mem = bytes s.mem := by
  have g := e.geometry
  let u0 := s
  have idx := bank.value _ _ List.mem_cons_self
  have addr : s.regs.rsp+56 = cell os.profile a.b (sharedOffset os.profile+24) := by
    rw [act.sp];cases os <;> rfl
  have p0 : u0.rip = a.b.entry+343 := act.pc
  have r0 := at_inst343 (s := u0) e act.frame act.live p0
  let u1 := inst343 u0
  simp [observe,Ea.addr,Ea.offset,Regs.get] at r0
  change Path engine os.profile a.b [⟨u0.rip,5,[(.read,s.regs.rsp+56,8)]⟩] u0 u1 at r0
  rw [p0,addr] at r0
  have p1 : u1.rip = a.b.entry+348 := by
    change u0.rip+5 = _
    rw [p0,BitVec.add_assoc];rfl
  have r1 := at_inst348 (s := u1) e act.frame act.live p1
  let u2 := inst348 u1
  change Path engine os.profile a.b [⟨u1.rip,4,[]⟩] u1 u2 at r1
  rw [p1] at r1
  have p2 : u2.rip = a.b.entry+352 := by
    change u1.rip+4 = _
    rw [p1,BitVec.add_assoc];rfl
  have loc : u2.regs.rax = streamPtr a.b i := by
    change s.regs.r15 + s.mem.readSize .q (s.regs.rsp+56) = _
    rw [act.arena,addr,read_word _ _ (g.frameFit (outputFit _)),idx]
    rfl
  have r2 := at_inst352 (s := u2) e act.frame act.live p2
  let u3 := inst352 u2
  simp [observe,Ea.addr,Ea.offset,Regs.get] at r2
  change Path engine os.profile a.b [⟨u2.rip,4,[(.read,u2.regs.rax+24,8)]⟩] u2 u3 at r2
  rw [p2,loc] at r2
  have p3 : u3.rip = a.b.entry+356 := by
    change u2.rip+4 = _
    rw [p2,BitVec.add_assoc];rfl
  refine ⟨u3,r0.append (r1.append r2),⟨act.frame,p3,act.sp,act.arena,act.actions,act.reserve,
    act.connection,act.live,act.direction,act.ambient⟩,?_,rfl⟩
  change s.mem.readSize .q (u2.regs.rax+24) = _
  rw [loc,read_word _ _ (subvalid g.state data.read),data.link]

end Quic.ConnTell.X86_64
