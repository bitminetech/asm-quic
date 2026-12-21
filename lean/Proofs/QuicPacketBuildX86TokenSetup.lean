import Proofs.QuicPacketBuildX86TokenTest

namespace Quic.PacketBuild.X86_64
open X86
open Quic.Baseline Quic.PacketBuild.Registered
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

open Quic.StreamFree.Registered (wordAt)
open Quic.TPWrite.X86_64 (read_word)
variable {n : Nat}

open Quic.StreamFrame.Registered (ByteWrite)

def tokenSetupLog (p : Profile) (b : Buffers) : List Event :=
  [⟨b.entry+332,3,[]⟩,
   ⟨b.entry+335,7,[(.read,b.connection+328,8)]⟩,
   ⟨b.entry+342,3,[]⟩,
   ⟨b.entry+345,5,[(.read,cell p b 16,8)]⟩,
   ⟨b.entry+350,3,[]⟩]

theorem tokenSetupScope (e : Loaded l a) : Scoped os.profile a.b (tokenSetupLog os.profile a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 332)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 335)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.read,a.b.connection+328,8)) (show reads os.profile a.b (a.b.connection+328) 8 from .inl (g.connectionRead (i := 328) (by decide))))) ?_
  refine Scoped.cons (g.observed (d := 342)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 345)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.read,cell os.profile a.b 16,8)) (g.slotRead (i := 16) (by cases os <;> decide)))) ?_
  refine Scoped.cons (g.observed (d := 350)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

theorem tokenSetup (e : Loaded l a) (c : NeedToken a s) :
    ∃ t, Path engine os.profile a.b (tokenSetupLog os.profile a.b) s t ∧
      ReadyMove a t .token (tokenMove a.b) (kept a) (sizedBytes a.b (bytes a.initial.mem)) := by
  have g := e.geometry
  have h := c.active
  have hit : inside a.b.state (a.b.connection+328) 8 := g.connectionRead (i := 328) (by decide)
  have fit : (a.b.connection+328).toNat+8 ≤ 2^64 := subvalid g.state hit
  have loc : s.regs.rbx+328 = a.b.connection+328 := by rw [h.connection]
  have value : s.mem.readSize .q (s.regs.rbx+328) = BitVec.ofNat 64 a.b.tokenOffset := by
    rw [loc,read_word _ _ fit]
    exact c.placed.tokenOffset g e.fields (read_word _ _ fit)
  obtain ⟨v,hv,bank⟩ := c.placed.written
  have cell16 : s.regs.rsp+16 = cell os.profile a.b 16 := by rw [h.sp];rfl
  have cnt : s.mem.readSize .q (s.regs.rsp+16) = BitVec.ofNat 64 (retryCount a.b) := by
    rw [cell16,read_word _ _ (bank.cellValid g List.mem_cons_self)]
    exact bank.value _ _ List.mem_cons_self
  have p0 : s.rip = a.b.entry+332 := h.pc
  let u1 := inst332 s
  have r0 := at_inst332 (s := s) e h.frame h.live p0
  change Path engine os.profile a.b [⟨s.rip,3,[]⟩] s u1 at r0
  rw [p0] at r0
  have p1 : u1.rip = a.b.entry+335 := by
    change s.rip+3 = _
    rw [p0,BitVec.add_assoc];rfl
  let u2 := inst335 u1
  have r1 := at_inst335 (s := u1) e h.frame h.live p1
  simp [observe,Ea.addr,Ea.offset,Regs.get] at r1
  change Path engine os.profile a.b [⟨u1.rip,7,[(.read,s.regs.rbx+328,8)]⟩] u1 u2 at r1
  rw [p1,loc] at r1
  have p2 : u2.rip = a.b.entry+342 := by
    change u1.rip+7 = _
    rw [p1,BitVec.add_assoc];rfl
  let u3 := inst342 u2
  have r2 := at_inst342 (s := u2) e h.frame h.live p2
  change Path engine os.profile a.b [⟨u2.rip,3,[]⟩] u2 u3 at r2
  rw [p2] at r2
  have p3 : u3.rip = a.b.entry+345 := by
    change u2.rip+3 = _
    rw [p2,BitVec.add_assoc];rfl
  let u4 := inst345 u3
  have r3 := at_inst345 (s := u3) e h.frame h.live p3
  simp [observe,Ea.addr,Ea.offset,Regs.get] at r3
  change Path engine os.profile a.b [⟨u3.rip,5,[(.read,s.regs.rsp+16,8)]⟩] u3 u4 at r3
  rw [p3,cell16] at r3
  have p4 : u4.rip = a.b.entry+350 := by
    change u3.rip+5 = _
    rw [p3,BitVec.add_assoc];rfl
  let u5 := inst350 u4
  have r4 := at_inst350 (s := u4) e h.frame h.live p4
  change Path engine os.profile a.b [⟨u4.rip,3,[]⟩] u4 u5 at r4
  rw [p4] at r4
  have p5 : u5.rip = a.b.entry+353 := by
    change u4.rip+3 = _
    rw [p4,BitVec.add_assoc];rfl
  refine ⟨u5,r0.append (r1.append (r2.append (r3.append (r4)))),⟨h.frame,p5,h.sp,h.arena,h.packet,h.space,h.connection,h.cursor,h.output,h.live,h.direction,h.ambient⟩,c.placed.drop,c.dst,?_,cnt⟩
  change s.mem.readSize .q (s.regs.rbx+328)+s.regs.r15 = a.b.token
  rw [value,h.arena,BitVec.add_comm];rfl

end Quic.PacketBuild.X86_64
