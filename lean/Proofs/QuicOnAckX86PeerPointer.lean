import Proofs.QuicOnAckX86AskPeer
import Proofs.QuicOnAckX86Compare

namespace Quic.OnAck.X86_64
open X86
open Quic.Baseline Quic.OnAck.Registered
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

open Quic.TPWrite.X86_64 (read_word)
open Quic.StreamFree.Registered (wordAt written)
variable {n : Nat} {slots : List (Nat × Address)} {t : Cpu}

variable {q : Request} {u : Bytes} {k : SpaceID} {z : Evidence}

structure Late (a : Invocation os) (q : Request) (m : Bytes) (s : Cpu) (i : Nat) : Prop where
  active : Active a q s i
  bank : Installed os.profile a.b m (bytes s.mem) (saved a.initial)

theorem Sweep.late (h : Sweep a q k m u z s i) : Late a q u s i :=
  ⟨h.active,h.savedBank⟩

def peerPointerLog (p : Profile) (b : Buffers) : List Event :=
  [⟨b.entry+885,5,[(.read,cell p b 104,8)]⟩,
   ⟨b.entry+890,4,[]⟩]

theorem peerPointerScope (e : Loaded l a) : Scoped os.profile a.b (peerPointerLog os.profile a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 885)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.read,cell os.profile a.b 104,8)) (.inr (.inr (.inr (Quic.StreamFree.Registered.subinside (Geometry.scratchStack os.profile a.b) (g.frameWord (off := 104) (by cases os <;> decide) (by decide)))))))) ?_
  refine Scoped.cons (g.observed (d := 890)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty


theorem peerPointer (e : Loaded l a) (act : Active a q s 885)
    (bank : Installed os.profile a.b u (bytes s.mem) ((104,SpaceID.evidence.offset)::saved a.initial)) :
    ∃ t, Path engine os.profile a.b (peerPointerLog os.profile a.b) s t ∧
      Late a q u t 894 ∧ t.regs.rax = (SpaceID.evidence.ptr a.b) := by
  have g := e.geometry
  have loc := g.frameWord (off := 104) (w := 8) (by cases os <;> decide) (by decide)
  have fit0 := subvalid g.scratch loc
  have val0 : s.mem.readSize .q (s.regs.rsp+104) = SpaceID.evidence.offset := by
    erw [act.sp,read_word _ _ fit0]
    exact bank.value _ _ List.mem_cons_self
  let u0 := s
  have p0 : u0.rip = a.b.entry+885 := act.pc
  have r0 := at_inst885 (s := u0) e act.frame act.live p0
  let u1 := inst885 u0
  simp [observe,Ea.addr,Ea.offset,Regs.get] at r0
  change Path engine os.profile a.b [⟨u0.rip,5,[(.read,u0.regs.rsp+104,8)]⟩] u0 u1 at r0
  rw [p0,act.sp] at r0
  have p1 : u1.rip = a.b.entry+890 := by
    change u0.rip+5 = _
    rw [p0,BitVec.add_assoc];rfl
  have r1 := at_inst890 (s := u1) e act.frame act.live p1
  let u2 := inst890 u1
  change Path engine os.profile a.b [⟨u1.rip,4,[]⟩] u1 u2 at r1
  rw [p1] at r1
  have p2 : u2.rip = a.b.entry+894 := by
    change u1.rip+4 = _
    rw [p1,BitVec.add_assoc];rfl
  refine ⟨u2,r0.append r1,⟨⟨act.frame,p2,act.sp,act.arena,act.ranges,act.space,act.count,
    act.connection,act.live,act.direction,act.ambient⟩,bank.drop⟩,?_⟩
  change s.regs.rbx+s.mem.readSize .q (s.regs.rsp+104) = _
  rw [act.connection,val0];rfl

end Quic.OnAck.X86_64
