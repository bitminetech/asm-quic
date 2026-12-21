import Proofs.QuicOnAckX86InspectRecord
import Proofs.QuicOnAckX86RemoveSites

namespace Quic.OnAck.X86_64
open X86
open Quic.Baseline Quic.OnAck.Registered
open Quic.Put24.Contract (Load Profile)
open Quic.HeapFree.Registered (Event)
open Quic.HeapAlloc (Bytes)

set_option maxRecDepth 50000
set_option maxHeartbeats 7000000

variable {os : OS} {l : Load os.profile} {a : Invocation os}

open Quic.TPWrite.X86_64 (read_word)
open Quic.StreamFree.Registered (subvalid)

variable {s : Cpu}


open Quic.StreamFree.Registered (wordAt)
variable {q : Request} {k : SpaceID} {m : Bytes}

variable {u : Bytes} {z : Evidence} {v n : Address} {row : Receipt} {rs : List Range}

private theorem offset_cancel (x y : Address) : (x+y)-x = y := by
  rw [BitVec.add_comm,BitVec.add_sub_cancel]

def offsetsLog (b : Buffers) : List Event :=
  [⟨b.entry+513,3,[]⟩,
   ⟨b.entry+516,3,[]⟩,
   ⟨b.entry+519,3,[]⟩]

theorem offsetsScope (e : Loaded l a) : Scoped os.profile a.b (offsetsLog a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 513)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 516)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 519)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

theorem offsets (e : Loaded l a) (h : Indexed a q k m u z n s 513)
    (ptr : s.regs.rax = (a.b.arena+v)) :
    ∃ t, Path engine os.profile a.b (offsetsLog a.b) s t ∧
      Indexed a q k m u z n t 522 ∧ t.regs.rcx = (BitVec.ofNat 64 a.b.conn) ∧
      t.regs.rax = v := by
  have act := h.sweep.active
  let u0 := s
  have p0 : u0.rip = a.b.entry+513 := act.pc
  have r0 := at_inst513 (s := u0) e act.frame act.live p0
  let u1 := inst513 u0
  change Path engine os.profile a.b [⟨u0.rip,3,[]⟩] u0 u1 at r0
  rw [p0] at r0
  have p1 : u1.rip = a.b.entry+516 := by
    change u0.rip+3 = _
    rw [p0,BitVec.add_assoc];rfl
  have r1 := at_inst516 (s := u1) e act.frame act.live p1
  let u2 := inst516 u1
  change Path engine os.profile a.b [⟨u1.rip,3,[]⟩] u1 u2 at r1
  rw [p1] at r1
  have p2 : u2.rip = a.b.entry+519 := by
    change u1.rip+3 = _
    rw [p1,BitVec.add_assoc];rfl
  have r2 := at_inst519 (s := u2) e act.frame act.live p2
  let u3 := inst519 u2
  change Path engine os.profile a.b [⟨u2.rip,3,[]⟩] u2 u3 at r2
  rw [p2] at r2
  have p3 : u3.rip = a.b.entry+522 := by
    change u2.rip+3 = _
    rw [p2,BitVec.add_assoc];rfl
  refine ⟨u3,r0.append (r1.append (r2)),⟨⟨⟨act.frame,p3,act.sp,act.arena,act.ranges,act.space,act.count,
      act.connection,act.live,act.direction,act.ambient⟩,h.sweep.bank⟩,h.index⟩,?_,?_⟩
  · change s.regs.rbx-s.regs.r15 = _
    rw [act.connection,act.arena]
    exact offset_cancel _ _
  · change s.regs.rax-s.regs.r15 = _
    rw [ptr,act.arena,offset_cancel]

end Quic.OnAck.X86_64
