import Proofs.QuicOnAckX86Elapsed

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


def ackDelay (q : Request) := if q.space ≠ 2 then 0 else q.delay

structure Sampled (a : Invocation os) (q : Request) (k : SpaceID) (m u : Bytes)
    (z : Evidence) (v : Address) (s : Cpu) (i : Nat) : Prop where
  active : Active a q s i
  bank : Installed os.profile a.b u (bytes s.mem) ((48,v)::localSlots a q k m z)

def placeLatestLog (p : Profile) (b : Buffers) : List Event :=
  [⟨b.entry+604,5,[(.write,cell p b 48,8)]⟩]

theorem placeLatestScope (e : Loaded l a) : Scoped os.profile a.b (placeLatestLog os.profile a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 604)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.write,cell os.profile a.b 48,8)) (.inr (g.frameWord (off := 48) (by cases os <;> decide) (by decide))))) ?_
  exact .empty


theorem placeLatest (e : Loaded l a) (h : Sweep a q k m u z s 604)
    (latest : s.regs.rax = v) :
    ∃ t, Path engine os.profile a.b (placeLatestLog os.profile a.b) s t ∧
      Sampled a q k m u z v t 609 := by
  have g := e.geometry
  have act := h.active
  let u0 := s
  have p0 : u0.rip = a.b.entry+604 := act.pc
  have wr : writes os.profile a.b (cell os.profile a.b 48) 8 :=
    .inr (g.frameWord (by cases os <;> decide) (by decide))
  have sp0 : u0.regs.rsp = a.b.fp os.profile := act.sp
  have r0 := at_inst604 (s := u0) e act.frame act.live p0
  let u1 := inst604 u0
  simp [observe,Ea.addr,Ea.offset,Regs.get] at r0
  change Path engine os.profile a.b [⟨u0.rip,5,[(.write,u0.regs.rsp+48,8)]⟩] u0 u1 at r0
  rw [p0,sp0] at r0
  have p1 : u1.rip = a.b.entry+609 := by
    change u0.rip+5 = _
    rw [p0,BitVec.add_assoc];rfl
  obtain ⟨fr,mem⟩ := store_at e act.frame (s := u0) (t := u1) (w := v) wr (by
    change u0.mem.writeSize .q (u0.regs.rsp+48) s.regs.rax = _
    rw [sp0,latest];rfl)
  have bank := h.bank.push g (i := 48) (w := v)
    (by cases os <;> decide) (by decide) (by unfold localSlots;split <;> simp [stageSlots,saved]) mem
  exact ⟨u1,r0,⟨fr,p1,act.sp,act.arena,act.ranges,act.space,act.count,
      act.connection,act.live,act.direction,act.ambient⟩,bank⟩

end Quic.OnAck.X86_64
