import Proofs.QuicOnAckX86Staged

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

def advanceLog (b : Buffers) (k : SpaceID) : List Event :=
  [⟨b.entry+162,4,[(.write,k.ptr b+16,8)]⟩]

theorem advanceScope (e : Loaded l a) (k : SpaceID) : Scoped os.profile a.b (advanceLog a.b k) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 162)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.write,k.ptr a.b+16,8)) (.inl (g.priorHit k)))) ?_
  exact .empty

theorem advance (e : Loaded l a) {f : Address}
    (h : Staged a q k m m f s 162) :
    ∃ t, Path engine os.profile a.b (advanceLog a.b k) s t ∧
      Staged a q k m (saveLargest a.b m k) f t 166 := by
  have g := e.geometry
  have act := h.active
  have hit := g.priorHit k
  have p0 : s.rip = a.b.entry+162 := act.pc
  have r0 := at_inst162 e act.frame act.live p0
  let t := inst162 s
  simp [observe,Ea.addr,Ea.offset,Regs.get] at r0
  change Path engine os.profile a.b [⟨s.rip,4,[(.write,s.regs.rax+16,8)]⟩] s t at r0
  rw [p0,h.ptr] at r0
  obtain ⟨frame,mem⟩ := store_at e act.frame (t := t) (x := k.ptr a.b+16)
    (w := largest a.b m) (.inl hit) (by
      change s.mem.writeSize .q (s.regs.rax+16) (s.regs.rcx) = _
      rw [h.ptr,h.high])
  have pc : t.rip = a.b.entry+166 := by
    change s.rip+4 = _
    rw [p0,BitVec.add_assoc];rfl
  exact ⟨t,r0,⟨frame,pc,act.sp,act.arena,act.ranges,act.space,act.count,
    act.connection,act.live,act.direction,act.ambient⟩,
    h.bank.update g hit mem,h.ptr,h.high⟩

end Quic.OnAck.X86_64
