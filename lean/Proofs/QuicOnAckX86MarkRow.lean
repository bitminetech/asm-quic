import Proofs.QuicOnAckX86Remember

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

def markLog (b : Buffers) (v : Address) : List Event :=
  [⟨b.entry+300,5,[(.read,v+16,8),(.write,v+16,8)]⟩]

theorem markScope (e : Loaded l a) (data : RowData a.b u v row) :
    Scoped os.profile a.b (markLog a.b v) := by
  have hit := data.hit e.geometry (d := 16) (by decide)
  exact Scoped.cons (e.geometry.observed (d := 300) (by rw [size os];decide) (by decide)
    (pairAccess (x := (.read,v+16,8)) (y := (.write,v+16,8)) (.inl hit) (.inl hit))) .empty

theorem mark (e : Loaded l a) (h : Covered a q k m u z v n row s 300)
    (data : RowData a.b u v row) :
    ∃ t, Path engine os.profile a.b (markLog a.b v) s t ∧
      Walking a q k m (markRow u v row) z v n t 305 := by
  have g := e.geometry
  have act := h.walk.sweep.active
  have hit := data.hit g (d := 16) (by decide)
  let u0 := s
  have p0 : u0.rip = a.b.entry+300 := act.pc
  have val : s.mem.readSize .q (s.regs.rax+16) = row.info := by
    erw [h.walk.ptr,read_word _ _ (subvalid g.state hit)]
    exact (h.walk.sweep.bank.stateWord g hit).trans data.info
  have r0 := at_inst300 (s := u0) e act.frame act.live p0
  let u1 := inst300 u0
  simp [observe,Ea.addr,Ea.offset,Regs.get] at r0
  change Path engine os.profile a.b [⟨u0.rip,5,[(.read,u0.regs.rax+16,8),(.write,u0.regs.rax+16,8)]⟩] u0 u1 at r0
  rw [p0,h.walk.ptr] at r0
  have p1 : u1.rip = a.b.entry+305 := by
    change u0.rip+5 = _
    rw [p0,BitVec.add_assoc];rfl
  obtain ⟨frame,mem⟩ := store_at e act.frame (t := u1) (x := v+16) (w := row.info ||| 4) (.inl hit) (by
    change s.mem.writeSize .q (s.regs.rax+16) ((s.mem.readSize .q (s.regs.rax+16)) ||| 4) = _
    rw [val,h.walk.ptr])
  exact ⟨u1,r0,⟨⟨frame,p1,act.sp,act.arena,act.ranges,act.space,act.count,
      act.connection,act.live,act.direction,act.ambient⟩,h.walk.sweep.bank.update g hit mem⟩,h.walk.ptr,h.walk.left⟩

end Quic.OnAck.X86_64
