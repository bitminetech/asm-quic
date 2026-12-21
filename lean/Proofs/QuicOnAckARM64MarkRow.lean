import Proofs.QuicOnAckARM64Remember

namespace Quic.OnAck.ARM64
open Quic.Baseline Quic.OnAck.Registered
open Quic.Put24.Contract (Load Profile)
open Quic.HeapFree.Registered (Event)
open Quic.HeapAlloc (Bytes)

set_option maxRecDepth 50000
set_option maxHeartbeats 5000000

variable {os : OS} {l : Load os.profile} {a : Invocation os}

open Quic.TPWrite.ARM64 (read_word)
open Quic.StreamFree.Registered (subvalid)

open Arm64
variable {s : Arm64.State}


open Quic.StreamFree.Registered (wordAt)
variable {q : Request} {k : SpaceID} {m : Bytes}

variable {u : Bytes} {z : Evidence} {v n : Address} {row : Receipt} {rs : List Range}

def markLog (b : Buffers) (v : Address) : List Event :=
  [⟨b.entry+300,4,[]⟩,
   ⟨b.entry+304,4,[(.write,v+16,8)]⟩]

theorem markScope (e : Loaded l a) (data : RowData a.b u v row) : Scoped os.profile a.b (markLog a.b v) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 300)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 304)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.write,v+16,8)) (.inl (data.hit g (d := 16) (by decide))))) ?_
  exact .empty

theorem mark (e : Loaded l a) (h : Covered a q k m u z v n row s 300)
    (data : RowData a.b u v row) :
    ∃ t, Path engine os.profile a.b (markLog a.b v) s t ∧
      Walking a q k m (markRow u v row) z v n t 308 := by
  have g := e.geometry
  have act := h.walk.sweep.active
  have hit := data.hit g (d := 16) (by decide)
  let u0 := s
  have p0 : u0.pc = a.b.entry+300 := act.pc
  have val : reg s 11 = row.info := h.info
  have r0 := at_inst300 (s := u0) e act.frame act.live p0
  let u1 := inst300 u0
  change Path engine os.profile a.b [⟨a.b.entry+300,4,[]⟩] u0 u1 at r0
  have p1 : u1.pc = a.b.entry+304 := by
    change u0.pc+4 = _
    rw [p0,BitVec.add_assoc];rfl
  have ptr : reg u1 9 = v := h.walk.ptr
  have r1 := at_inst304 (s := u1) e act.frame act.live p1 (act.frame.write e _ _ (by rw [ptr];exact .inl hit))
  let u2 := inst304 u1
  change Path engine os.profile a.b [⟨a.b.entry+304,4,[(.write,reg u1 9+16,8)]⟩] u1 u2 at r1
  rw [ptr] at r1
  have p2 : u2.pc = a.b.entry+308 := by
    change u1.pc+4 = _
    rw [p1,BitVec.add_assoc];rfl
  obtain ⟨frame,mem⟩ := store_at e act.frame (t := u2) (x := v+16) (w := row.info ||| 4) (.inl hit) (by
    change s.mem.write64 (reg s 9+16) ((reg s 11) ||| 4) = _
    rw [val,h.walk.ptr])
  exact ⟨u2,r0.append r1,⟨⟨frame,p2,act.sp,act.arena,act.ranges,act.space,act.count,
      act.delay,act.connection,act.live,act.vectors,act.platform⟩,h.walk.sweep.bank.update g hit mem,h.walk.sweep.batch,h.walk.sweep.selected⟩,h.walk.ptr,h.walk.left⟩

end Quic.OnAck.ARM64
