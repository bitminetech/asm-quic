import Proofs.QuicOnAckARM64Flight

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

def setBatchLog (b : Buffers) (v : Address) : List Event :=
  [⟨b.entry+492,4,[]⟩,
   ⟨b.entry+496,4,[(.write,v+16,8)]⟩]

theorem setBatchScope (e : Loaded l a) (data : RowData a.b u v row) : Scoped os.profile a.b (setBatchLog a.b v) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 492)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 496)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.write,v+16,8)) (.inl (data.hit g (d := 16) (by decide))))) ?_
  exact .empty

theorem setBatch (e : Loaded l a) (h : Candidate a q k m u z v n row s 492)
    (data : RowData a.b u v row) :
    ∃ t, Path engine os.profile a.b (setBatchLog a.b v) s t ∧
      Indexed a q k m (Quic.StreamFree.Registered.written u (v+16) (row.info ||| 134217728)) z n t 500 ∧
      reg t 0 = v := by
  have g := e.geometry
  have act := h.cursor.sweep.active
  have hit := data.hit g (d := 16) (by decide)
  let u0 := s
  have p0 : u0.pc = a.b.entry+492 := act.pc
  have val : reg s 9 = row.info := h.info
  have r0 := at_inst492 (s := u0) e act.frame act.live p0
  let u1 := inst492 u0
  change Path engine os.profile a.b [⟨a.b.entry+492,4,[]⟩] u0 u1 at r0
  have p1 : u1.pc = a.b.entry+496 := by
    change u0.pc+4 = _
    rw [p0,BitVec.add_assoc];rfl
  have ptr : reg u1 0 = v := h.ptr
  have r1 := at_inst496 (s := u1) e act.frame act.live p1 (act.frame.write e _ _ (by rw [ptr];exact .inl hit))
  let u2 := inst496 u1
  change Path engine os.profile a.b [⟨a.b.entry+496,4,[(.write,reg u1 0+16,8)]⟩] u1 u2 at r1
  rw [ptr] at r1
  have p2 : u2.pc = a.b.entry+500 := by
    change u1.pc+4 = _
    rw [p1,BitVec.add_assoc];rfl
  obtain ⟨frame,mem⟩ := store_at e act.frame (t := u2) (x := v+16) (w := row.info ||| 134217728) (.inl hit) (by
    change s.mem.write64 (reg s 0+16) ((reg s 9) ||| 134217728) = _
    rw [val,h.ptr])
  exact ⟨u2,r0.append r1,⟨⟨⟨frame,p2,act.sp,act.arena,act.ranges,act.space,act.count,
      act.delay,act.connection,act.live,act.vectors,act.platform⟩,h.cursor.sweep.bank.update g hit mem,h.cursor.sweep.batch,h.cursor.sweep.selected⟩,h.cursor.index⟩,h.ptr⟩

end Quic.OnAck.ARM64
