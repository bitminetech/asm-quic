import Proofs.QuicOnAckARM64RecordFlag
import Proofs.QuicOnAckARM64Flight

namespace Quic.OnAck.ARM64
open Quic.Baseline Quic.OnAck.Registered
open Quic.Put24.Contract (Load Profile)
open Quic.HeapFree.Registered (Event)
open Quic.HeapAlloc (Bytes)

set_option maxRecDepth 71200
set_option maxHeartbeats 7120000

variable {os : OS} {l : Load os.profile} {a : Invocation os}

open Quic.TPWrite.ARM64 (read_word)
open Quic.StreamFree.Registered (subvalid)

open Arm64
variable {s : Arm64.State}


open Quic.StreamFree.Registered (wordAt)
variable {q : Request} {k : SpaceID} {m : Bytes}

variable {u : Bytes} {z : Evidence} {v n : Address} {row : Receipt} {rs : List Range}

def clearBatchLog (b : Buffers) (v : Address) : List Event :=
  [⟨b.entry+704,4,[]⟩,
   ⟨b.entry+708,4,[(.write,v+16,8)]⟩]

theorem clearBatchScope (e : Loaded l a) (data : RowData a.b u v row) : Scoped os.profile a.b (clearBatchLog a.b v) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 704)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 708)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.write,v+16,8)) (.inl (data.hit g (d := 16) (by decide))))) ?_
  exact .empty

theorem clearBatch (e : Loaded l a) (h : Indexed a q k m u z n s 704)
    (pointer : reg s 0 = v) (source : reg s 9 = row.info)
    (data : RowData a.b u v row) :
    ∃ t, Path engine os.profile a.b (clearBatchLog a.b v) s t ∧
      Indexed a q k m (Quic.StreamFree.Registered.written u (v+16) (row.info &&& 0xfffffffff7ffffff)) z n t 712 ∧
      reg t 0 = v ∧ reg t 9 = row.info := by
  have g := e.geometry
  have act := h.sweep.active
  have hit := data.hit g (d := 16) (by decide)
  let u0 := s
  have p0 : u0.pc = a.b.entry+704 := act.pc
  have val : reg s 9 = row.info := source
  have r0 := at_inst704 (s := u0) e act.frame act.live p0
  let u1 := inst704 u0
  change Path engine os.profile a.b [⟨a.b.entry+704,4,[]⟩] u0 u1 at r0
  have p1 : u1.pc = a.b.entry+708 := by
    change u0.pc+4 = _
    rw [p0,BitVec.add_assoc];rfl
  have ptr : reg u1 0 = v := pointer
  have r1 := at_inst708 (s := u1) e act.frame act.live p1 (act.frame.write e _ _ (by rw [ptr];exact .inl hit))
  let u2 := inst708 u1
  change Path engine os.profile a.b [⟨a.b.entry+708,4,[(.write,reg u1 0+16,8)]⟩] u1 u2 at r1
  rw [ptr] at r1
  have p2 : u2.pc = a.b.entry+712 := by
    change u1.pc+4 = _
    rw [p1,BitVec.add_assoc];rfl
  obtain ⟨frame,mem⟩ := store_at e act.frame (t := u2) (x := v+16) (w := row.info &&& 0xfffffffff7ffffff) (.inl hit) (by
    change s.mem.write64 (reg s 0+16) ((reg s 9) &&& 0xfffffffff7ffffff) = _
    rw [val,pointer])
  exact ⟨u2,r0.append r1,⟨⟨⟨frame,p2,act.sp,act.arena,act.ranges,act.space,act.count,
      act.delay,act.connection,act.live,act.vectors,act.platform⟩,h.sweep.bank.update g hit mem,h.sweep.batch,h.sweep.selected⟩,h.index⟩,pointer,source⟩

end Quic.OnAck.ARM64
