import Proofs.QuicOnAckARM64Staged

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

def advanceLog (b : Buffers) (k : SpaceID) : List Event :=
  [⟨b.entry+160,4,[(.write,k.ptr b+16,8)]⟩]

theorem advanceScope (e : Loaded l a) (k : SpaceID) : Scoped os.profile a.b (advanceLog a.b k) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 160)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.write,k.ptr a.b+16,8)) (.inl (g.priorHit k)))) ?_
  exact .empty

theorem advance (e : Loaded l a) {f : Address}
    (h : Staged a q k m m f s 160) :
    ∃ t, Path engine os.profile a.b (advanceLog a.b k) s t ∧
      Staged a q k m (saveLargest a.b m k) f t 164 := by
  have g := e.geometry
  have act := h.active
  have hit := g.priorHit k
  have p0 : s.pc = a.b.entry+160 := act.pc
  have r0 := at_inst160 e act.frame act.live p0 (act.frame.write e _ _ (by rw [h.ptr];exact .inl hit))
  let t := inst160 s
  change Path engine os.profile a.b [⟨a.b.entry+160,4,[(.write,reg s 26+16,8)]⟩] s t at r0
  rw [h.ptr] at r0
  obtain ⟨frame,mem⟩ := store_at e act.frame (t := t) (x := k.ptr a.b+16)
    (w := largest a.b m) (.inl hit) (by
      change s.mem.write64 (reg s 26+16) (reg s 9) = _
      rw [h.ptr,h.high])
  have pc : t.pc = a.b.entry+164 := by
    change s.pc+4 = _
    rw [p0,BitVec.add_assoc];rfl
  exact ⟨t,r0,⟨frame,pc,act.sp,act.arena,act.ranges,act.space,act.count,
    act.delay,act.connection,act.live,act.vectors,act.platform⟩,
    h.bank.update g hit mem,h.batch,h.ptr,h.high⟩

end Quic.OnAck.ARM64
