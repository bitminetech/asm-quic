import Proofs.QuicOnAckARM64FilterSent
import Proofs.QuicOnAckARM64ReceiptFlags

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

def anyAckLog (b : Buffers) : List Event :=
  [⟨b.entry+440,4,[]⟩]

theorem anyAckScope (e : Loaded l a) : Scoped os.profile a.b (anyAckLog a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 440)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

theorem anyAck (e : Loaded l a) (h : Pending a q k m u z v n row s 440) :
    ∃ t, Path engine os.profile a.b (anyAckLog a.b) s t ∧
      Pending a q k m u (z.add 1) v n row t 444 := by
  have act := h.1.cursor.sweep.active
  let u0 := s
  have p0 : u0.pc = a.b.entry+440 := act.pc
  have r0 := at_inst440 (s := u0) e act.frame act.live p0
  let u1 := inst440 u0
  change Path engine os.profile a.b [⟨a.b.entry+440,4,[]⟩] u0 u1 at r0
  have p1 : u1.pc = a.b.entry+444 := by
    change u0.pc+4 = _
    rw [p0,BitVec.add_assoc];rfl
  refine ⟨u1,r0,⟨⟨⟨⟨act.frame,p1,act.sp,act.arena,act.ranges,act.space,act.count,
      act.delay,act.connection,act.live,act.vectors,act.platform⟩,h.1.cursor.sweep.bank,?_,h.1.cursor.sweep.selected⟩,h.1.cursor.index⟩,h.1.ptr,h.1.info⟩,h.2⟩
  change reg s 25 ||| 1 = _
  rw [h.1.cursor.sweep.batch];rfl

def elicitingAckLog (b : Buffers) : List Event :=
  [⟨b.entry+456,4,[]⟩]

theorem elicitingAckScope (e : Loaded l a) : Scoped os.profile a.b (elicitingAckLog a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 456)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

theorem elicitingAck (e : Loaded l a) (h : Pending a q k m u z v n row s 456) :
    ∃ t, Path engine os.profile a.b (elicitingAckLog a.b) s t ∧
      Pending a q k m u (z.add 2) v n row t 460 := by
  have act := h.1.cursor.sweep.active
  let u0 := s
  have p0 : u0.pc = a.b.entry+456 := act.pc
  have r0 := at_inst456 (s := u0) e act.frame act.live p0
  let u1 := inst456 u0
  change Path engine os.profile a.b [⟨a.b.entry+456,4,[]⟩] u0 u1 at r0
  have p1 : u1.pc = a.b.entry+460 := by
    change u0.pc+4 = _
    rw [p0,BitVec.add_assoc];rfl
  refine ⟨u1,r0,⟨⟨⟨⟨act.frame,p1,act.sp,act.arena,act.ranges,act.space,act.count,
      act.delay,act.connection,act.live,act.vectors,act.platform⟩,h.1.cursor.sweep.bank,?_,h.1.cursor.sweep.selected⟩,h.1.cursor.index⟩,h.1.ptr,h.1.info⟩,h.2⟩
  change reg s 25 ||| 2 = _
  rw [h.1.cursor.sweep.batch];rfl

def topAckLog (b : Buffers) : List Event :=
  [⟨b.entry+472,4,[]⟩]

theorem topAckScope (e : Loaded l a) : Scoped os.profile a.b (topAckLog a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 472)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

theorem topAck (e : Loaded l a) (h : Pending a q k m u z v n row s 472) :
    ∃ t, Path engine os.profile a.b (topAckLog a.b) s t ∧
      Pending a q k m u (z.add 4) v n row t 476 := by
  have act := h.1.cursor.sweep.active
  let u0 := s
  have p0 : u0.pc = a.b.entry+472 := act.pc
  have r0 := at_inst472 (s := u0) e act.frame act.live p0
  let u1 := inst472 u0
  change Path engine os.profile a.b [⟨a.b.entry+472,4,[]⟩] u0 u1 at r0
  have p1 : u1.pc = a.b.entry+476 := by
    change u0.pc+4 = _
    rw [p0,BitVec.add_assoc];rfl
  refine ⟨u1,r0,⟨⟨⟨⟨act.frame,p1,act.sp,act.arena,act.ranges,act.space,act.count,
      act.delay,act.connection,act.live,act.vectors,act.platform⟩,h.1.cursor.sweep.bank,?_,h.1.cursor.sweep.selected⟩,h.1.cursor.index⟩,h.1.ptr,h.1.info⟩,h.2⟩
  change reg s 25 ||| 4 = _
  rw [h.1.cursor.sweep.batch];rfl

end Quic.OnAck.ARM64
