import Proofs.QuicOnAckARM64Sweep
import Proofs.QuicOnAckARM64ThroughRecord
import Proofs.QuicOnAckARM64LookupSites
import Proofs.QuicOnAckARM64SearchSites
import Proofs.QuicOnAckARM64DetectionSites
import Proofs.QuicOnAckARM64GrowthSites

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

def scanSlots (a : Invocation os) (q : Request) (k : SpaceID) (m : Bytes) (z : Evidence) (_n : Address) :=
  localSlots a q k m z

structure Indexed (a : Invocation os) (q : Request) (k : SpaceID) (m u : Bytes)
    (z : Evidence) (n : Address) (s : Arm64.State) (i : Nat) : Prop where
  sweep : Sweep a q k m u z s i
  index : reg s 24 = n

variable {i : Nat}

theorem Indexed.bank (h : Indexed a q k m u z n s i) (e : Loaded l a) :
    Installed os.profile a.b u (bytes s.mem) (scanSlots a q k m z n) := by
  exact h.sweep.bank

def retireInitLog (b : Buffers) : List Event :=
  [⟨b.entry+320,4,[]⟩]

theorem retireInitScope (e : Loaded l a) : Scoped os.profile a.b (retireInitLog a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 320)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

theorem retireInit (e : Loaded l a) (h : Sweep a q k m u z s 320) :
    ∃ t, Path engine os.profile a.b (retireInitLog a.b) s t ∧
      Indexed a q k m u z 0 t 324 := by
  have act := h.active
  let u0 := s
  have p0 : u0.pc = a.b.entry+320 := act.pc
  have r0 := at_inst320 (s := u0) e act.frame act.live p0
  let u1 := inst320 u0
  change Path engine os.profile a.b [⟨a.b.entry+320,4,[]⟩] u0 u1 at r0
  have p1 : u1.pc = a.b.entry+324 := by
    change u0.pc+4 = _
    rw [p0,BitVec.add_assoc];rfl
  exact ⟨u1,r0,⟨⟨act.frame,p1,act.sp,act.arena,act.ranges,act.space,act.count,
      act.delay,act.connection,act.live,act.vectors,act.platform⟩,h.bank,h.batch,h.selected⟩,rfl⟩

def growthInitLog (b : Buffers) : List Event :=
  [⟨b.entry+640,4,[]⟩]

theorem growthInitScope (e : Loaded l a) : Scoped os.profile a.b (growthInitLog a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 640)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

theorem growthInit (e : Loaded l a) (h : Sweep a q k m u z s 640) :
    ∃ t, Path engine os.profile a.b (growthInitLog a.b) s t ∧
      Indexed a q k m u z 0 t 644 := by
  have act := h.active
  let u0 := s
  have p0 : u0.pc = a.b.entry+640 := act.pc
  have r0 := at_inst640 (s := u0) e act.frame act.live p0
  let u1 := inst640 u0
  change Path engine os.profile a.b [⟨a.b.entry+640,4,[]⟩] u0 u1 at r0
  have p1 : u1.pc = a.b.entry+644 := by
    change u0.pc+4 = _
    rw [p0,BitVec.add_assoc];rfl
  exact ⟨u1,r0,⟨⟨act.frame,p1,act.sp,act.arena,act.ranges,act.space,act.count,
      act.delay,act.connection,act.live,act.vectors,act.platform⟩,h.bank,h.batch,h.selected⟩,rfl⟩

end Quic.OnAck.ARM64
