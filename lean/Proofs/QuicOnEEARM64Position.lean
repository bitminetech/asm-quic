import Proofs.QuicOnEEARM64PositionSites

namespace Quic.OnEE.ARM64
open Quic.Baseline Quic.OnEE.Registered
open Quic.Put24.Contract (Load Profile)
open Quic.HeapFree.Registered (Event)
open Quic.HeapAlloc (Bytes)

set_option maxRecDepth 50000
set_option maxHeartbeats 5000000

variable {os : OS} {l : Load os.profile} {a : Invocation os}

open Quic.HeapFree.Registered (inside)
open Quic.StreamFree.Registered (wordAt subvalid)
open Quic.TPWrite.ARM64 (read_word)
variable {s : Arm64.State}

open Quic.TPRead (Wire)
variable {q : Pending} {mark cur : Address} {xs : Wire} {tag : Nat}

def positionTagLog (b : Buffers) : List Event :=
  [⟨b.entry+140,4,[]⟩,
   ⟨b.entry+144,4,[]⟩]

theorem positionTagScope (e : Loaded l a) : Scoped os.profile a.b (positionTagLog a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 140)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 144)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

theorem positionTag (e : Loaded l a) (c : Children Arm64.State)
    (h : LoopAt a s 140 cur xs q mark) :
    ∃ t, Route engine os.profile a.b c ((positionTagLog a.b).map Observation.step) s t ∧
      FieldAt a t (guardOffset .tag) cur q mark ∧ Span a.b (bytes t.mem) cur xs := by
  have g := h.scan
  have f := g.exit
  have p0 : s.pc = a.b.entry + 140 := f.pc
  let u1 := inst140 s
  have r0 := at_inst140 (s := s) e f.frame f.live p0
  have p1 : u1.pc = a.b.entry + 144 := by
    change s.pc+4 = _
    rw [p0,BitVec.add_assoc];rfl
  let u2 := inst144 u1
  have r1 := at_inst144 (s := u1) e f.frame f.live p1
  have p2 : u2.pc = a.b.entry + 148 := by
    change u1.pc+4 = _
    rw [p1,BitVec.add_assoc];rfl
  have path : Path engine os.profile a.b (positionTagLog a.b) s u2 := by
    exact r0.append (r1)
  exact ⟨_,.block path (positionTagScope e),⟨⟨⟨f.frame,f.live,p2,f.sp,f.ambient,f.bank⟩,
    g.outside,g.deferred,g.conn,g.limit,g.work,g.flags,g.params⟩,
    h.cursor,g.limit⟩,h.input⟩

def positionLengthLog (b : Buffers) : List Event :=
  [⟨b.entry+224,4,[]⟩,
   ⟨b.entry+228,4,[]⟩]

theorem positionLengthScope (e : Loaded l a) : Scoped os.profile a.b (positionLengthLog a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 224)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 228)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

theorem positionLength (e : Loaded l a) (c : Children Arm64.State)
    (h : ValueAt a s 224 cur xs q mark tag) :
    ∃ t, Route engine os.profile a.b c ((positionLengthLog a.b).map Observation.step) s t ∧
      FieldAt a t (guardOffset .length) cur q mark ∧ Span a.b (bytes t.mem) cur xs ∧
      TagAt t tag := by
  have g := h.scan
  have f := g.exit
  have p0 : s.pc = a.b.entry + 224 := f.pc
  let u1 := inst224 s
  have r0 := at_inst224 (s := s) e f.frame f.live p0
  have p1 : u1.pc = a.b.entry + 228 := by
    change s.pc+4 = _
    rw [p0,BitVec.add_assoc];rfl
  let u2 := inst228 u1
  have r1 := at_inst228 (s := u1) e f.frame f.live p1
  have p2 : u2.pc = a.b.entry + 232 := by
    change u1.pc+4 = _
    rw [p1,BitVec.add_assoc];rfl
  have path : Path engine os.profile a.b (positionLengthLog a.b) s u2 := by
    exact r0.append (r1)
  exact ⟨_,.block path (positionLengthScope e),⟨⟨⟨f.frame,f.live,p2,f.sp,f.ambient,f.bank⟩,
    g.outside,g.deferred,g.conn,g.limit,g.work,g.flags,g.params⟩,
    h.next,g.limit⟩,h.input,h.value⟩

end Quic.OnEE.ARM64
