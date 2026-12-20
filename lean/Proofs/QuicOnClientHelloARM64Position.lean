import Proofs.QuicOnClientHelloARM64PositionSites

namespace Quic.OnClientHello.ARM64
open Quic.Baseline Quic.OnClientHello.Registered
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
variable {q : Offers} {mark cur : Address} {xs : Wire} {tag : Nat}

def positionTagLog (b : Buffers) : List Event :=
  [⟨b.entry+668,4,[]⟩,
   ⟨b.entry+672,4,[]⟩]

theorem positionTagScope (e : Loaded l a) : Scoped os.profile a.b (positionTagLog a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 668)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 672)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

theorem positionTag (e : Loaded l a) (c : Children Arm64.State)
    (h : LoopAt a s 668 cur xs q mark) :
    ∃ t, Route engine os.profile a.b c ((positionTagLog a.b).map Observation.step) s t ∧
      FieldAt a t (guardOffset .tag) cur q mark ∧ Span a.b (bytes t.mem) cur xs := by
  have g := h.scan
  have f := g.exit
  have p0 : s.pc = a.b.entry + 668 := f.pc
  let u1 := inst668 s
  have r0 := at_inst668 (s := s) e f.frame f.live p0
  have p1 : u1.pc = a.b.entry + 672 := by
    change s.pc+4 = _
    rw [p0,BitVec.add_assoc];rfl
  let u2 := inst672 u1
  have r1 := at_inst672 (s := u1) e f.frame f.live p1
  have p2 : u2.pc = a.b.entry + 676 := by
    change u1.pc+4 = _
    rw [p1,BitVec.add_assoc];rfl
  have path : Path engine os.profile a.b (positionTagLog a.b) s u2 := by
    exact r0.append (r1)
  exact ⟨_,.block path (positionTagScope e),⟨⟨⟨f.frame,f.live,p2,f.sp,f.ambient,f.bank⟩,
    g.outside,g.deferred,g.conn,g.limit,g.work,g.tls,g.base,g.key,g.group,g.flags,g.params⟩,
    h.cursor,g.limit⟩,h.input⟩

end Quic.OnClientHello.ARM64
