import Proofs.QuicOnEERemember
import Proofs.QuicOnEEARM64Duplicate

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
variable {q : Pending} {mark cur : Address} {payload xs : Wire}

def markLog (b : Buffers) : List Event :=
  [⟨b.entry+444,4,[]⟩,
   ⟨b.entry+448,4,[]⟩,
   ⟨b.entry+452,4,[]⟩,
   ⟨b.entry+456,4,[]⟩]

theorem markScope (e : Loaded l a) : Scoped os.profile a.b (markLog a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 444)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 448)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 452)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 456)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

theorem saveParameters (e : Loaded l a) (c : Children Arm64.State)
    (h : MarkAt a s 444 cur payload xs q mark) (fresh : q.params = none) :
    ∃ t, Route engine os.profile a.b c ((markLog a.b).map Observation.step) s t ∧
      LoopAt a t 132 (endOf cur payload) xs (remember q payload) cur := by
  have g := h.loop.scan
  have f := g.exit
  have p0 : s.pc = a.b.entry + 444 := f.pc
  let u1 := inst444 s
  have r0 := at_inst444 (s := s) e f.frame f.live p0
  have p1 : u1.pc = a.b.entry + 448 := by
    change s.pc+4 = _
    rw [p0,BitVec.add_assoc];rfl
  let u2 := inst448 u1
  have r1 := at_inst448 (s := u1) e f.frame f.live p1
  have p2 : u2.pc = a.b.entry + 452 := by
    change u1.pc+4 = _
    rw [p1,BitVec.add_assoc];rfl
  let u3 := inst452 u2
  have r2 := at_inst452 (s := u2) e f.frame f.live p2
  have p3 : u3.pc = a.b.entry + 456 := by
    change u2.pc+4 = _
    rw [p2,BitVec.add_assoc];rfl
  let u4 := inst456 u3
  have r3 := at_inst456 (s := u3) e f.frame f.live p3
  have path : Path engine os.profile a.b (markLog a.b) s u4 :=
    r0.append (r1.append (r2.append r3))
  have p4 : u4.pc = a.b.entry+132 := by
    change u3.pc+(-324) = _
    rw [p3,BitVec.add_assoc];rfl
  have flags : reg u4 23 = indicators (remember q payload) := by
    change reg s 23 ||| 2 = _
    rw [g.flags,rememberParams fresh]
  refine ⟨_,.block path (markScope e),⟨⟨f.frame,f.live,p4,f.sp,f.ambient,f.bank⟩,
    g.outside,?_,g.conn,g.limit,g.work,flags,?_⟩,h.loop.input,h.loop.cursor⟩
  · exact rememberDeferred h.input
  · intro data eq
    change some payload = some data at eq
    cases eq
    exact ⟨h.start,h.last⟩

end Quic.OnEE.ARM64
