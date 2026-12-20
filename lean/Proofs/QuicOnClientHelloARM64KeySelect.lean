import Proofs.QuicOnClientHelloARM64KeySelectSites

namespace Quic.OnClientHello.ARM64.Inner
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
open Quic.OnEE (word_read malformed)
variable {q : Offers} {mark cur last : Address} {xs ys : Wire} {hi lo : UInt8} {n : Nat}

variable {payload : Wire} {tag off : Nat}

def saveFirstLog (b : Buffers) : List Event :=
  [⟨b.entry+1600,4,[]⟩,
   ⟨b.entry+1604,4,[]⟩,
   ⟨b.entry+1608,4,[]⟩,
   ⟨b.entry+1612,4,[]⟩]

theorem saveFirstScope (e : Loaded l a) : Scoped os.profile a.b (saveFirstLog a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 1600)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 1604)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 1608)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 1612)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

theorem saveFirst (e : Loaded l a) (c : Children Arm64.State)
    (h : GroupAt a s 1600 cur last payload xs ys q mark tag)
    (pos : cur = a.b.start + BitVec.ofNat 64 off) :
    ∃ t, Route engine os.profile a.b c ((saveFirstLog a.b).map Observation.step) s t ∧
      KeyAt a t 1652 cur last payload xs ys (selectKey q tag off payload.length) mark := by
  have data := h.data
  have g := data.scan
  have f := g.exit
  have r0 := at_inst1600 (s := s) e f.frame f.live f.pc
  let u := inst1600 s
  have p1 : u.pc = a.b.entry + 1604 := by
    change s.pc + 4 = _
    rw [f.pc,BitVec.add_assoc];rfl
  have r1 := at_inst1604 (s := u) e f.frame f.live p1
  let v := inst1604 u
  have p2 : v.pc = a.b.entry + 1608 := by
    change u.pc + 4 = _
    rw [p1,BitVec.add_assoc];rfl
  have r2 := at_inst1608 (s := v) e f.frame f.live p2
  let w := inst1608 v
  have p3 : w.pc = a.b.entry + 1612 := by
    change v.pc + 4 = _
    rw [p2,BitVec.add_assoc];rfl
  have r3 := at_inst1612 (s := w) e f.frame f.live p3
  let t := inst1612 w
  have p4 : t.pc = a.b.entry + 1652 := by
    change w.pc + 40 = _
    rw [p3,BitVec.add_assoc];rfl
  have path : Path engine os.profile a.b (saveFirstLog a.b) s t :=
    r0.append (r1.append (r2.append r3))
  have flags : reg s 23 ||| 128 = indicators (selectKey q tag off payload.length) := by
    rw [g.flags,selectedFlags]
  exact ⟨_,.block path (saveFirstScope e),⟨⟨f.frame,f.live,p4,f.sp,f.ambient,f.bank⟩,
    g.outside,g.deferred,g.conn,g.limit,g.work,g.tls,g.base,data.start.trans pos,h.code,flags,g.params⟩,
    data.input,data.start,data.size,data.limit,data.endPtr,data.next,data.bound⟩

def saveSecondLog (b : Buffers) : List Event :=
  [⟨b.entry+1640,4,[]⟩,
   ⟨b.entry+1644,4,[]⟩,
   ⟨b.entry+1648,4,[]⟩]

theorem saveSecondScope (e : Loaded l a) : Scoped os.profile a.b (saveSecondLog a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 1640)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 1644)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 1648)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

theorem saveSecond (e : Loaded l a) (c : Children Arm64.State)
    (h : GroupAt a s 1640 cur last payload xs ys q mark tag)
    (pos : cur = a.b.start + BitVec.ofNat 64 off) :
    ∃ t, Route engine os.profile a.b c ((saveSecondLog a.b).map Observation.step) s t ∧
      KeyAt a t 1652 cur last payload xs ys (selectKey q tag off payload.length) mark := by
  have data := h.data
  have g := data.scan
  have f := g.exit
  have r0 := at_inst1640 (s := s) e f.frame f.live f.pc
  let u := inst1640 s
  have p1 : u.pc = a.b.entry + 1644 := by
    change s.pc + 4 = _
    rw [f.pc,BitVec.add_assoc];rfl
  have r1 := at_inst1644 (s := u) e f.frame f.live p1
  let v := inst1644 u
  have p2 : v.pc = a.b.entry + 1648 := by
    change u.pc + 4 = _
    rw [p1,BitVec.add_assoc];rfl
  have r2 := at_inst1648 (s := v) e f.frame f.live p2
  let w := inst1648 v
  have p3 : w.pc = a.b.entry + 1652 := by
    change v.pc + 4 = _
    rw [p2,BitVec.add_assoc];rfl
  have path : Path engine os.profile a.b (saveSecondLog a.b) s w :=
    r0.append (r1.append r2)
  have flags : reg s 23 ||| 128 = indicators (selectKey q tag off payload.length) := by
    rw [g.flags,selectedFlags]
  exact ⟨_,.block path (saveSecondScope e),⟨⟨f.frame,f.live,p3,f.sp,f.ambient,f.bank⟩,
    g.outside,g.deferred,g.conn,g.limit,g.work,g.tls,g.base,data.start.trans pos,h.code,flags,g.params⟩,
    data.input,data.start,data.size,data.limit,data.endPtr,data.next,data.bound⟩

end Quic.OnClientHello.ARM64.Inner
