import Proofs.QuicOnClientHelloARM64InnerTest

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

def versionsPositionLog (b : Buffers) : List Event :=
  [⟨b.entry+996,4,[]⟩]

theorem versionsPositionScope (e : Loaded l a) : Scoped os.profile a.b (versionsPositionLog a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 996)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

theorem versionsPosition (e : Loaded l a) (c : Children Arm64.State)
    (h : EntriesAt a s 996 cur last xs ys q mark) :
    ∃ t, Route engine os.profile a.b c ((versionsPositionLog a.b).map Observation.step) s t ∧
      FieldAt a t 1000 cur last q mark ∧
      EntriesAt a t 1000 cur last xs ys q mark := by
  have g := h.scan
  have f := g.exit
  have p0 := f.pc
  have r0 := at_inst996 (s := s) e f.frame f.live p0
  let t := inst996 s
  have path := r0
  have stop : reg t 1 = last := h.endPtr
  have pc : t.pc = a.b.entry + 1000 := by
    change s.pc + 4 = _
    rw [p0,BitVec.add_assoc];rfl
  have live : ScanAt a t 1000 q mark :=
    ⟨⟨f.frame,f.live,pc,f.sp,f.ambient,f.bank⟩,g.outside,g.deferred,g.conn,g.limit,g.work,g.tls,
      g.base,g.key,g.group,g.flags,g.params⟩
  exact ⟨t,.block path (versionsPositionScope e),⟨live,h.next,stop⟩,live,h.input,h.next,h.limit,h.endPtr⟩

def groupsPositionLog (b : Buffers) : List Event :=
  [⟨b.entry+1192,4,[]⟩]

theorem groupsPositionScope (e : Loaded l a) : Scoped os.profile a.b (groupsPositionLog a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 1192)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

theorem groupsPosition (e : Loaded l a) (c : Children Arm64.State)
    (h : EntriesAt a s 1192 cur last xs ys q mark) :
    ∃ t, Route engine os.profile a.b c ((groupsPositionLog a.b).map Observation.step) s t ∧
      FieldAt a t 1196 cur last q mark ∧
      EntriesAt a t 1196 cur last xs ys q mark := by
  have g := h.scan
  have f := g.exit
  have p0 := f.pc
  have r0 := at_inst1192 (s := s) e f.frame f.live p0
  let t := inst1192 s
  have path := r0
  have stop : reg t 1 = last := h.endPtr
  have pc : t.pc = a.b.entry + 1196 := by
    change s.pc + 4 = _
    rw [p0,BitVec.add_assoc];rfl
  have live : ScanAt a t 1196 q mark :=
    ⟨⟨f.frame,f.live,pc,f.sp,f.ambient,f.bank⟩,g.outside,g.deferred,g.conn,g.limit,g.work,g.tls,
      g.base,g.key,g.group,g.flags,g.params⟩
  exact ⟨t,.block path (groupsPositionScope e),⟨live,h.next,stop⟩,live,h.input,h.next,h.limit,h.endPtr⟩

def sharesPositionLog (b : Buffers) : List Event :=
  [⟨b.entry+1400,4,[]⟩]

theorem sharesPositionScope (e : Loaded l a) : Scoped os.profile a.b (sharesPositionLog a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 1400)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

theorem sharesPosition (e : Loaded l a) (c : Children Arm64.State)
    (h : EntriesAt a s 1400 cur last xs ys q mark) :
    ∃ t, Route engine os.profile a.b c ((sharesPositionLog a.b).map Observation.step) s t ∧
      FieldAt a t 1404 cur last q mark ∧
      EntriesAt a t 1404 cur last xs ys q mark := by
  have g := h.scan
  have f := g.exit
  have p0 := f.pc
  have r0 := at_inst1400 (s := s) e f.frame f.live p0
  let t := inst1400 s
  have path := r0
  have stop : reg t 1 = last := h.endPtr
  have pc : t.pc = a.b.entry + 1404 := by
    change s.pc + 4 = _
    rw [p0,BitVec.add_assoc];rfl
  have live : ScanAt a t 1404 q mark :=
    ⟨⟨f.frame,f.live,pc,f.sp,f.ambient,f.bank⟩,g.outside,g.deferred,g.conn,g.limit,g.work,g.tls,
      g.base,g.key,g.group,g.flags,g.params⟩
  exact ⟨t,.block path (sharesPositionScope e),⟨live,h.next,stop⟩,live,h.input,h.next,h.limit,h.endPtr⟩

end Quic.OnClientHello.ARM64.Inner
