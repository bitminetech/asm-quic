import Proofs.QuicOnClientHelloARM64InnerCompare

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

def versionMarkLog (b : Buffers) : List Event :=
  [⟨b.entry+1084,4,[]⟩,
   ⟨b.entry+1088,4,[]⟩]

theorem versionMarkScope (e : Loaded l a) : Scoped os.profile a.b (versionMarkLog a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 1084)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 1088)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

theorem versionMark (e : Loaded l a) (c : Children Arm64.State)
    (h : ElementAt a s 1084 cur last xs ys q mark n) :
    ∃ t, Route engine os.profile a.b c ((versionMarkLog a.b).map Observation.step) s t ∧
      ElementAt a t 988 cur last xs ys {q with tls13 := true} mark n := by
  have v := h.val.scan
  have f := v.exit
  have p0 := f.pc
  have r0 := at_inst1084 (s := s) e f.frame f.live p0
  let u := inst1084 s
  have p1 : u.pc = a.b.entry + 1088 := by
    change s.pc + 4 = _
    rw [p0,BitVec.add_assoc];rfl
  have r1 := at_inst1088 (s := u) e f.frame f.live p1
  have path : Path engine os.profile a.b (versionMarkLog a.b) s (inst1088 u) := r0.append r1
  have pc : (inst1088 u).pc = a.b.entry + 988 := by
    change u.pc + (-100) = _
    rw [p1,BitVec.add_assoc];rfl
  have flags : reg s 23 ||| 1 = indicators {q with tls13 := true} := by
    rw [v.flags,OfferList.versionFlag]
  exact ⟨_,.block path (versionMarkScope e),⟨⟨⟨f.frame,f.live,pc,f.sp,f.ambient,f.bank⟩,v.outside,
    v.deferred,v.conn,v.limit,v.work,v.tls,v.base,v.key,v.group,flags,v.params⟩,
    h.val.input,h.val.next,h.val.value,h.val.bound,h.val.limit⟩,h.endPtr⟩

def firstGroupMarkLog (b : Buffers) : List Event :=
  [⟨b.entry+1280,4,[]⟩]

theorem firstGroupMarkScope (e : Loaded l a) : Scoped os.profile a.b (firstGroupMarkLog a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 1280)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

theorem firstGroupMark (e : Loaded l a) (c : Children Arm64.State)
    (h : ElementAt a s 1280 cur last xs ys q mark n) :
    ∃ t, Route engine os.profile a.b c ((firstGroupMarkLog a.b).map Observation.step) s t ∧
      ElementAt a t 1284 cur last xs ys {q with x25519 := true} mark n := by
  have v := h.val.scan
  have f := v.exit
  have p0 := f.pc
  have r0 := at_inst1280 (s := s) e f.frame f.live p0
  let u := inst1280 s
  have p1 : u.pc = a.b.entry + 1284 := by
    change s.pc + 4 = _
    rw [p0,BitVec.add_assoc];rfl
  have pc := p1
  have path := r0
  have flags : reg s 23 ||| 32 = indicators {q with x25519 := true} := by
    rw [v.flags,OfferList.groupFlag]
  exact ⟨_,.block path (firstGroupMarkScope e),⟨⟨⟨f.frame,f.live,pc,f.sp,f.ambient,f.bank⟩,v.outside,
    v.deferred,v.conn,v.limit,v.work,v.tls,v.base,v.key,v.group,flags,v.params⟩,
    h.val.input,h.val.next,h.val.value,h.val.bound,h.val.limit⟩,h.endPtr⟩

def secondGroupMarkLog (b : Buffers) : List Event :=
  [⟨b.entry+1292,4,[]⟩,
   ⟨b.entry+1296,4,[]⟩]

theorem secondGroupMarkScope (e : Loaded l a) : Scoped os.profile a.b (secondGroupMarkLog a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 1292)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 1296)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

theorem secondGroupMark (e : Loaded l a) (c : Children Arm64.State)
    (h : ElementAt a s 1292 cur last xs ys q mark n) :
    ∃ t, Route engine os.profile a.b c ((secondGroupMarkLog a.b).map Observation.step) s t ∧
      ElementAt a t 1184 cur last xs ys {q with p256 := true} mark n := by
  have v := h.val.scan
  have f := v.exit
  have p0 := f.pc
  have r0 := at_inst1292 (s := s) e f.frame f.live p0
  let u := inst1292 s
  have p1 : u.pc = a.b.entry + 1296 := by
    change s.pc + 4 = _
    rw [p0,BitVec.add_assoc];rfl
  have r1 := at_inst1296 (s := u) e f.frame f.live p1
  have path : Path engine os.profile a.b (secondGroupMarkLog a.b) s (inst1296 u) := r0.append r1
  have pc : (inst1296 u).pc = a.b.entry + 1184 := by
    change u.pc + (-112) = _
    rw [p1,BitVec.add_assoc];rfl
  have flags : reg s 23 ||| 64 = indicators {q with p256 := true} := by
    rw [v.flags,OfferList.p256Flag]
  exact ⟨_,.block path (secondGroupMarkScope e),⟨⟨⟨f.frame,f.live,pc,f.sp,f.ambient,f.bank⟩,v.outside,
    v.deferred,v.conn,v.limit,v.work,v.tls,v.base,v.key,v.group,flags,v.params⟩,
    h.val.input,h.val.next,h.val.value,h.val.bound,h.val.limit⟩,h.endPtr⟩

end Quic.OnClientHello.ARM64.Inner
