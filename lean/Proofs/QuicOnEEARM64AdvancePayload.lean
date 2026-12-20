import Proofs.QuicOnEEARM64FitPayload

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
variable {q : Pending} {mark cur : Address} {payload xs : Wire} {tag : Nat}

def advanceLog (b : Buffers) : List Event :=
  [⟨b.entry+320,4,[]⟩,
   ⟨b.entry+324,4,[]⟩]

theorem advanceScope (e : Loaded l a) : Scoped os.profile a.b (advanceLog a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 320)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 324)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

structure PayloadAt (a : Invocation os) (s : Arm64.State) (off : Nat) (cur : Address) (payload xs : Wire)
    (q : Pending) (mark : Address) (tag : Nat) : Prop where
  loop : LoopAt a s off (endOf cur payload) xs q mark
  input : Span a.b (bytes s.mem) cur (payload ++ xs)
  start : reg s 0 = cur
  last : reg s 25 = endOf cur payload
  size : reg s 1 = BitVec.ofNat 64 payload.length
  key : TagAt s tag
  bound : payload.length < 65536

theorem advancePayload (e : Loaded l a) (c : Children Arm64.State)
    (h : ValueAt a s 320 cur (payload ++ xs) q mark payload.length)
    (key : TagAt s tag) :
    ∃ t, Route engine os.profile a.b c ((advanceLog a.b).map Observation.step) s t ∧
      PayloadAt a t 328 cur payload xs q mark tag := by
  have g := h.scan
  have f := g.exit
  have p0 : s.pc = a.b.entry + 320 := f.pc
  have r0 := at_inst320 e f.frame f.live p0
  let u := inst320 s
  have p1 : u.pc = a.b.entry + 324 := by
    change s.pc+4 = _
    rw [p0,BitVec.add_assoc];rfl
  have r1 := at_inst324 (s := u) e f.frame f.live p1
  let t := inst324 u
  have p2 : t.pc = a.b.entry + 328 := by
    change u.pc+4 = _
    rw [p1,BitVec.add_assoc];rfl
  have path : Path engine os.profile a.b (advanceLog a.b) s t := by
    exact r0.append r1
  have last : reg s 0 + reg s 1 = endOf cur payload := by
    rw [h.next,h.value];rfl
  exact ⟨t,.block path (advanceScope e),⟨⟨⟨f.frame,f.live,p2,f.sp,f.ambient,f.bank⟩,
    g.outside,g.deferred,g.conn,g.limit,g.work,g.flags,g.params⟩,h.input.advance,last⟩,
    h.input,h.next,last,h.value,key,h.bound⟩

end Quic.OnEE.ARM64
