import Proofs.QuicOnEEX86FitPayload

namespace Quic.OnEE.X86_64
open X86
open Quic.Baseline Quic.OnEE.Registered
open Quic.Put24.Contract (Load Profile)
open Quic.HeapFree.Registered (Event)
open Quic.HeapAlloc (Bytes)

set_option maxRecDepth 50000
set_option maxHeartbeats 5000000

variable {os : OS} {l : Load os.profile} {a : Invocation os}

open Quic.HeapFree.Registered (inside)
open Quic.StreamFree.Registered (wordAt subvalid)
open Quic.TPWrite.X86_64 (read_word)
variable {s : Cpu}

open Quic.TPRead (Wire)
variable {q : Pending} {mark cur : Address} {payload xs : Wire} {tag : Nat}

def advanceLog (b : Buffers) : List Event :=
  [⟨b.entry+390,4,[]⟩,
   ⟨b.entry+394,3,[]⟩]

theorem advanceScope (e : Loaded l a) : Scoped os.profile a.b (advanceLog a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 390)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 394)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

structure PayloadAt (a : Invocation os) (s : Cpu) (off : Nat) (cur : Address) (payload xs : Wire)
    (q : Pending) (mark : Address) (tag : Nat) : Prop where
  loop : LoopAt a s off (endOf cur payload) xs q mark
  input : Span a.b (bytes s.mem) cur (payload ++ xs)
  start : s.regs.rax = cur
  last : s.regs.rcx = endOf cur payload
  size : s.regs.rdx = BitVec.ofNat 64 payload.length
  key : TagAt a s tag
  bound : payload.length < 65536

theorem advancePayload (e : Loaded l a) (c : Children Cpu)
    (h : ValueAt a s 390 cur (payload ++ xs) q mark payload.length)
    (key : TagAt a s tag) :
    ∃ t, Route engine os.profile a.b c ((advanceLog a.b).map Observation.step) s t ∧
      PayloadAt a t 397 cur payload xs q mark tag := by
  have g := h.scan
  have f := g.exit
  have p0 : s.rip = a.b.entry + 390 := f.pc
  have r0 := at_inst390 e f.frame f.live p0
  let u := inst390 s
  have p1 : u.rip = a.b.entry + 394 := by
    change s.rip+4 = _
    rw [p0,BitVec.add_assoc];rfl
  have r1 := at_inst394 (s := u) e f.frame f.live p1
  let t := inst394 u
  have p2 : t.rip = a.b.entry + 397 := by
    change u.rip+3 = _
    rw [p1,BitVec.add_assoc];rfl
  have path : Path engine os.profile a.b (advanceLog a.b) s t := by
    simpa [observe,advanceLog,p0,p1] using r0.append r1
  have last : s.regs.rax + s.regs.rdx = endOf cur payload := by
    rw [h.next,h.value];rfl
  exact ⟨t,.block path (advanceScope e),⟨⟨⟨f.frame,f.live,p2,f.sp,f.ambient,f.bank⟩,
    g.outside,g.deferred,g.conn,g.limit,g.work,g.flags,g.direction,g.params⟩,h.input.advance,last⟩,
    h.input,h.next,last,h.value,key,h.bound⟩

end Quic.OnEE.X86_64
