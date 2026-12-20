import Proofs.QuicOnClientHelloX86RetryTest

namespace Quic.OnClientHello.X86_64
open X86
open Quic.Baseline Quic.OnClientHello.Registered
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
variable {q : Offers} {mark cur : Address} {payload xs : Wire}

structure Candidate (a : Invocation os) (s : Cpu) (mark : Address) (payload : Wire) (q : Offers) (pc groupId : Nat) : Prop where
  exit : ExitAt a s pc
  outside : Unpublished os.profile a.b (bytes a.initial.mem) (bytes s.mem)
  data : ∃ tail, Span a.b (bytes s.mem) mark (payload ++ tail)
  conn : s.regs.rbx = a.b.connection
  tls : s.regs.rbp = a.b.tls
  key : wordAt (bytes s.mem) (cell os.profile a.b 8) = 0
  group : s.regs.r12 = BitVec.ofNat 64 groupId
  length : s.regs.r13 = 0
  flags : s.regs.rax = indicators q
  params : wordAt (bytes s.mem) (cell os.profile a.b 80) = mark ∧
    wordAt (bytes s.mem) (cell os.profile a.b 88) = endOf mark payload

variable {groupId : Nat}

theorem Candidate.selected (h : Candidate a s mark payload q 2419 groupId) :
    Selected a s mark payload (.retry groupId) :=
  ⟨h.exit,h.outside,h.data,h.conn,h.tls,h.key,h.group,h.length,h.params⟩

def seedLog (b : Buffers) : List Event :=
  [⟨b.entry+2396,3,[]⟩,
   ⟨b.entry+2399,6,[]⟩]

theorem seedScope (e : Loaded l a) : Scoped os.profile a.b (seedLog a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 2396)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 2399)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

theorem seed (e : Loaded l a) (c : Children Cpu)
    (h : FlagsAt a s 2396 q mark)
    (none : q.share = Option.none) (params : q.params = some payload) :
    ∃ t, Route engine os.profile a.b c ((seedLog a.b).map Observation.step) s t ∧
      Candidate a t mark payload q 2405 29 := by
  have v := h.scan
  have f := v.exit
  have key := v.key
  rw [chosenKey,none] at key
  have p0 : s.rip = a.b.entry + 2396 := f.pc
  have r0 := at_inst2396 e f.frame f.live p0
  let u := inst2396 s
  have p1 : u.rip = a.b.entry + 2399 := by
    change s.rip+3 = _
    rw [p0,BitVec.add_assoc];rfl
  have r := at_inst2399 (s := u) e f.frame f.live p1
  have path : Path engine os.profile a.b (seedLog a.b) s (inst2399 u) := by
    simpa [observe,seedLog,p0,p1] using r0.append r
  have next : (inst2399 u).rip = a.b.entry + 2405 := by
    change u.rip+6 = _
    rw [p1,BitVec.add_assoc];rfl
  exact ⟨_,.block path (seedScope e),⟨f.frame,f.live,next,f.sp,f.ambient,f.bank⟩,v.outside,
    v.deferred _ params,v.conn,v.tls,key,rfl,rfl,h.bits,v.params _ params⟩

def fallbackLog (b : Buffers) : List Event :=
  [⟨b.entry+2409,6,[]⟩]

theorem fallbackScope (e : Loaded l a) : Scoped os.profile a.b (fallbackLog a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 2409)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

theorem fallback (e : Loaded l a) (c : Children Cpu)
    (h : Candidate a s mark payload q 2409 29) :
    ∃ t, Route engine os.profile a.b c ((fallbackLog a.b).map Observation.step) s t ∧
      Candidate a t mark payload q 2415 23 := by
  have v := h
  have f := v.exit
  have p0 : s.rip = a.b.entry + 2409 := f.pc
  have r := at_inst2409 (s := s) e f.frame f.live p0
  have path : Path engine os.profile a.b (fallbackLog a.b) s (inst2409 s) := by
    simpa [observe,fallbackLog,p0] using r
  have next : (inst2409 s).rip = a.b.entry + 2415 := by
    change s.rip+6 = _
    rw [p0,BitVec.add_assoc];rfl
  exact ⟨_,.block path (fallbackScope e),⟨f.frame,f.live,next,f.sp,f.ambient,f.bank⟩,v.outside,
    v.data,v.conn,v.tls,v.key,rfl,v.length,v.flags,v.params⟩

end Quic.OnClientHello.X86_64
