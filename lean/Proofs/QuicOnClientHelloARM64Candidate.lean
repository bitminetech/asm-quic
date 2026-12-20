import Proofs.QuicOnClientHelloARM64RetryTest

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
open Arm64
variable {q : Offers} {mark cur : Address} {payload xs : Wire}

structure Candidate (a : Invocation os) (s : Arm64.State) (mark : Address) (payload : Wire) (q : Offers) (pc groupId : Nat) : Prop where
  exit : ExitAt a s pc
  outside : Unpublished os.profile a.b (bytes a.initial.mem) (bytes s.mem)
  data : ∃ tail, Span a.b (bytes s.mem) mark (payload ++ tail)
  conn : reg s 19 = a.b.connection
  tls : reg s 20 = a.b.tls
  key : reg s 24 = 0
  group : reg s 26 = BitVec.ofNat 64 groupId
  length : reg s 25 = 0
  flags : reg s 23 = indicators q
  params : wordAt (bytes s.mem) (cell os.profile a.b 40) = mark ∧
    wordAt (bytes s.mem) (cell os.profile a.b 48) = endOf mark payload

variable {groupId : Nat}

theorem Candidate.selected (h : Candidate a s mark payload q 1944 groupId) :
    Selected a s mark payload (.retry groupId) :=
  ⟨h.exit,h.outside,h.data,h.conn,h.tls,h.key,h.group,h.length,h.params⟩

def seedLog (b : Buffers) : List Event :=
  [⟨b.entry+1924,4,[]⟩,
   ⟨b.entry+1928,4,[]⟩]

theorem seedScope (e : Loaded l a) : Scoped os.profile a.b (seedLog a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 1924)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 1928)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

theorem seed (e : Loaded l a) (c : Children Arm64.State)
    (h : FlagsAt a s 1924 q mark)
    (none : q.share = Option.none) (params : q.params = some payload) :
    ∃ t, Route engine os.profile a.b c ((seedLog a.b).map Observation.step) s t ∧
      Candidate a t mark payload q 1932 29 := by
  have v := h.scan
  have f := v.exit
  have key := v.key
  rw [chosenKey,none] at key
  have p0 : s.pc = a.b.entry + 1924 := f.pc
  have r0 := at_inst1924 e f.frame f.live p0
  let u := inst1924 s
  have p1 : u.pc = a.b.entry + 1928 := by
    change s.pc+4 = _
    rw [p0,BitVec.add_assoc];rfl
  have r := at_inst1928 (s := u) e f.frame f.live p1
  have path : Path engine os.profile a.b (seedLog a.b) s (inst1928 u) := by
    exact r0.append r
  have next : (inst1928 u).pc = a.b.entry + 1932 := by
    change u.pc+4 = _
    rw [p1,BitVec.add_assoc];rfl
  exact ⟨_,.block path (seedScope e),⟨f.frame,f.live,next,f.sp,f.ambient,f.bank⟩,v.outside,
    v.deferred _ params,v.conn,v.tls,key,rfl,rfl,v.flags,v.params _ params⟩

def fallbackLog (b : Buffers) : List Event :=
  [⟨b.entry+1936,4,[]⟩]

theorem fallbackScope (e : Loaded l a) : Scoped os.profile a.b (fallbackLog a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 1936)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

theorem fallback (e : Loaded l a) (c : Children Arm64.State)
    (h : Candidate a s mark payload q 1936 29) :
    ∃ t, Route engine os.profile a.b c ((fallbackLog a.b).map Observation.step) s t ∧
      Candidate a t mark payload q 1940 23 := by
  have v := h
  have f := v.exit
  have p0 : s.pc = a.b.entry + 1936 := f.pc
  have r := at_inst1936 (s := s) e f.frame f.live p0
  have path : Path engine os.profile a.b (fallbackLog a.b) s (inst1936 s) := by
    exact r
  have next : (inst1936 s).pc = a.b.entry + 1940 := by
    change s.pc+4 = _
    rw [p0,BitVec.add_assoc];rfl
  exact ⟨_,.block path (fallbackScope e),⟨f.frame,f.live,next,f.sp,f.ambient,f.bank⟩,v.outside,
    v.data,v.conn,v.tls,v.key,rfl,v.length,v.flags,v.params⟩

end Quic.OnClientHello.ARM64
