import Proofs.QuicStreamFrameGateProtect
import Expected.QuicStreamFrameRISCV64GateImage
import Proofs.QuicStreamFrameRISCV64RefWidth

noncomputable section
namespace Quic.StreamFrame.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.StreamFrame.Registered
open Quic.StreamFree.Registered (wordAt written submem subvalid)
open Quic.HeapAlloc.Registered (offset_nat)

set_option maxRecDepth 50000
set_option maxHeartbeats 7000000

variable {l : Load .linuxRV} {a : Invocation} {s : RAMMachine}

open Quic.RISCV64.WordRAM
open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_in)
open Quic.StreamFree.Registered (subvalid subinside submem)
variable {ring : Load .linuxRV}

variable {fit : representable a.b.q}

theorem HeaderReady.staging (w : HeaderReady l a fit s) (e : Loaded l a) :
    Staging .linuxRV a.b fit (bytes a a.initial) (bytes a s) (saved a.initial) := by
  apply w.filled.stage e.geometry (savedBounds a)
  · simp [stagedReader,sizeSlots,lengthSlots]
  · simp [stagedReader,sizeSlots,lengthSlots]
  · intro impossible;contradiction

structure RefHead (l : Load .linuxRV) (a : Invocation) (fit : representable a.b.q)
    (t : RAMMachine) : Prop where
  exitAt : ExitAt l a t 334
  stage : Staging .linuxRV a.b fit (bytes a a.initial) (bytes a t) (saved a.initial)
  head : ∃ prior, Stored prior (bytes a t) (localPtr .linuxRV a.b 64) 8 (refValue a.b.q fit).header.toNat
  request : HasWord t 20 a.b.request
  packet : HasWord t 21 a.b.packet
  report : HasWord t 23 a.b.report
  count : HasWord t 24 (lengthValue a.b.q fit)
  total : HasWord t 22 (frameSize a.b.q fit)

structure BeforeAdd (l : Load .linuxRV) (a : Invocation) (fit : representable a.b.q)
    (t : RAMMachine) : Prop where
  exitAt : ExitAt l a t 352
  stage : Staging .linuxRV a.b fit (bytes a a.initial) (bytes a t) (saved a.initial)
  pair : RefPair .linuxRV a.b fit (bytes a t)
  packet : HasWord t 21 a.b.packet
  report : HasWord t 23 a.b.report
  count : HasWord t 24 (lengthValue a.b.q fit)
  total : HasWord t 22 (frameSize a.b.q fit)
  first : HasWord t 10 a.b.packet
  second : HasWord t 11 (localPtr .linuxRV a.b 64)

def refHeadLog (b : Buffers) : List Event :=
  [⟨address b.entry 310,fetchWidth (address b.entry 310) 310,[]⟩,
   ⟨address b.entry 312,fetchWidth (address b.entry 312) 312,[(.write,localPtr .linuxRV b 64,1)]⟩,
   ⟨address b.entry 316,fetchWidth (address b.entry 316) 316,[(.write,localPtr .linuxRV b 65,1)]⟩,
   ⟨address b.entry 320,fetchWidth (address b.entry 320) 320,[(.read,b.stream,4)]⟩,
   ⟨address b.entry 324,fetchWidth (address b.entry 324) 324,[(.write,localPtr .linuxRV b 66,2)]⟩,
   ⟨address b.entry 328,fetchWidth (address b.entry 328) 328,[(.read,b.request+24,4)]⟩,
   ⟨address b.entry 332,fetchWidth (address b.entry 332) 332,[(.write,localPtr .linuxRV b 68,4)]⟩]

theorem refHeadScope (e : Loaded l a) : Scoped .linuxRV a.b (refHeadLog a.b) := by
  have g := e.geometry
  have fw (j : Nat) : 0 < fetchWidth (address a.b.entry j) j ∧ fetchWidth (address a.b.entry j) j ≤ 4 := by
    unfold fetchWidth
    split <;> decide
  refine Scoped.cons (g.observed (d := 310)
    (by change 310 + _ ≤ 424;have := (fw 310).2;omega) (fw 310).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 312)
    (by change 312 + _ ≤ 424;have := (fw 312).2;omega) (fw 312).1 (singleAccess
      (x := (.write,localPtr .linuxRV a.b 64,1)) (show writes .linuxRV a.b (localPtr .linuxRV a.b 64) 1 from
        localWrite g (by decide) (by decide)))) ?_
  refine Scoped.cons (g.observed (d := 316)
    (by change 316 + _ ≤ 424;have := (fw 316).2;omega) (fw 316).1 (singleAccess
      (x := (.write,localPtr .linuxRV a.b 65,1)) (show writes .linuxRV a.b (localPtr .linuxRV a.b 65) 1 from
        localWrite g (by decide) (by decide)))) ?_
  refine Scoped.cons (g.observed (d := 320)
    (by change 320 + _ ≤ 424;have := (fw 320).2;omega) (fw 320).1 (singleAccess
      (x := (.read,a.b.stream,4)) (show reads .linuxRV a.b (a.b.stream) 4 from
        .inr (.inl (includes (by change 4 ≤ 352;decide)))))) ?_
  refine Scoped.cons (g.observed (d := 324)
    (by change 324 + _ ≤ 424;have := (fw 324).2;omega) (fw 324).1 (singleAccess
      (x := (.write,localPtr .linuxRV a.b 66,2)) (show writes .linuxRV a.b (localPtr .linuxRV a.b 66) 2 from
        localWrite g (by decide) (by decide)))) ?_
  refine Scoped.cons (g.observed (d := 328)
    (by change 328 + _ ≤ 424;have := (fw 328).2;omega) (fw 328).1 (singleAccess
      (x := (.read,a.b.request+24,4)) (show reads .linuxRV a.b (a.b.request+24) 4 from
        .inr (.inr (.inl (inside_offset g.args (d := 24) (w := 4) (by change 24+4 ≤ 64;decide) (by decide))))))) ?_
  refine Scoped.cons (g.observed (d := 332)
    (by change 332 + _ ≤ 424;have := (fw 332).2;omega) (fw 332).1 (singleAccess
      (x := (.write,localPtr .linuxRV a.b 68,4)) (show writes .linuxRV a.b (localPtr .linuxRV a.b 68) 4 from
        localWrite g (by decide) (by decide)))) ?_
  exact .empty

def refTailLog (b : Buffers) : List Event :=
  [⟨address b.entry 334,fetchWidth (address b.entry 334) 334,[(.read,b.request,8)]⟩,
   ⟨address b.entry 338,fetchWidth (address b.entry 338) 338,[]⟩,
   ⟨address b.entry 342,fetchWidth (address b.entry 342) 342,[]⟩,
   ⟨address b.entry 346,fetchWidth (address b.entry 346) 346,[(.write,localPtr .linuxRV b 72,8)]⟩,
   ⟨address b.entry 348,fetchWidth (address b.entry 348) 348,[]⟩,
   ⟨address b.entry 350,fetchWidth (address b.entry 350) 350,[]⟩]

theorem refTailScope (e : Loaded l a) : Scoped .linuxRV a.b (refTailLog a.b) := by
  have g := e.geometry
  have fw (j : Nat) : 0 < fetchWidth (address a.b.entry j) j ∧ fetchWidth (address a.b.entry j) j ≤ 4 := by
    unfold fetchWidth
    split <;> decide
  refine Scoped.cons (g.observed (d := 334)
    (by change 334 + _ ≤ 424;have := (fw 334).2;omega) (fw 334).1 (singleAccess
      (x := (.read,a.b.request,8)) (show reads .linuxRV a.b (a.b.request) 8 from
        .inr (.inr (.inl (includes (by change 8 ≤ 64;decide))))))) ?_
  refine Scoped.cons (g.observed (d := 338)
    (by change 338 + _ ≤ 424;have := (fw 338).2;omega) (fw 338).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 342)
    (by change 342 + _ ≤ 424;have := (fw 342).2;omega) (fw 342).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 346)
    (by change 346 + _ ≤ 424;have := (fw 346).2;omega) (fw 346).1 (singleAccess
      (x := (.write,localPtr .linuxRV a.b 72,8)) (show writes .linuxRV a.b (localPtr .linuxRV a.b 72) 8 from
        localWrite g (by decide) (by decide)))) ?_
  refine Scoped.cons (g.observed (d := 348)
    (by change 348 + _ ≤ 424;have := (fw 348).2;omega) (fw 348).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 350)
    (by change 350 + _ ≤ 424;have := (fw 350).2;omega) (fw 350).1 noAccess) ?_
  exact .empty

end Quic.StreamFrame.RISCV64
