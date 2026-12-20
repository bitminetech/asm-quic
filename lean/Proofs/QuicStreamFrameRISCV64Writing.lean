import Proofs.QuicStreamFrameGateProtect
import Expected.QuicStreamFrameRISCV64GateImage
import Proofs.QuicStreamFrameRISCV64TagSites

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

structure Writing (l : Load .linuxRV) (a : Invocation) (fit : representable a.b.q)
    (t : RAMMachine) (off : Nat) (xs : List UInt8) : Prop where
  exitAt : ExitAt l a t off
  filled : Filling .linuxRV a.b fit (bytes a a.initial) (bytes a t)
    (saved a.initial) (stagedReader a.b.q fit) xs
  dest : HasWord t 19 (StreamRead.address a.b.cursor xs.length)
  stream : HasWord t 18 a.b.stream
  request : HasWord t 20 a.b.request
  packet : HasWord t 21 a.b.packet
  report : HasWord t 23 a.b.report
  count : HasWord t 24 (lengthValue a.b.q fit)
  total : HasWord t 22 (frameSize a.b.q fit)
  selectedFin : HasWord t 6 (finWord (plan a.b.q fit).fin)

theorem cursorSlot {b : Buffers} {fit : representable b.q} (g : Geometry .linuxRV b)
    (reach : reachesReader b.q fit) : inside b.wire b.cursor 1 := by
  simpa [StreamRead.address] using g.wireByte reach (i := 0) (by have := (overheadBound b.q fit).1;omega)

def tagLog (b : Buffers) : List Event :=
  [⟨address b.entry 236,fetchWidth (address b.entry 236) 236,[(.read,b.request+56,8)]⟩,
   ⟨address b.entry 240,fetchWidth (address b.entry 240) 240,[]⟩,
   ⟨address b.entry 242,fetchWidth (address b.entry 242) 242,[(.read,localPtr .linuxRV b 56,8)]⟩,
   ⟨address b.entry 244,fetchWidth (address b.entry 244) 244,[]⟩,
   ⟨address b.entry 248,fetchWidth (address b.entry 248) 248,[(.write,b.cursor,1)]⟩,
   ⟨address b.entry 252,fetchWidth (address b.entry 252) 252,[]⟩]

theorem tagScope (e : Loaded l a) (reach : reachesReader a.b.q fit) : Scoped .linuxRV a.b (tagLog a.b) := by
  have g := e.geometry
  have fw (j : Nat) : 0 < fetchWidth (address a.b.entry j) j ∧ fetchWidth (address a.b.entry j) j ≤ 4 := by
    unfold fetchWidth
    split <;> decide
  refine Scoped.cons (g.observed (d := 236)
    (by change 236 + _ ≤ 424;have := (fw 236).2;omega) (fw 236).1 (singleAccess
      (x := (.read,a.b.request+56,8)) (show reads .linuxRV a.b (a.b.request+56) 8 from
        .inr (.inr (.inl (g.requestRead (d := 56) (by decide))))))) ?_
  refine Scoped.cons (g.observed (d := 240)
    (by change 240 + _ ≤ 424;have := (fw 240).2;omega) (fw 240).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 242)
    (by change 242 + _ ≤ 424;have := (fw 242).2;omega) (fw 242).1 (singleAccess
      (x := (.read,localPtr .linuxRV a.b 56,8)) (show reads .linuxRV a.b (localPtr .linuxRV a.b 56) 8 from
        .inr (.inr (.inr (.inr (g.localInside (off := 56) (by decide) (by decide)))))))) ?_
  refine Scoped.cons (g.observed (d := 244)
    (by change 244 + _ ≤ 424;have := (fw 244).2;omega) (fw 244).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 248)
    (by change 248 + _ ≤ 424;have := (fw 248).2;omega) (fw 248).1 (singleAccess
      (x := (.write,a.b.cursor,1)) (show writes .linuxRV a.b (a.b.cursor) 1 from
        .inr (.inl (cursorSlot g reach))))) ?_
  refine Scoped.cons (g.observed (d := 252)
    (by change 252 + _ ≤ 424;have := (fw 252).2;omega) (fw 252).1 noAccess) ?_
  exact .empty


theorem CheckedReader.beginHeader (h : CheckedReader l a fit s 0) (reach : reachesReader a.b.q fit) :
    Filling .linuxRV a.b fit (bytes a a.initial) (bytes a s) (saved a.initial) (stagedReader a.b.q fit) [] := by
  obtain ⟨_,setup,pair,ok⟩ := h.memory
  exact Filling.start reach setup pair ok

end Quic.StreamFrame.RISCV64
