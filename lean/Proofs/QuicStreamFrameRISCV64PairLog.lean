import Proofs.QuicStreamFrameGateProtect
import Expected.QuicStreamFrameRISCV64GateImage
import Proofs.QuicStreamFrameRISCV64PairSites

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

structure HeaderReady (l : Load .linuxRV) (a : Invocation) (fit : representable a.b.q)
    (t : RAMMachine) : Prop where
  exitAt : ExitAt l a t 310
  filled : Filling .linuxRV a.b fit (bytes a a.initial) (bytes a t)
    (saved a.initial) (stagedReader a.b.q fit) (headerBytes a.b.q fit)
  stream : HasWord t 18 a.b.stream
  request : HasWord t 20 a.b.request
  packet : HasWord t 21 a.b.packet
  report : HasWord t 23 a.b.report
  count : HasWord t 24 (lengthValue a.b.q fit)
  total : HasWord t 22 (frameSize a.b.q fit)
  selectedFin : HasWord t 6 (finWord (plan a.b.q fit).fin)

def pairLog (b : Buffers) (fit : representable b.q) : List Event :=
  [⟨address b.entry 294,fetchWidth (address b.entry 294) 294,[(.read,localPtr .linuxRV b 48,1)]⟩,
   ⟨address b.entry 298,fetchWidth (address b.entry 298) 298,[(.write,pairPtr b fit,1)]⟩,
   ⟨address b.entry 302,fetchWidth (address b.entry 302) 302,[(.read,localPtr .linuxRV b 48+1,1)]⟩,
   ⟨address b.entry 306,fetchWidth (address b.entry 306) 306,[(.write,pairPtr b fit+1,1)]⟩]

theorem pairScope (e : Loaded l a) (reach : reachesReader a.b.q fit) : Scoped .linuxRV a.b (pairLog a.b fit) := by
  have g := e.geometry
  have fw (j : Nat) : 0 < fetchWidth (address a.b.entry j) j ∧ fetchWidth (address a.b.entry j) j ≤ 4 := by
    unfold fetchWidth
    split <;> decide
  refine Scoped.cons (g.observed (d := 294)
    (by change 294 + _ ≤ 424;have := (fw 294).2;omega) (fw 294).1 (singleAccess
      (x := (.read,localPtr .linuxRV a.b 48,1)) (show reads .linuxRV a.b (localPtr .linuxRV a.b 48) 1 from
        .inr (.inr (.inr (.inr g.pairRead.1)))))) ?_
  refine Scoped.cons (g.observed (d := 298)
    (by change 298 + _ ≤ 424;have := (fw 298).2;omega) (fw 298).1 (singleAccess
      (x := (.write,pairPtr a.b fit,1)) (show writes .linuxRV a.b (pairPtr a.b fit) 1 from
        .inr (.inl (g.pairRange reach).1)))) ?_
  refine Scoped.cons (g.observed (d := 302)
    (by change 302 + _ ≤ 424;have := (fw 302).2;omega) (fw 302).1 (singleAccess
      (x := (.read,localPtr .linuxRV a.b 48+1,1)) (show reads .linuxRV a.b (localPtr .linuxRV a.b 48+1) 1 from
        .inr (.inr (.inr (.inr g.pairRead.2)))))) ?_
  refine Scoped.cons (g.observed (d := 306)
    (by change 306 + _ ≤ 424;have := (fw 306).2;omega) (fw 306).1 (singleAccess
      (x := (.write,pairPtr a.b fit+1,1)) (show writes .linuxRV a.b (pairPtr a.b fit+1) 1 from
        .inr (.inl (g.pairRange reach).2)))) ?_
  exact .empty


end Quic.StreamFrame.RISCV64
