import Proofs.QuicSegmentAddRISCV64Request
import Proofs.QuicSegmentAddFields


noncomputable section
namespace Quic.SegmentAdd.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes Heap Block Write readLE)
open Quic.HeapFree.Registered (Event inside returnPC)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.SegmentAdd.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)

set_option maxRecDepth 25000
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

variable {a : Invocation} {load : Load .linuxRV} {s t : RAMMachine}


variable {m n : Bytes} {g : Gap} {node : Nat}

structure StartCopy (a : Invocation) (s : RAMMachine) (m : Bytes) (g : Gap) (node : Nat) : Prop where
  iter : Iteration a s 168 (g.headers node (allocatedArena m g)) g.start node
  locals : Locals a s g
  dest : HasWord s 5 (recordPtr a.b node + 24)
  count : HasWord s 6 (BitVec.ofNat 64 g.length)

theorem StackBank (e : Loaded load a) (h : Bank a m)
    (same : StackSame .linuxRV a.b m n) : Bank a n := by
  intro j hj
  exact (same _ (save_cell e j hj).read).trans (h j hj)

def headerLog (b : Buffers) (g : Gap) (node : Nat) : List Event :=
  [⟨b.entry + 140,4,[]⟩,
   ⟨b.entry + 144,4,[(.write,recordPtr b node,8)]⟩,
   ⟨b.entry + 148,4,[(.write,recordPtr b node + 8,8)]⟩,
   ⟨b.entry + 152,4,[]⟩,
   ⟨b.entry + 156,4,[(.write,recordPtr b node + 16,8)]⟩,
   ⟨b.entry + 160,4,[(.write,recordPtr b g.link,8)]⟩,
   ⟨b.entry + 164,4,[]⟩,
   ⟨b.entry + 166,2,[]⟩]

theorem headerScope (e : Loaded load a) (room : Space a.b a.x.request g node) :
    Scoped .linuxRV a.b (headerLog a.b g node) := by
  have geo := e.geometry
  have len : (a.b.code .linuxRV).size = 234 := rfl
  refine Scoped.cons (geo.observed (d := 140) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (geo.observed (d := 144) (w := 4) (by rw [len];decide) (by decide) (singleAccess (show Allowed .linuxRV a.b (.write,recordPtr a.b node,8) from .inr (.inl room.head.hit)))) ?_
  refine Scoped.cons (geo.observed (d := 148) (w := 4) (by rw [len];decide) (by decide) (singleAccess (show Allowed .linuxRV a.b (.write,recordPtr a.b node + 8,8) from .inr (.inl room.offset.hit)))) ?_
  refine Scoped.cons (geo.observed (d := 152) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (geo.observed (d := 156) (w := 4) (by rw [len];decide) (by decide) (singleAccess (show Allowed .linuxRV a.b (.write,recordPtr a.b node + 16,8) from .inr (.inl room.count.hit)))) ?_
  refine Scoped.cons (geo.observed (d := 160) (w := 4) (by rw [len];decide) (by decide) (singleAccess (show Allowed .linuxRV a.b (.write,recordPtr a.b g.link,8) from .inr (.inl room.link.hit)))) ?_
  refine Scoped.cons (geo.observed (d := 164) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (geo.observed (d := 166) (w := 2) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

end Quic.SegmentAdd.RISCV64
