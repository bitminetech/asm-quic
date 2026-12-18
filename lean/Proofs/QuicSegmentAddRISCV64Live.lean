import Proofs.QuicSegmentAddRISCV64Return
import Proofs.QuicSegmentAddHandoff
import Proofs.QuicSegmentAddBaseline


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

theorem frameStore (e : Loaded load a) (d w : Nat)
    (fit : d+w ≤ 128) (pos : 0 < w) :
    inside (a.b.scratch .linuxRV) (frameBase a.b + BitVec.ofNat 64 d) w := by
  exact e.geometry.frameWord fit pos

theorem pushScope (e : Loaded load a) :
    Scoped .linuxRV a.b (pushLog a.b) := by
  have g := e.geometry
  have len : (a.b.code .linuxRV).size = 234 := rfl
  refine Scoped.cons (g.observed (d := 0) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 2) (w := 2) (by rw [len];decide) (by decide) (singleAccess (show Allowed .linuxRV a.b (.write,frameBase a.b+0,8) from .inr (.inr (frameStore e 0 8 (by decide) (by decide)))))) ?_
  refine Scoped.cons (g.observed (d := 4) (w := 4) (by rw [len];decide) (by decide) (singleAccess (show Allowed .linuxRV a.b (.write,frameBase a.b+8,8) from .inr (.inr (frameStore e 8 8 (by decide) (by decide)))))) ?_
  refine Scoped.cons (g.observed (d := 6) (w := 2) (by rw [len];decide) (by decide) (singleAccess (show Allowed .linuxRV a.b (.write,frameBase a.b+16,8) from .inr (.inr (frameStore e 16 8 (by decide) (by decide)))))) ?_
  refine Scoped.cons (g.observed (d := 8) (w := 4) (by rw [len];decide) (by decide) (singleAccess (show Allowed .linuxRV a.b (.write,frameBase a.b+24,8) from .inr (.inr (frameStore e 24 8 (by decide) (by decide)))))) ?_
  refine Scoped.cons (g.observed (d := 10) (w := 2) (by rw [len];decide) (by decide) (singleAccess (show Allowed .linuxRV a.b (.write,frameBase a.b+32,8) from .inr (.inr (frameStore e 32 8 (by decide) (by decide)))))) ?_
  refine Scoped.cons (g.observed (d := 12) (w := 4) (by rw [len];decide) (by decide) (singleAccess (show Allowed .linuxRV a.b (.write,frameBase a.b+40,8) from .inr (.inr (frameStore e 40 8 (by decide) (by decide)))))) ?_
  refine Scoped.cons (g.observed (d := 14) (w := 2) (by rw [len];decide) (by decide) (singleAccess (show Allowed .linuxRV a.b (.write,frameBase a.b+48,8) from .inr (.inr (frameStore e 48 8 (by decide) (by decide)))))) ?_
  refine Scoped.cons (g.observed (d := 16) (w := 4) (by rw [len];decide) (by decide) (singleAccess (show Allowed .linuxRV a.b (.write,frameBase a.b+56,8) from .inr (.inr (frameStore e 56 8 (by decide) (by decide)))))) ?_
  refine Scoped.cons (g.observed (d := 18) (w := 2) (by rw [len];decide) (by decide) (singleAccess (show Allowed .linuxRV a.b (.write,frameBase a.b+64,8) from .inr (.inr (frameStore e 64 8 (by decide) (by decide)))))) ?_
  refine Scoped.cons (g.observed (d := 20) (w := 4) (by rw [len];decide) (by decide) (singleAccess (show Allowed .linuxRV a.b (.write,frameBase a.b+72,8) from .inr (.inr (frameStore e 72 8 (by decide) (by decide)))))) ?_
  refine Scoped.cons (g.observed (d := 22) (w := 2) (by rw [len];decide) (by decide) (singleAccess (show Allowed .linuxRV a.b (.write,frameBase a.b+80,8) from .inr (.inr (frameStore e 80 8 (by decide) (by decide)))))) ?_
  refine Scoped.cons (g.observed (d := 24) (w := 4) (by rw [len];decide) (by decide) (singleAccess (show Allowed .linuxRV a.b (.write,frameBase a.b+88,8) from .inr (.inr (frameStore e 88 8 (by decide) (by decide)))))) ?_
  refine Scoped.cons (g.observed (d := 26) (w := 2) (by rw [len];decide) (by decide) (singleAccess (show Allowed .linuxRV a.b (.write,frameBase a.b+96,8) from .inr (.inr (frameStore e 96 8 (by decide) (by decide)))))) ?_
  exact Scoped.empty

theorem exitScope (e : Loaded load a) :
    Scoped .linuxRV a.b (exitLog a.b) := by
  have g := e.geometry
  have len : (a.b.code .linuxRV).size = 234 := rfl
  refine Scoped.cons (g.observed (d := 202) (w := 2) (by rw [len];decide) (by decide) (singleAccess (show Allowed .linuxRV a.b (.read,frameBase a.b+0,8) from .inr (.inr (.inr (Geometry.inStack (frameStore e 0 8 (by decide) (by decide)))))))) ?_
  refine Scoped.cons (g.observed (d := 204) (w := 4) (by rw [len];decide) (by decide) (singleAccess (show Allowed .linuxRV a.b (.read,frameBase a.b+8,8) from .inr (.inr (.inr (Geometry.inStack (frameStore e 8 8 (by decide) (by decide)))))))) ?_
  refine Scoped.cons (g.observed (d := 206) (w := 2) (by rw [len];decide) (by decide) (singleAccess (show Allowed .linuxRV a.b (.read,frameBase a.b+16,8) from .inr (.inr (.inr (Geometry.inStack (frameStore e 16 8 (by decide) (by decide)))))))) ?_
  refine Scoped.cons (g.observed (d := 208) (w := 4) (by rw [len];decide) (by decide) (singleAccess (show Allowed .linuxRV a.b (.read,frameBase a.b+24,8) from .inr (.inr (.inr (Geometry.inStack (frameStore e 24 8 (by decide) (by decide)))))))) ?_
  refine Scoped.cons (g.observed (d := 210) (w := 2) (by rw [len];decide) (by decide) (singleAccess (show Allowed .linuxRV a.b (.read,frameBase a.b+32,8) from .inr (.inr (.inr (Geometry.inStack (frameStore e 32 8 (by decide) (by decide)))))))) ?_
  refine Scoped.cons (g.observed (d := 212) (w := 4) (by rw [len];decide) (by decide) (singleAccess (show Allowed .linuxRV a.b (.read,frameBase a.b+40,8) from .inr (.inr (.inr (Geometry.inStack (frameStore e 40 8 (by decide) (by decide)))))))) ?_
  refine Scoped.cons (g.observed (d := 214) (w := 2) (by rw [len];decide) (by decide) (singleAccess (show Allowed .linuxRV a.b (.read,frameBase a.b+48,8) from .inr (.inr (.inr (Geometry.inStack (frameStore e 48 8 (by decide) (by decide)))))))) ?_
  refine Scoped.cons (g.observed (d := 216) (w := 4) (by rw [len];decide) (by decide) (singleAccess (show Allowed .linuxRV a.b (.read,frameBase a.b+56,8) from .inr (.inr (.inr (Geometry.inStack (frameStore e 56 8 (by decide) (by decide)))))))) ?_
  refine Scoped.cons (g.observed (d := 218) (w := 2) (by rw [len];decide) (by decide) (singleAccess (show Allowed .linuxRV a.b (.read,frameBase a.b+64,8) from .inr (.inr (.inr (Geometry.inStack (frameStore e 64 8 (by decide) (by decide)))))))) ?_
  refine Scoped.cons (g.observed (d := 220) (w := 4) (by rw [len];decide) (by decide) (singleAccess (show Allowed .linuxRV a.b (.read,frameBase a.b+72,8) from .inr (.inr (.inr (Geometry.inStack (frameStore e 72 8 (by decide) (by decide)))))))) ?_
  refine Scoped.cons (g.observed (d := 222) (w := 2) (by rw [len];decide) (by decide) (singleAccess (show Allowed .linuxRV a.b (.read,frameBase a.b+80,8) from .inr (.inr (.inr (Geometry.inStack (frameStore e 80 8 (by decide) (by decide)))))))) ?_
  refine Scoped.cons (g.observed (d := 224) (w := 4) (by rw [len];decide) (by decide) (singleAccess (show Allowed .linuxRV a.b (.read,frameBase a.b+88,8) from .inr (.inr (.inr (Geometry.inStack (frameStore e 88 8 (by decide) (by decide)))))))) ?_
  refine Scoped.cons (g.observed (d := 226) (w := 2) (by rw [len];decide) (by decide) (singleAccess (show Allowed .linuxRV a.b (.read,frameBase a.b+96,8) from .inr (.inr (.inr (Geometry.inStack (frameStore e 96 8 (by decide) (by decide)))))))) ?_
  refine Scoped.cons (g.observed (d := 228) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 230) (w := 2) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

abbrev Bank (a : Invocation) (m : Bytes) :=
  Spill (saveBase a.b) (saved a) m

structure Live (a : Invocation) (s : RAMMachine) (off : Nat) : Prop where
  pc : s.regs.get? .PC = some (address a.b.entry off)
  frame : Framed a s
  stack : HasWord s 2 (frameBase a.b)
  bank : Bank a (bytes a s)
  out : HasWord s 9 a.b.outcome


structure Iteration (a : Invocation) (s : RAMMachine) (off : Nat)
    (m : Bytes) (pos anchor : Nat) : Prop where
  active : Live a s off
  state : HasWord s 25 (a.b.state)
  limit : HasWord s 21 (BitVec.ofNat 64 a.x.request.stop)
  position : HasWord s 19 (BitVec.ofNat 64 pos)
  source : HasWord s 20 (a.b.data + BitVec.ofNat 64 (a.x.request.source pos))
  link : HasWord s 22 (a.b.state + BitVec.ofNat 64 (anchor))
  arena : Mirror a.b.extent (view (bytes a s) a.b.state) m

end Quic.SegmentAdd.RISCV64
