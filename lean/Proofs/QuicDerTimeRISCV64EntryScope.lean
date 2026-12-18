import Proofs.QuicDerTimeRISCV64Begin

noncomputable section
namespace Quic.DerTime.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes Heap Block Write readLE)
open Quic.HeapFree.Registered (Event inside returnPC)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.DerTime.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)

set_option maxRecDepth 25000
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

variable {a : Invocation} {load : Load .linuxRV} {s t : RAMMachine}

theorem frameStore (e : Loaded load a) (d w : Nat)
    (fit : d+w ≤ 176) (pos : 0 < w) :
    inside (a.b.scratch .linuxRV) (frameBase a.b + BitVec.ofNat 64 d) w := by
  exact e.geometry.frameWord fit pos

theorem pushScope (e : Loaded load a) :
    Scoped .linuxRV a.b (pushLog a.b) := by
  have g := e.geometry
  have len : (a.b.code .linuxRV).size = 484 := rfl
  refine Scoped.cons (g.observed (d := 0) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 2) (w := 2) (by rw [len];decide) (by decide) (singleAccess (show Allowed .linuxRV a.b (.write,frameBase a.b + 0,8) from .inr (frameStore e 0 8 (by decide) (by decide))))) ?_
  refine Scoped.cons (g.observed (d := 4) (w := 4) (by rw [len];decide) (by decide) (singleAccess (show Allowed .linuxRV a.b (.write,frameBase a.b + 8,8) from .inr (frameStore e 8 8 (by decide) (by decide))))) ?_
  refine Scoped.cons (g.observed (d := 6) (w := 2) (by rw [len];decide) (by decide) (singleAccess (show Allowed .linuxRV a.b (.write,frameBase a.b + 16,8) from .inr (frameStore e 16 8 (by decide) (by decide))))) ?_
  refine Scoped.cons (g.observed (d := 8) (w := 4) (by rw [len];decide) (by decide) (singleAccess (show Allowed .linuxRV a.b (.write,frameBase a.b + 24,8) from .inr (frameStore e 24 8 (by decide) (by decide))))) ?_
  refine Scoped.cons (g.observed (d := 10) (w := 2) (by rw [len];decide) (by decide) (singleAccess (show Allowed .linuxRV a.b (.write,frameBase a.b + 32,8) from .inr (frameStore e 32 8 (by decide) (by decide))))) ?_
  refine Scoped.cons (g.observed (d := 12) (w := 4) (by rw [len];decide) (by decide) (singleAccess (show Allowed .linuxRV a.b (.write,frameBase a.b + 40,8) from .inr (frameStore e 40 8 (by decide) (by decide))))) ?_
  refine Scoped.cons (g.observed (d := 14) (w := 2) (by rw [len];decide) (by decide) (singleAccess (show Allowed .linuxRV a.b (.write,frameBase a.b + 48,8) from .inr (frameStore e 48 8 (by decide) (by decide))))) ?_
  refine Scoped.cons (g.observed (d := 16) (w := 4) (by rw [len];decide) (by decide) (singleAccess (show Allowed .linuxRV a.b (.write,frameBase a.b + 56,8) from .inr (frameStore e 56 8 (by decide) (by decide))))) ?_
  refine Scoped.cons (g.observed (d := 18) (w := 2) (by rw [len];decide) (by decide) (singleAccess (show Allowed .linuxRV a.b (.write,frameBase a.b + 64,8) from .inr (frameStore e 64 8 (by decide) (by decide))))) ?_
  refine Scoped.cons (g.observed (d := 20) (w := 4) (by rw [len];decide) (by decide) (singleAccess (show Allowed .linuxRV a.b (.write,frameBase a.b + 72,8) from .inr (frameStore e 72 8 (by decide) (by decide))))) ?_
  refine Scoped.cons (g.observed (d := 22) (w := 2) (by rw [len];decide) (by decide) (singleAccess (show Allowed .linuxRV a.b (.write,frameBase a.b + 80,8) from .inr (frameStore e 80 8 (by decide) (by decide))))) ?_
  refine Scoped.cons (g.observed (d := 24) (w := 4) (by rw [len];decide) (by decide) (singleAccess (show Allowed .linuxRV a.b (.write,frameBase a.b + 88,8) from .inr (frameStore e 88 8 (by decide) (by decide))))) ?_
  refine Scoped.cons (g.observed (d := 26) (w := 2) (by rw [len];decide) (by decide) (singleAccess (show Allowed .linuxRV a.b (.write,frameBase a.b + 96,8) from .inr (frameStore e 96 8 (by decide) (by decide))))) ?_
  exact Scoped.empty

theorem headerScope (e : Loaded load a) :
    Scoped .linuxRV a.b (headerLog a.b) := by
  have g := e.geometry
  have len : (a.b.code .linuxRV).size = 484 := rfl
  obtain ⟨h0,h1,h2⟩ := tlvCells e
  refine Scoped.cons (g.observed (d := 28) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 30) (w := 4) (by rw [len];decide) (by decide) (singleAccess (show Allowed .linuxRV a.b (.read,a.b.tlv,8) from .inl h0))) ?_
  refine Scoped.cons (g.observed (d := 34) (w := 4) (by rw [len];decide) (by decide) (singleAccess (show Allowed .linuxRV a.b (.read,a.b.tlv+8,8) from .inl h1))) ?_
  refine Scoped.cons (g.observed (d := 38) (w := 4) (by rw [len];decide) (by decide) (singleAccess (show Allowed .linuxRV a.b (.read,a.b.tlv+16,8) from .inl h2))) ?_
  refine Scoped.cons (g.observed (d := 42) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 46) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem test23Scope (e : Loaded load a) :
    Scoped .linuxRV a.b (test23Log a.b) := by
  have g := e.geometry
  have len : (a.b.code .linuxRV).size = 484 := rfl
  refine Scoped.cons (g.observed (d := 50) (w := 2) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 52) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem test24Scope (e : Loaded load a) :
    Scoped .linuxRV a.b (test24Log a.b) := by
  have g := e.geometry
  have len : (a.b.code .linuxRV).size = 484 := rfl
  refine Scoped.cons (g.observed (d := 56) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 58) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem test15Scope (e : Loaded load a) :
    Scoped .linuxRV a.b (test15Log a.b) := by
  have g := e.geometry
  have len : (a.b.code .linuxRV).size = 484 := rfl
  refine Scoped.cons (g.observed (d := 62) (w := 2) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 64) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem test13Scope (e : Loaded load a) :
    Scoped .linuxRV a.b (test13Log a.b) := by
  have g := e.geometry
  have len : (a.b.code .linuxRV).size = 484 := rfl
  refine Scoped.cons (g.observed (d := 72) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 74) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem set2Scope (e : Loaded load a) :
    Scoped .linuxRV a.b (set2Log a.b) := by
  have g := e.geometry
  have len : (a.b.code .linuxRV).size = 484 := rfl
  refine Scoped.cons (g.observed (d := 78) (w := 2) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem set4Scope (e : Loaded load a) :
    Scoped .linuxRV a.b (set4Log a.b) := by
  have g := e.geometry
  have len : (a.b.code .linuxRV).size = 484 := rfl
  refine Scoped.cons (g.observed (d := 68) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 70) (w := 2) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem zoneScope (e : Loaded load a) (pos : 0 < a.input.content.length) :
    Scoped .linuxRV a.b (zoneLog a.b a.input) := by
  have g := e.geometry
  have len : (a.b.code .linuxRV).size = 484 := rfl
  refine Scoped.cons (g.observed (d := 80) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 84) (w := 4) (by rw [len];decide) (by decide) (singleAccess (show Allowed .linuxRV a.b (.read,zoneAddr a.b a.input,1) from .inr (.inl (e.source.lastInside g pos))))) ?_
  refine Scoped.cons (g.observed (d := 88) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 92) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem initializeScope (e : Loaded load a) :
    Scoped .linuxRV a.b (initializeLog a.b) := by
  have g := e.geometry
  have len : (a.b.code .linuxRV).size = 484 := rfl
  refine Scoped.cons (g.observed (d := 96) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 100) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem formatScope (e : Loaded load a) :
    Scoped .linuxRV a.b (formatLog a.b a.input) := by
  unfold formatLog
  refine (test23Scope e).append ?_
  split
  · refine (test13Scope e).append ?_
    split
    · exact set2Scope e
    · exact Scoped.empty
  · refine (test24Scope e).append ?_
    split
    · refine (test15Scope e).append ?_
      split
      · exact set4Scope e
      · exact Scoped.empty
    · exact Scoped.empty

end Quic.DerTime.RISCV64
