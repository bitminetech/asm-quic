import Proofs.QuicOnLossTimerRISCV64Begin
import Proofs.QuicOnLossTimerWords

noncomputable section
namespace Quic.OnLossTimer.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes Heap Block Write readLE)
open Quic.HeapFree.Registered (Event inside returnPC)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.OnLossTimer.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)

set_option maxRecDepth 25000
set_option maxHeartbeats 6000000
set_option linter.unusedSimpArgs false

variable {a : Invocation} {load : Load .linuxRV} {s t : RAMMachine}

theorem frameStore (e : Loaded load a) (d n : Nat) (fit : d+n ≤ 144) (pos : 0 < n) :
    inside (a.b.scratch .linuxRV) (frameBase a.b + BitVec.ofNat 64 d) n := by
  rw [frame_eq _]
  exact e.geometry.frameWord (fit) pos

theorem pushScope (e : Loaded load a) :
    Scoped .linuxRV a.b (pushLog a.b) := by
  have g := e.geometry
  have len : (a.b.code .linuxRV).size = 390 := rfl
  refine Scoped.cons (g.observed (d := 0) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 2) (w := 2) (by rw [len];decide) (by decide) (singleAccess (show Allowed .linuxRV a.b (.write, frameBase a.b + 0, 8) from .inr (frameStore e 0 8 (by decide) (by decide))))) ?_
  refine Scoped.cons (g.observed (d := 4) (w := 4) (by rw [len];decide) (by decide) (singleAccess (show Allowed .linuxRV a.b (.write, frameBase a.b + 8, 8) from .inr (frameStore e 8 8 (by decide) (by decide))))) ?_
  refine Scoped.cons (g.observed (d := 6) (w := 2) (by rw [len];decide) (by decide) (singleAccess (show Allowed .linuxRV a.b (.write, frameBase a.b + 16, 8) from .inr (frameStore e 16 8 (by decide) (by decide))))) ?_
  refine Scoped.cons (g.observed (d := 8) (w := 4) (by rw [len];decide) (by decide) (singleAccess (show Allowed .linuxRV a.b (.write, frameBase a.b + 24, 8) from .inr (frameStore e 24 8 (by decide) (by decide))))) ?_
  refine Scoped.cons (g.observed (d := 10) (w := 2) (by rw [len];decide) (by decide) (singleAccess (show Allowed .linuxRV a.b (.write, frameBase a.b + 32, 8) from .inr (frameStore e 32 8 (by decide) (by decide))))) ?_
  refine Scoped.cons (g.observed (d := 12) (w := 4) (by rw [len];decide) (by decide) (singleAccess (show Allowed .linuxRV a.b (.write, frameBase a.b + 40, 8) from .inr (frameStore e 40 8 (by decide) (by decide))))) ?_
  refine Scoped.cons (g.observed (d := 14) (w := 2) (by rw [len];decide) (by decide) (singleAccess (show Allowed .linuxRV a.b (.write, frameBase a.b + 48, 8) from .inr (frameStore e 48 8 (by decide) (by decide))))) ?_
  refine Scoped.cons (g.observed (d := 16) (w := 4) (by rw [len];decide) (by decide) (singleAccess (show Allowed .linuxRV a.b (.write, frameBase a.b + 56, 8) from .inr (frameStore e 56 8 (by decide) (by decide))))) ?_
  refine Scoped.cons (g.observed (d := 18) (w := 2) (by rw [len];decide) (by decide) (singleAccess (show Allowed .linuxRV a.b (.write, frameBase a.b + 64, 8) from .inr (frameStore e 64 8 (by decide) (by decide))))) ?_
  refine Scoped.cons (g.observed (d := 20) (w := 4) (by rw [len];decide) (by decide) (singleAccess (show Allowed .linuxRV a.b (.write, frameBase a.b + 72, 8) from .inr (frameStore e 72 8 (by decide) (by decide))))) ?_
  exact Scoped.empty

theorem beginScope (e : Loaded load a) :
    Scoped .linuxRV a.b (beginLog a.b) := by
  have g := e.geometry
  have len : (a.b.code .linuxRV).size = 390 := rfl
  refine Scoped.cons (g.observed (d := 22) (w := 2) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 24) (w := 4) (by rw [len];decide) (by decide) (singleAccess (show Allowed .linuxRV a.b (.read, a.b.request,8) from .inl ⟨Nat.le_refl _,Nat.le_refl _⟩))) ?_
  refine Scoped.cons (g.observed (d := 26) (w := 2) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 28) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 30) (w := 2) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 32) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem enter (e : Loaded load a) (input : readLE (original a) a.b.request.toNat 8 = a.b.conn) :
    ∃ t, Runs a (pushLog a.b ++ beginLog a.b) a.initial t ∧
      Scoped .linuxRV a.b (pushLog a.b ++ beginLog a.b) ∧ Started a t := by
  obtain ⟨s,r,c⟩ := push_all e
  obtain ⟨t,k,h⟩ := beginPath e c input
  exact ⟨t,r.append k,(pushScope e).append (beginScope e),h⟩

end Quic.OnLossTimer.RISCV64
