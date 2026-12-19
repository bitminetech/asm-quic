import Proofs.QuicCryptoOutRISCV64Limits
import Proofs.QuicCryptoOutRISCV64Slot
import Proofs.QuicCryptoOutScope
import Proofs.QuicCryptoOutWords

noncomputable section
namespace Quic.CryptoOut.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes Heap Block Write readLE)
open Quic.HeapFree.Registered (Event inside returnPC)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.CryptoOut.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)

set_option maxRecDepth 25000
set_option maxHeartbeats 6000000
set_option linter.unusedSimpArgs false

variable {a : Invocation} {load : Load .linuxRV} {s t : RAMMachine}

theorem frameStore (e : Loaded load a) (d n : Nat) (fit : d+n ≤ 128) (pos : 0 < n) :
    inside (a.b.scratch .linuxRV) (frameBase a.b + BitVec.ofNat 64 d) n := by
  rw [frame_eq _]
  exact e.geometry.frameWord (fit) pos

theorem pushScope (e : Loaded load a) :
    Scoped .linuxRV a.b (pushLog a.b) := by
  have g := e.geometry
  have len : (a.b.code .linuxRV).size = 222 := rfl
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
  have len : (a.b.code .linuxRV).size = 222 := rfl
  have orig : View a.b (original a) (original a) := fun _ _ => rfl
  obtain ⟨_,w0,w1,w2⟩ := orig.inputs g e.input
  refine Scoped.cons (g.observed (d := 22) (w := 2) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 24) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 26) (w := 4) (by rw [len];decide) (by decide) (singleAccess (show Allowed .linuxRV a.b (.read, a.b.args,8) from w0.scope))) ?_
  refine Scoped.cons (g.observed (d := 30) (w := 2) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 32) (w := 4) (by rw [len];decide) (by decide) (singleAccess (show Allowed .linuxRV a.b (.read, a.b.args+8,8) from w1.scope))) ?_
  refine Scoped.cons (g.observed (d := 36) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 38) (w := 4) (by rw [len];decide) (by decide) (singleAccess (show Allowed .linuxRV a.b (.read, a.b.args+16,8) from w2.scope))) ?_
  exact Scoped.empty

theorem gateScope (e : Loaded load a) :
    Scoped .linuxRV a.b (gateLog a.b) := by
  have g := e.geometry
  have len : (a.b.code .linuxRV).size = 222 := rfl
  refine Scoped.cons (g.observed (d := 42) (w := 2) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 44) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 46) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem slotScope (e : Loaded load a) :
    Scoped .linuxRV a.b (slotLog a.b a.x.request.slot) := by
  have g := e.geometry
  have len : (a.b.code .linuxRV).size = 222 := rfl
  have orig : View a.b (original a) (original a) := fun _ _ => rfl
  have ctrl := e.input.control g (orig.inputs g e.input).1
  refine Scoped.cons (g.observed (d := 68) (w := 4) (by rw [len];decide) (by decide) (singleAccess (show Allowed .linuxRV a.b (.read, a.b.state + BitVec.ofNat 64 a.x.request.slot,8) from ctrl.2.1.scope))) ?_
  refine Scoped.cons (g.observed (d := 72) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem queueScope (e : Loaded load a) :
    Scoped .linuxRV a.b (queueLog a.b a.x.request.slot) := by
  have g := e.geometry
  have len : (a.b.code .linuxRV).size = 222 := rfl
  have orig : View a.b (original a) (original a) := fun _ _ => rfl
  have ctrl := e.input.control g (orig.inputs g e.input).1
  refine Scoped.cons (g.observed (d := 112) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 114) (w := 2) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 116) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 120) (w := 4) (by rw [len];decide) (by decide) (singleAccess (show Allowed .linuxRV a.b (.read, a.b.state + BitVec.ofNat 64 a.x.request.slot+8,8) from ctrl.2.2.scope))) ?_
  refine Scoped.cons (g.observed (d := 124) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem transcriptScope (e : Loaded load a) :
    Scoped .linuxRV a.b (transcriptLog a.b a.x.request.transcript) := by
  have g := e.geometry
  have len : (a.b.code .linuxRV).size = 222 := rfl
  have orig : View a.b (original a) (original a) := fun _ _ => rfl
  have ctrl := e.input.control g (orig.inputs g e.input).1
  refine Scoped.cons (g.observed (d := 50) (w := 2) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 52) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 56) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 60) (w := 4) (by rw [len];decide) (by decide) (singleAccess (show Allowed .linuxRV a.b (.read, a.b.state + BitVec.ofNat 64 a.x.request.transcript,8) from ctrl.1.scope))) ?_
  refine Scoped.cons (g.observed (d := 64) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty


end Quic.CryptoOut.RISCV64
