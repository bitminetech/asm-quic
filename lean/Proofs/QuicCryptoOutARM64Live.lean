import Proofs.QuicCryptoOutARM64Limits
import Proofs.QuicCryptoOutARM64Slot
import Proofs.QuicCryptoOutScope
import Proofs.QuicCryptoOutWords

namespace Quic.CryptoOut.ARM64

open Arm64
open Quic.Baseline Quic.CryptoOut.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)
open Quic.StreamAdvance.ARM64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 3500000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : State}

theorem frameStore (e : Loaded load a) (d n : Nat) (fit : d+n ≤ 112) (pos : 0 < n) :
    inside (a.b.scratch os.profile) (frameBase a.b + BitVec.ofNat 64 d) n := by
  rw [frame_eq _ os]
  exact e.geometry.frameWord (by cases os <;> exact fit) pos

theorem pushScope (e : Loaded load a) :
    Scoped os.profile a.b (pushLog a.b) := by
  have g := e.geometry
  have len : (a.b.code os.profile).size = 268 := size os a.b
  refine Scoped.cons (g.observed (d := 0) (w := 4) (by rw [len];decide) (by decide) (singleAccess (show Allowed os.profile a.b (.write, frameBase a.b + 0, 16) from .inr (frameStore e 0 16 (by decide) (by decide))))) ?_
  refine Scoped.cons (g.observed (d := 4) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 8) (w := 4) (by rw [len];decide) (by decide) (singleAccess (show Allowed os.profile a.b (.write, frameBase a.b + 16, 16) from .inr (frameStore e 16 16 (by decide) (by decide))))) ?_
  refine Scoped.cons (g.observed (d := 12) (w := 4) (by rw [len];decide) (by decide) (singleAccess (show Allowed os.profile a.b (.write, frameBase a.b + 32, 16) from .inr (frameStore e 32 16 (by decide) (by decide))))) ?_
  refine Scoped.cons (g.observed (d := 16) (w := 4) (by rw [len];decide) (by decide) (singleAccess (show Allowed os.profile a.b (.write, frameBase a.b + 48, 16) from .inr (frameStore e 48 16 (by decide) (by decide))))) ?_
  exact Scoped.empty

theorem beginScope (e : Loaded load a) :
    Scoped os.profile a.b (beginLog a.b) := by
  have g := e.geometry
  have len : (a.b.code os.profile).size = 268 := size os a.b
  have orig : View a.b (original a) (original a) := fun _ _ => rfl
  obtain ⟨_,w0,w1,w2⟩ := orig.inputs g e.input
  refine Scoped.cons (g.observed (d := 20) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 24) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 28) (w := 4) (by rw [len];decide) (by decide) (singleAccess (show Allowed os.profile a.b (.read, a.b.args,8) from w0.scope))) ?_
  refine Scoped.cons (g.observed (d := 32) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 36) (w := 4) (by rw [len];decide) (by decide) (singleAccess (show Allowed os.profile a.b (.read, a.b.args+8,8) from w1.scope))) ?_
  refine Scoped.cons (g.observed (d := 40) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 44) (w := 4) (by rw [len];decide) (by decide) (singleAccess (show Allowed os.profile a.b (.read, a.b.args+16,8) from w2.scope))) ?_
  exact Scoped.empty

theorem gateScope (e : Loaded load a) :
    Scoped os.profile a.b (gateLog a.b) := by
  have g := e.geometry
  have len : (a.b.code os.profile).size = 268 := size os a.b
  refine Scoped.cons (g.observed (d := 48) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 52) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem slotScope (e : Loaded load a) :
    Scoped os.profile a.b (slotLog a.b a.x.request.slot) := by
  have g := e.geometry
  have len : (a.b.code os.profile).size = 268 := size os a.b
  have orig : View a.b (original a) (original a) := fun _ _ => rfl
  have ctrl := e.input.control g (orig.inputs g e.input).1
  refine Scoped.cons (g.observed (d := 76) (w := 4) (by rw [len];decide) (by decide) (singleAccess (show Allowed os.profile a.b (.read, a.b.state + BitVec.ofNat 64 a.x.request.slot,8) from ctrl.2.1.scope))) ?_
  refine Scoped.cons (g.observed (d := 80) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem queueScope (e : Loaded load a) :
    Scoped os.profile a.b (queueLog a.b a.x.request.slot) := by
  have g := e.geometry
  have len : (a.b.code os.profile).size = 268 := size os a.b
  have orig : View a.b (original a) (original a) := fun _ _ => rfl
  have ctrl := e.input.control g (orig.inputs g e.input).1
  refine Scoped.cons (g.observed (d := 132) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 136) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 140) (w := 4) (by rw [len];decide) (by decide) (singleAccess (show Allowed os.profile a.b (.read, a.b.state + BitVec.ofNat 64 a.x.request.slot+8,8) from ctrl.2.2.scope))) ?_
  refine Scoped.cons (g.observed (d := 144) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 148) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem transcriptScope (e : Loaded load a) :
    Scoped os.profile a.b (transcriptLog a.b a.x.request.transcript) := by
  have g := e.geometry
  have len : (a.b.code os.profile).size = 268 := size os a.b
  have orig : View a.b (original a) (original a) := fun _ _ => rfl
  have ctrl := e.input.control g (orig.inputs g e.input).1
  refine Scoped.cons (g.observed (d := 56) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 60) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 64) (w := 4) (by rw [len];decide) (by decide) (singleAccess (show Allowed os.profile a.b (.read, a.b.state + BitVec.ofNat 64 a.x.request.transcript,8) from ctrl.1.scope))) ?_
  refine Scoped.cons (g.observed (d := 68) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 72) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty


end Quic.CryptoOut.ARM64
