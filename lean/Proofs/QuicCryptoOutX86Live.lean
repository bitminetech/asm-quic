import Proofs.QuicCryptoOutX86Limits
import Proofs.QuicCryptoOutX86Slot
import Proofs.QuicCryptoOutScope
import Proofs.QuicCryptoOutWords

namespace Quic.CryptoOut.X86_64

open X86
open Quic.Baseline Quic.CryptoOut.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)
open Quic.StreamAdvance.X86_64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 3500000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : Cpu}

theorem frameStore (e : Loaded load a) (d n : Nat) (fit : d+n ≤ 72) (pos : 0 < n) :
    inside (a.b.scratch os.profile) (frameBase a.b + BitVec.ofNat 64 d) n := by
  rw [frame_eq _ os]
  exact e.geometry.frameWord (by cases os <;> exact fit) pos

theorem pushStore (e : Loaded load a) (k : Nat) (lo : 8 ≤ k) (hi : k ≤ 72) :
    inside (a.b.scratch os.profile) (a.b.sp - BitVec.ofNat 64 k) 8 := by
  have addr : a.b.sp - BitVec.ofNat 64 k = frameBase a.b + BitVec.ofNat 64 (72-k) := by
    unfold frameBase
    have sum : BitVec.ofNat 64 (72-k) + BitVec.ofNat 64 k = 72 := by
      rw [← BitVec.ofNat_add,Nat.sub_add_cancel hi];rfl
    bv_omega
  rw [addr]
  exact frameStore e _ 8 (by omega) (by decide)

theorem pushScope (e : Loaded load a) :
    Scoped os.profile a.b (pushLog a.b) := by
  have g := e.geometry
  have len : (a.b.code os.profile).size = 256 := size os a.b
  refine Scoped.cons (g.observed (d := 0) (w := 1) (by rw [len];decide) (by decide) (singleAccess (show Allowed os.profile a.b (.write, a.b.sp - 8, 8) from .inr (pushStore e 8 (by decide) (by decide))))) ?_
  refine Scoped.cons (g.observed (d := 1) (w := 1) (by rw [len];decide) (by decide) (singleAccess (show Allowed os.profile a.b (.write, a.b.sp - 16, 8) from .inr (pushStore e 16 (by decide) (by decide))))) ?_
  refine Scoped.cons (g.observed (d := 2) (w := 2) (by rw [len];decide) (by decide) (singleAccess (show Allowed os.profile a.b (.write, a.b.sp - 24, 8) from .inr (pushStore e 24 (by decide) (by decide))))) ?_
  refine Scoped.cons (g.observed (d := 4) (w := 2) (by rw [len];decide) (by decide) (singleAccess (show Allowed os.profile a.b (.write, a.b.sp - 32, 8) from .inr (pushStore e 32 (by decide) (by decide))))) ?_
  exact Scoped.empty

theorem beginScope (e : Loaded load a) :
    Scoped os.profile a.b (beginLog a.b) := by
  have g := e.geometry
  have len : (a.b.code os.profile).size = 256 := size os a.b
  have orig : View a.b (original a) (original a) := fun _ _ => rfl
  obtain ⟨_,w0,w1,w2⟩ := orig.inputs g e.input
  refine Scoped.cons (g.observed (d := 6) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 10) (w := 3) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 13) (w := 3) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 16) (w := 3) (by rw [len];decide) (by decide) (singleAccess (show Allowed os.profile a.b (.read, a.b.args,8) from w0.scope))) ?_
  refine Scoped.cons (g.observed (d := 19) (w := 3) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 22) (w := 4) (by rw [len];decide) (by decide) (singleAccess (show Allowed os.profile a.b (.read, a.b.args+8,8) from w1.scope))) ?_
  refine Scoped.cons (g.observed (d := 26) (w := 3) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 29) (w := 4) (by rw [len];decide) (by decide) (singleAccess (show Allowed os.profile a.b (.read, a.b.args+16,8) from w2.scope))) ?_
  exact Scoped.empty

theorem gateScope (e : Loaded load a) :
    Scoped os.profile a.b (gateLog a.b) := by
  have g := e.geometry
  have len : (a.b.code os.profile).size = 256 := size os a.b
  refine Scoped.cons (g.observed (d := 33) (w := 4) (by rw [len];decide) (by decide) (singleAccess (show Allowed os.profile a.b (.write, frameBase a.b,8) from .inr (by simpa using frameStore e 0 8 (by decide) (by decide))))) ?_
  refine Scoped.cons (g.observed (d := 37) (w := 7) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 44) (w := 6) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem slotScope (e : Loaded load a) :
    Scoped os.profile a.b (slotLog a.b a.x.request.slot) := by
  have g := e.geometry
  have len : (a.b.code os.profile).size = 256 := size os a.b
  have orig : View a.b (original a) (original a) := fun _ _ => rfl
  have ctrl := e.input.control g (orig.inputs g e.input).1
  refine Scoped.cons (g.observed (d := 70) (w := 5) (by rw [len];decide) (by decide) (singleAccess (show Allowed os.profile a.b (.read, a.b.state + BitVec.ofNat 64 a.x.request.slot,8) from ctrl.2.1.scope))) ?_
  refine Scoped.cons (g.observed (d := 75) (w := 2) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem queueScope (e : Loaded load a) :
    Scoped os.profile a.b (queueLog a.b a.x.request.slot) := by
  have g := e.geometry
  have len : (a.b.code os.profile).size = 256 := size os a.b
  have orig : View a.b (original a) (original a) := fun _ _ => rfl
  have ctrl := e.input.control g (orig.inputs g e.input).1
  refine Scoped.cons (g.observed (d := 138) (w := 7) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 145) (w := 3) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 148) (w := 5) (by rw [len];decide) (by decide) (singleAccess (show Allowed os.profile a.b (.read, a.b.state + BitVec.ofNat 64 a.x.request.slot+8,8) from ctrl.2.2.scope))) ?_
  refine Scoped.cons (g.observed (d := 153) (w := 2) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem transcriptScope (e : Loaded load a) :
    Scoped os.profile a.b (transcriptLog a.b a.x.request.transcript) := by
  have g := e.geometry
  have len : (a.b.code os.profile).size = 256 := size os a.b
  have orig : View a.b (original a) (original a) := fun _ _ => rfl
  have ctrl := e.input.control g (orig.inputs g e.input).1
  refine Scoped.cons (g.observed (d := 50) (w := 7) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 57) (w := 3) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 60) (w := 4) (by rw [len];decide) (by decide) (singleAccess (show Allowed os.profile a.b (.read, a.b.state + BitVec.ofNat 64 a.x.request.transcript,8) from ctrl.1.scope))) ?_
  refine Scoped.cons (g.observed (d := 64) (w := 6) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty


end Quic.CryptoOut.X86_64
