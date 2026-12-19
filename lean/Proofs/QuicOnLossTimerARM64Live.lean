import Proofs.QuicOnLossTimerARM64Begin
import Proofs.QuicOnLossTimerWords

namespace Quic.OnLossTimer.ARM64

open Arm64
open Quic.Baseline Quic.OnLossTimer.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)
open Quic.StreamAdvance.ARM64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 3500000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : State}

theorem frameStore (e : Loaded load a) (d n : Nat) (fit : d+n ≤ 128) (pos : 0 < n) :
    inside (a.b.scratch os.profile) (frameBase a.b + BitVec.ofNat 64 d) n := by
  rw [frame_eq _ os]
  exact e.geometry.frameWord (by cases os <;> exact fit) pos

theorem pushScope (e : Loaded load a) :
    Scoped os.profile a.b (pushLog a.b) := by
  have g := e.geometry
  have len : (a.b.code os.profile).size = 516 := size os a.b
  refine Scoped.cons (g.observed (d := 0) (w := 4) (by rw [len];decide) (by decide) (singleAccess (show Allowed os.profile a.b (.write, frameBase a.b + 0, 16) from .inr (frameStore e 0 16 (by decide) (by decide))))) ?_
  refine Scoped.cons (g.observed (d := 4) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 8) (w := 4) (by rw [len];decide) (by decide) (singleAccess (show Allowed os.profile a.b (.write, frameBase a.b + 16, 16) from .inr (frameStore e 16 16 (by decide) (by decide))))) ?_
  refine Scoped.cons (g.observed (d := 12) (w := 4) (by rw [len];decide) (by decide) (singleAccess (show Allowed os.profile a.b (.write, frameBase a.b + 32, 16) from .inr (frameStore e 32 16 (by decide) (by decide))))) ?_
  refine Scoped.cons (g.observed (d := 16) (w := 4) (by rw [len];decide) (by decide) (singleAccess (show Allowed os.profile a.b (.write, frameBase a.b + 48, 16) from .inr (frameStore e 48 16 (by decide) (by decide))))) ?_
  exact Scoped.empty

theorem beginScope (e : Loaded load a) :
    Scoped os.profile a.b (beginLog a.b) := by
  have g := e.geometry
  have len : (a.b.code os.profile).size = 516 := size os a.b
  refine Scoped.cons (g.observed (d := 20) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 24) (w := 4) (by rw [len];decide) (by decide) (singleAccess (show Allowed os.profile a.b (.read, a.b.request,8) from .inl ⟨Nat.le_refl _,Nat.le_refl _⟩))) ?_
  refine Scoped.cons (g.observed (d := 28) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 32) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 36) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem enter (e : Loaded load a) (input : readLE (original a) a.b.request.toNat 8 = a.b.conn) :
    ∃ t, Runs a (pushLog a.b ++ beginLog a.b) a.initial t ∧
      Scoped os.profile a.b (pushLog a.b ++ beginLog a.b) ∧ Started a t := by
  obtain ⟨s,r,c⟩ := push_all e
  obtain ⟨t,k,h⟩ := beginPath e c input
  exact ⟨t,r.append k,(pushScope e).append (beginScope e),h⟩

end Quic.OnLossTimer.ARM64
