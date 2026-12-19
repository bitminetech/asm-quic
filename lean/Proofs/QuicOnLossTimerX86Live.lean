import Proofs.QuicOnLossTimerX86Begin
import Proofs.QuicOnLossTimerWords

namespace Quic.OnLossTimer.X86_64

open X86
open Quic.Baseline Quic.OnLossTimer.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)
open Quic.StreamAdvance.X86_64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 3500000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : Cpu}

theorem frameStore (e : Loaded load a) (d n : Nat) (fit : d+n ≤ 120) (pos : 0 < n) :
    inside (a.b.scratch os.profile) (frameBase a.b + BitVec.ofNat 64 d) n := by
  rw [frame_eq _ os]
  exact e.geometry.frameWord (by cases os <;> exact fit) pos

theorem pushStore (e : Loaded load a) (k : Nat) (lo : 8 ≤ k) (hi : k ≤ 120) :
    inside (a.b.scratch os.profile) (a.b.sp - BitVec.ofNat 64 k) 8 := by
  have addr : a.b.sp - BitVec.ofNat 64 k = frameBase a.b + BitVec.ofNat 64 (120-k) := by
    unfold frameBase
    have sum : BitVec.ofNat 64 (120-k) + BitVec.ofNat 64 k = 120 := by
      rw [← BitVec.ofNat_add,Nat.sub_add_cancel hi];rfl
    bv_omega
  rw [addr]
  exact frameStore e _ 8 (by omega) (by decide)

theorem pushScope (e : Loaded load a) :
    Scoped os.profile a.b (pushLog a.b) := by
  have g := e.geometry
  have len : (a.b.code os.profile).size = 527 := size os a.b
  refine Scoped.cons (g.observed (d := 0) (w := 1) (by rw [len];decide) (by decide) (singleAccess (show Allowed os.profile a.b (.write, a.b.sp - 8, 8) from .inr (pushStore e 8 (by decide) (by decide))))) ?_
  refine Scoped.cons (g.observed (d := 1) (w := 1) (by rw [len];decide) (by decide) (singleAccess (show Allowed os.profile a.b (.write, a.b.sp - 16, 8) from .inr (pushStore e 16 (by decide) (by decide))))) ?_
  refine Scoped.cons (g.observed (d := 2) (w := 2) (by rw [len];decide) (by decide) (singleAccess (show Allowed os.profile a.b (.write, a.b.sp - 24, 8) from .inr (pushStore e 24 (by decide) (by decide))))) ?_
  refine Scoped.cons (g.observed (d := 4) (w := 2) (by rw [len];decide) (by decide) (singleAccess (show Allowed os.profile a.b (.write, a.b.sp - 32, 8) from .inr (pushStore e 32 (by decide) (by decide))))) ?_
  refine Scoped.cons (g.observed (d := 6) (w := 2) (by rw [len];decide) (by decide) (singleAccess (show Allowed os.profile a.b (.write, a.b.sp - 40, 8) from .inr (pushStore e 40 (by decide) (by decide))))) ?_
  refine Scoped.cons (g.observed (d := 8) (w := 2) (by rw [len];decide) (by decide) (singleAccess (show Allowed os.profile a.b (.write, a.b.sp - 48, 8) from .inr (pushStore e 48 (by decide) (by decide))))) ?_
  exact Scoped.empty

theorem beginScope (e : Loaded load a) :
    Scoped os.profile a.b (beginLog a.b) := by
  have g := e.geometry
  have len : (a.b.code os.profile).size = 527 := size os a.b
  refine Scoped.cons (g.observed (d := 10) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 14) (w := 3) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 17) (w := 3) (by rw [len];decide) (by decide) (singleAccess (show Allowed os.profile a.b (.read, a.b.request,8) from .inl ⟨Nat.le_refl _,Nat.le_refl _⟩))) ?_
  refine Scoped.cons (g.observed (d := 20) (w := 3) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 23) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 27) (w := 2) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem enter (e : Loaded load a) (input : readLE (original a) a.b.request.toNat 8 = a.b.conn) :
    ∃ t, Runs a (pushLog a.b ++ beginLog a.b) a.initial t ∧
      Scoped os.profile a.b (pushLog a.b ++ beginLog a.b) ∧ Started a t := by
  obtain ⟨s,r,c⟩ := push_all e
  obtain ⟨t,k,h⟩ := beginPath e c input
  exact ⟨t,r.append k,(pushScope e).append (beginScope e),h⟩

end Quic.OnLossTimer.X86_64
