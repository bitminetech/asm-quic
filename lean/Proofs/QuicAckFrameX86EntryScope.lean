import Proofs.QuicAckFrameX86Entry

namespace Quic.AckFrame.X86_64

open X86
open Quic.Baseline Quic.AckFrame.Registered
open Quic.StreamFree.Registered (wordAt written submem subvalid)
open Quic.StreamAdvance.X86_64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 3500000


open EthLib.Networking.Quic (Varint)
open Quic.HeapAlloc.Registered (offset_in)
variable {os : OS} {l : Load os.profile} {a : Invocation os} {s t : Cpu}
    {k : Fin 6} {v : Varint}


variable {x : Input} {i n : Nat}
theorem frameStore (e : Loaded l a) (d n : Nat) (fit : d+n ≤ 88) (pos : 0 < n) :
    inside (a.b.scratch os.profile) (frameBase a.b + BitVec.ofNat 64 d) n := by
  rw [frame_eq _ os]
  exact e.geometry.frameWord (by cases os <;> exact fit) pos

theorem pushStore (e : Loaded l a) (k : Nat) (lo : 8 ≤ k) (hi : k ≤ 88) :
    inside (a.b.scratch os.profile) (a.b.sp - BitVec.ofNat 64 k) 8 := by
  have addr : a.b.sp - BitVec.ofNat 64 k = frameBase a.b + BitVec.ofNat 64 (88-k) := by
    unfold frameBase
    have sum : BitVec.ofNat 64 (88-k) + BitVec.ofNat 64 k = 88 := by
      rw [← BitVec.ofNat_add,Nat.sub_add_cancel hi];rfl
    bv_omega
  rw [addr]
  exact frameStore e _ 8 (by omega) (by decide)


theorem pushScope (e : Loaded l a) : Scoped os.profile a.b (pushLog a.b) := by
  have g := e.geometry
  have len : (a.b.code os.profile).size = 628 := by cases os <;> rfl
  unfold pushLog
  refine Scoped.cons (g.observed (d := 0) (w := 1) (by rw [len];decide) (by decide) (singleAccess (show Allowed os.profile a.b (.write,a.b.sp - 8,8) from .inr (.inr (pushStore e 8 (by decide) (by decide)))))) ?_
  refine Scoped.cons (g.observed (d := 1) (w := 1) (by rw [len];decide) (by decide) (singleAccess (show Allowed os.profile a.b (.write,a.b.sp - 16,8) from .inr (.inr (pushStore e 16 (by decide) (by decide)))))) ?_
  refine Scoped.cons (g.observed (d := 2) (w := 2) (by rw [len];decide) (by decide) (singleAccess (show Allowed os.profile a.b (.write,a.b.sp - 24,8) from .inr (.inr (pushStore e 24 (by decide) (by decide)))))) ?_
  refine Scoped.cons (g.observed (d := 4) (w := 2) (by rw [len];decide) (by decide) (singleAccess (show Allowed os.profile a.b (.write,a.b.sp - 32,8) from .inr (.inr (pushStore e 32 (by decide) (by decide)))))) ?_
  exact Scoped.empty

theorem testScope (e : Loaded l a) : Scoped os.profile a.b (testLog a.b) := by
  have g := e.geometry
  have len : (a.b.code os.profile).size = 628 := by cases os <;> rfl
  unfold testLog
  refine Scoped.cons (g.observed (d := 6) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 10) (w := 3) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 13) (w := 3) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 16) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 20) (w := 3) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 23) (w := 3) (by rw [len];decide) (by decide) (singleAccess (.inr (.inl (by simp [inside,Buffers.input]))))) ?_
  refine Scoped.cons (g.observed (d := 26) (w := 5) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 31) (w := 3) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 34) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem roomScope (e : Loaded l a) : Scoped os.profile a.b (roomLog a.b) := by
  have g := e.geometry
  have len : (a.b.code os.profile).size = 628 := by cases os <;> rfl
  unfold roomLog
  refine Scoped.cons (g.observed (d := 38) (w := 6) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem entryScope (e : Loaded l a) : Scoped os.profile a.b (entryLog a.b) :=
  ((pushScope e).append (testScope e)).append (roomScope e)

end Quic.AckFrame.X86_64
