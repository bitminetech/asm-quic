import Proofs.QuicAckFrameARM64Entry

namespace Quic.AckFrame.ARM64

open Arm64
open Quic.Baseline Quic.AckFrame.Registered
open Quic.StreamFree.Registered (wordAt written submem subvalid)
open Quic.StreamAdvance.ARM64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 3500000


open EthLib.Networking.Quic (Varint)
open Quic.HeapAlloc.Registered (offset_in)
variable {os : OS} {l : Load os.profile} {a : Invocation os} {s t : State}
    {k : Fin 6} {v : Varint}


variable {x : Input} {i n : Nat}

theorem saveStore (e : Loaded l a) (d n : Nat) (fit : d+n ≤ 96) (pos : 0 < n) :
    inside (a.b.scratch os.profile) (saveBase a.b + BitVec.ofNat 64 d) n := by
  have eq : saveBase a.b = a.b.fp os.profile + BitVec.ofNat 64 48 := by
    rw [← frame_eq _ os,saveBase,frameBase]
    bv_omega
  rw [eq,BitVec.add_assoc,← BitVec.ofNat_add]
  exact e.geometry.frameWord (by rw [show Registered.frame os.profile = 144 by cases os <;> rfl];omega) pos


theorem pushScope (e : Loaded l a) : Scoped os.profile a.b (pushLog a.b) := by
  have g := e.geometry
  have len : (a.b.code os.profile).size = 672 := by cases os <;> rfl
  unfold pushLog
  refine Scoped.cons (g.observed (d := 0) (w := 4) (by rw [len];decide) (by decide) (singleAccess (show Allowed os.profile a.b (.write,saveBase a.b + 0,16) from .inr (.inr (saveStore e 0 16 (by decide) (by decide)))))) ?_
  refine Scoped.cons (g.observed (d := 4) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 8) (w := 4) (by rw [len];decide) (by decide) (singleAccess (show Allowed os.profile a.b (.write,saveBase a.b + 16,16) from .inr (.inr (saveStore e 16 16 (by decide) (by decide)))))) ?_
  refine Scoped.cons (g.observed (d := 12) (w := 4) (by rw [len];decide) (by decide) (singleAccess (show Allowed os.profile a.b (.write,saveBase a.b + 32,16) from .inr (.inr (saveStore e 32 16 (by decide) (by decide)))))) ?_
  refine Scoped.cons (g.observed (d := 16) (w := 4) (by rw [len];decide) (by decide) (singleAccess (show Allowed os.profile a.b (.write,saveBase a.b + 48,16) from .inr (.inr (saveStore e 48 16 (by decide) (by decide)))))) ?_
  exact Scoped.empty

theorem testScope (e : Loaded l a) : Scoped os.profile a.b (testLog a.b) := by
  have g := e.geometry
  have len : (a.b.code os.profile).size = 672 := by cases os <;> rfl
  unfold testLog
  refine Scoped.cons (g.observed (d := 20) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 24) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 28) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 32) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 36) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 40) (w := 4) (by rw [len];decide) (by decide) (singleAccess (.inr (.inl (by simp [inside,Buffers.input]))))) ?_
  refine Scoped.cons (g.observed (d := 44) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 48) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 52) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem roomScope (e : Loaded l a) : Scoped os.profile a.b (roomLog a.b) := by
  have g := e.geometry
  have len : (a.b.code os.profile).size = 672 := by cases os <;> rfl
  unfold roomLog
  refine Scoped.cons (g.observed (d := 56) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem entryScope (e : Loaded l a) : Scoped os.profile a.b (entryLog a.b) :=
  ((pushScope e).append (testScope e)).append (roomScope e)

end Quic.AckFrame.ARM64
