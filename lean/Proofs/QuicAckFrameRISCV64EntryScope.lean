import Proofs.QuicAckFrameRISCV64Entry

noncomputable section
namespace Quic.AckFrame.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes Heap Block Write readLE)
open Quic.HeapFree.Registered (Event inside returnPC)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.AckFrame.Registered
open Quic.StreamFree.Registered (wordAt written submem subvalid)

set_option maxRecDepth 25000
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)


open EthLib.Networking.Quic (Varint)
open Quic.HeapAlloc.Registered (offset_in)
variable {l : Load .linuxRV} {a : Invocation} {s t : RAMMachine}
    {k : Fin 6} {v : Varint}


variable {x : Input} {i n : Nat}
theorem frameStore (e : Loaded l a) (d n : Nat) (fit : d+n ≤ 160) (pos : 0 < n) :
    inside (a.b.scratch .linuxRV) (frameBase a.b + BitVec.ofNat 64 d) n := by
  rw [frame_eq _]
  exact e.geometry.frameWord (fit) pos


theorem pushScope (e : Loaded l a) : Scoped .linuxRV a.b (pushLog a.b) := by
  have g := e.geometry
  have len : (a.b.code .linuxRV).size = 648 := by rfl
  unfold pushLog
  refine Scoped.cons (g.observed (d := 0) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 2) (w := 2) (by rw [len];decide) (by decide) (singleAccess (show Allowed .linuxRV a.b (.write,frameBase a.b + 0,8) from .inr (.inr (frameStore e 0 8 (by decide) (by decide)))))) ?_
  refine Scoped.cons (g.observed (d := 4) (w := 4) (by rw [len];decide) (by decide) (singleAccess (show Allowed .linuxRV a.b (.write,frameBase a.b + 8,8) from .inr (.inr (frameStore e 8 8 (by decide) (by decide)))))) ?_
  refine Scoped.cons (g.observed (d := 6) (w := 2) (by rw [len];decide) (by decide) (singleAccess (show Allowed .linuxRV a.b (.write,frameBase a.b + 16,8) from .inr (.inr (frameStore e 16 8 (by decide) (by decide)))))) ?_
  refine Scoped.cons (g.observed (d := 8) (w := 4) (by rw [len];decide) (by decide) (singleAccess (show Allowed .linuxRV a.b (.write,frameBase a.b + 24,8) from .inr (.inr (frameStore e 24 8 (by decide) (by decide)))))) ?_
  refine Scoped.cons (g.observed (d := 10) (w := 2) (by rw [len];decide) (by decide) (singleAccess (show Allowed .linuxRV a.b (.write,frameBase a.b + 32,8) from .inr (.inr (frameStore e 32 8 (by decide) (by decide)))))) ?_
  refine Scoped.cons (g.observed (d := 12) (w := 4) (by rw [len];decide) (by decide) (singleAccess (show Allowed .linuxRV a.b (.write,frameBase a.b + 40,8) from .inr (.inr (frameStore e 40 8 (by decide) (by decide)))))) ?_
  refine Scoped.cons (g.observed (d := 14) (w := 2) (by rw [len];decide) (by decide) (singleAccess (show Allowed .linuxRV a.b (.write,frameBase a.b + 48,8) from .inr (.inr (frameStore e 48 8 (by decide) (by decide)))))) ?_
  refine Scoped.cons (g.observed (d := 16) (w := 4) (by rw [len];decide) (by decide) (singleAccess (show Allowed .linuxRV a.b (.write,frameBase a.b + 56,8) from .inr (.inr (frameStore e 56 8 (by decide) (by decide)))))) ?_
  refine Scoped.cons (g.observed (d := 18) (w := 2) (by rw [len];decide) (by decide) (singleAccess (show Allowed .linuxRV a.b (.write,frameBase a.b + 64,8) from .inr (.inr (frameStore e 64 8 (by decide) (by decide)))))) ?_
  refine Scoped.cons (g.observed (d := 20) (w := 4) (by rw [len];decide) (by decide) (singleAccess (show Allowed .linuxRV a.b (.write,frameBase a.b + 72,8) from .inr (.inr (frameStore e 72 8 (by decide) (by decide)))))) ?_
  exact Scoped.empty

theorem testScope (e : Loaded l a) : Scoped .linuxRV a.b (testLog a.b) := by
  have g := e.geometry
  have len : (a.b.code .linuxRV).size = 648 := by rfl

  have fw (i : Nat) : 0 < fetchWidth (address a.b.entry i) i ∧ fetchWidth (address a.b.entry i) i ≤ 4 := by
    unfold fetchWidth
    split <;> decide
  unfold testLog
  refine Scoped.cons (g.observed (d := 22) (w := (fetchWidth (address a.b.entry 22) 22)) (by rw [len];have := (fw 22).2; omega) (fw 22).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 24) (w := (fetchWidth (address a.b.entry 24) 24)) (by rw [len];have := (fw 24).2; omega) (fw 24).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 26) (w := (fetchWidth (address a.b.entry 26) 26)) (by rw [len];have := (fw 26).2; omega) (fw 26).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 30) (w := (fetchWidth (address a.b.entry 30) 30)) (by rw [len];have := (fw 30).2; omega) (fw 30).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 32) (w := (fetchWidth (address a.b.entry 32) 32)) (by rw [len];have := (fw 32).2; omega) (fw 32).1 (singleAccess (.inr (.inl (by simp [inside,Buffers.input]))))) ?_
  refine Scoped.cons (g.observed (d := 36) (w := (fetchWidth (address a.b.entry 36) 36)) (by rw [len];have := (fw 36).2; omega) (fw 36).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 40) (w := (fetchWidth (address a.b.entry 40) 40)) (by rw [len];have := (fw 40).2; omega) (fw 40).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 44) (w := (fetchWidth (address a.b.entry 44) 44)) (by rw [len];have := (fw 44).2; omega) (fw 44).1 noAccess) ?_
  exact Scoped.empty

theorem roomScope (e : Loaded l a) : Scoped .linuxRV a.b (roomLog a.b) := by
  have g := e.geometry
  have len : (a.b.code .linuxRV).size = 648 := by rfl

  have fw (i : Nat) : 0 < fetchWidth (address a.b.entry i) i ∧ fetchWidth (address a.b.entry i) i ≤ 4 := by
    unfold fetchWidth
    split <;> decide
  unfold roomLog
  refine Scoped.cons (g.observed (d := 48) (w := (fetchWidth (address a.b.entry 48) 48)) (by rw [len];have := (fw 48).2; omega) (fw 48).1 noAccess) ?_
  exact Scoped.empty

theorem entryScope (e : Loaded l a) : Scoped .linuxRV a.b (entryLog a.b) :=
  ((pushScope e).append (testScope e)).append (roomScope e)

end Quic.AckFrame.RISCV64
