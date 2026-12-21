import Proofs.QuicPacketBuildSized
import Proofs.QuicPacketBuildRISCV64CopyScope

noncomputable section
namespace Quic.PacketBuild.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load Profile)
open Quic.PacketBuild.Registered
open Quic.StreamFree.Registered (wordAt written submem subvalid)
open Quic.HeapAlloc.Registered (offset_nat)

set_option maxRecDepth 50000
set_option maxHeartbeats 7000000

variable {l : Load .linuxRV} {a : Invocation} {s : RAMMachine}

open Quic.RISCV64.WordRAM
open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_in)
open Quic.StreamFree.Registered (subvalid subinside submem)
variable {m : Bytes}

open Quic.StreamFree.Registered (wordAt)
variable {n : Nat}

open Quic.HeapFree.RISCV64 (Condition)

theorem walkCost (b : Buffers) (k : VarField) (off i n : Nat) :
    (walkLog b k off i n).length = 1 + 7*n := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih =>
    rw [walkLog,List.length_append,ih]
    have : (walkStep b k off i).length = 7 := rfl
    omega

theorem fieldCopyCost (b : Buffers) (k : VarField) (off n : Nat) (small : n ≤ 8) :
    (fieldCopyLog b k off n).length ≤ 66 := by
  have enter : (enterLog b k).length = 6 := rfl
  have al : (alignedLog b k).length = 2 := rfl
  have un : (unalignedLog b k).length = 1 := rfl
  have test : (checkLog b k).length = 1 := rfl
  have full : (fullLog b k off).length = 9 := rfl
  unfold fieldCopyLog
  split
  · unfold chooseLog
    split <;> simp only [List.length_append,walkCost] <;> omega
  · simp only [List.length_append,walkCost];omega

def sizeLog (b : Buffers) :=
  fieldCopyLog b .retry (15+b.destinationSize) (VarField.retry.encoded b).length

theorem sizeScope (e : Loaded l a) : Scoped .linuxRV a.b (sizeLog a.b) :=
  fieldCopyScope e .retry (VarField.retry.small _) e.geometry.sizedFit

theorem sizeCost (b : Buffers) : (sizeLog b).length ≤ 66 := by
  exact fieldCopyCost _ _ _ _ (VarField.retry.small _)

structure Sized (l : Load .linuxRV) (a : Invocation) (t : RAMMachine) : Prop where
  active : Active l a t 302 a.b.cursor
  placed : Prefix .linuxRV a.b (bytes a a.initial) (bytes a t) (tokenSlots a)
    (sizedBytes a.b (bytes a a.initial))
  dst : HasWord t 10 (a.b.atByte (sizedPos a.b))
  sprec : HasWord t 24 a.b.sprec
  token : HasWord t 23 (BitVec.ofNat 64 (retryCount a.b))

theorem sizePath (e : Loaded l a) (c : SizeReady l a s) :
    ∃ t, Path engine .linuxRV a.b (sizeLog a.b) s t ∧ Sized l a t := by
  obtain ⟨v,_,bank⟩ := c.placed.written
  have h : PutResult l a v a.b.cursor
      (putSaved .linuxRV (a.b.atByte (15+a.b.destinationSize)) (tokenSlots a)) .retry s :=
    ⟨c.active,bank,c.current,c.zero,c.sprec,c.token⟩
  obtain ⟨t,run,d⟩ := copyField e h e.geometry.sizedFit
  have act : Active l a t 302 a.b.cursor :=
    ⟨d.pc,d.sp,(d.kept .x25 (by simp [ScratchRegister])).trans c.active.arena,
      (d.kept .x21 (by simp [ScratchRegister])).trans c.active.packet,
      (d.kept .x9 (by simp [ScratchRegister])).trans c.active.connection,
      (d.kept .x19 (by simp [ScratchRegister])).trans c.active.cursor,
      (d.kept .x20 (by simp [ScratchRegister])).trans c.active.output,
      (d.kept .x18 (by simp [ScratchRegister])).trans c.active.space⟩
  have pos := c.placed.add e.geometry d.data (longBytes_size _ _).symm e.geometry.sizedFit
  obtain ⟨w,hw,bank'⟩ := pos.written
  exact ⟨t,run.path,act,⟨pos.fit,w,hw,bank'.drop.drop⟩,d.dst,
    (d.kept .x24 (by simp [ScratchRegister])).trans c.sprec,(d.kept .x23 (by simp [ScratchRegister])).trans c.token⟩

end Quic.PacketBuild.RISCV64
