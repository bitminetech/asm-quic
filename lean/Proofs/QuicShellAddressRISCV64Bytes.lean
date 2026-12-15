import Proofs.QuicShellAddressRISCV64

import Proofs.QuicShellSockaddrRISCV64
import Proofs.QuicShellAddressPort

noncomputable section
namespace Quic.ShellAddress.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM hiding Address
open Quic.ShellSockaddr (Address Family Within)
open Quic.ShellSockaddr.RISCV64 (read patch patchLookup patchOutside outsideOutputPatch subOffset)
set_option maxRecDepth 8000
set_option maxHeartbeats 5000000
set_option linter.unusedSimpArgs false

private theorem hit (s : RAMMachine) (p : Address) (off i n : Nat) (v : BitVec (8*n))
    (endBound : off + n ≤ 32) (lo : off ≤ i) (hi : i < off+n) :
    read (patch s (p + BitVec.ofNat 64 off) (n := n) v) (p + BitVec.ofNat 64 i) =
      v.extractLsb' (8*(i-off)) 8 := by
  unfold Quic.ShellSockaddr.RISCV64.read
  rw [patchLookup _ _ _ _ _ (by omega), subOffset p off i (by omega)]
  have eq : (i + 2^64 - off % 2^64) % 2^64 = i-off := by omega
  rw [eq, if_pos (by omega)]; rfl

private theorem miss (s : RAMMachine) (p : Address) (off i n : Nat) (v : BitVec (8*n))
    (endBound : off + n ≤ 32) (inside : i < 32) (away : i < off ∨ off+n ≤ i) :
    read (patch s (p + BitVec.ofNat 64 off) (n := n) v) (p + BitVec.ofNat 64 i) =
      read s (p + BitVec.ofNat 64 i) := by
  unfold Quic.ShellSockaddr.RISCV64.read
  rw [patchLookup _ _ _ _ _ (by omega), subOffset p off i (by omega), if_neg (by omega)]

private theorem patchAway (s : RAMMachine) (p : Address) (off n : Nat) (v : BitVec (8*n))
    (a : Address) (bound : off+n ≤ 32) (away : ¬ Within p 32 a) :
    (patch s (p + BitVec.ofNat 64 off) (n := n) v).mem[a.toNat]? = s.mem[a.toNat]? :=
  patchOutside _ _ _ _ _ (by omega) (outsideOutputPatch away bound)

private theorem ip4 (c : Context) (off i : Nat) (hi : i < 4) :
    ((loadValue c off 4 true).extractLsb' 0 32).extractLsb' (8 * i) 8 =
      c.mapping.byteAt (c.buffers.input + BitVec.ofNat 64 (off + i)) :=
  ipOctet c off 4 i true hi (by decide)

private theorem ip8 (c : Context) (off i : Nat) (hi : i < 8) :
    ((loadValue c off 8 false).extractLsb' 0 64).extractLsb' (8 * i) 8 =
      c.mapping.byteAt (c.buffers.input + BitVec.ofNat 64 (off + i)) :=
  ipOctet c off 8 i false hi (by decide)

private theorem payloadByte (c : Context) (family : Family) (i : Fin 32) :
    read (outputMemory c family) (c.physicalOutput + BitVec.ofNat 64 i.val) =
      expectedByte family c.buffers c.mapping.byteAt i.val := by
  rcases i with ⟨i,hi⟩
  have choices : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 ∨ i = 16 ∨ i = 17 ∨ i = 18 ∨ i = 19 ∨ i = 20 ∨ i = 21 ∨ i = 22 ∨ i = 23 ∨ i = 24 ∨ i = 25 ∨ i = 26 ∨ i = 27 ∨ i = 28 ∨ i = 29 ∨ i = 30 ∨ i = 31 := by omega
  cases family <;> rcases choices with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    simp (disch := decide) only [outputMemory, clearMemory, expectedByte, ipSize, ipOffset,
      if_pos, if_neg, Quic.ShellAddress.portWord]
    repeat first
    | rw [miss _ _ 0 _ _ _ (by decide) (by decide) (by decide)]
    | rw [miss _ _ 8 _ _ _ (by decide) (by decide) (by decide)]
    | rw [miss _ _ 16 _ _ _ (by decide) (by decide) (by decide)]
    | rw [miss _ _ 24 _ _ _ (by decide) (by decide) (by decide)]
    first
    | rw [hit _ _ 0 _ _ _ (by decide) (by decide) (by decide)]
    | rw [hit _ _ 8 _ _ _ (by decide) (by decide) (by decide)]
    | rw [hit _ _ 16 _ _ _ (by decide) (by decide) (by decide)]
    | rw [hit _ _ 24 _ _ _ (by decide) (by decide) (by decide)]
  all_goals
    first
    | rfl
    | rw [portResult] <;> simp
    | simp (disch := decide) only [Nat.reduceSub, ip4, ip8, Nat.reduceAdd] <;> rfl

theorem verified : Expected := by
  intro c family e
  refine ⟨_, ?_, ?_, normalResult c family⟩
  · cases family <;> exact fetchedResult e
  unfold PhysicalResult Quic.ShellSockaddr.RISCV64.read
  rw [resultMemEq]
  refine ⟨payloadByte c family, ?_⟩
  intro a out
  cases family <;> simp only [outputMemory,clearMemory]
  all_goals
    repeat first
    | rw [patchAway _ _ 0 _ _ _ (by decide) out]
    | rw [patchAway _ _ 8 _ _ _ (by decide) out]
    | rw [patchAway _ _ 16 _ _ _ (by decide) out]
    | rw [patchAway _ _ 24 _ _ _ (by decide) out]

#print axioms verified
end Quic.ShellAddress.RISCV64
