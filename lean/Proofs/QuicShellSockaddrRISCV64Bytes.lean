import Proofs.QuicShellSockaddrRISCV64

noncomputable section
namespace Quic.ShellSockaddr.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM hiding Address
set_option maxRecDepth 8000
set_option maxHeartbeats 5000000
set_option linter.unusedSimpArgs false

private theorem hit (s : RAMMachine) (p : Address) (off i n : Nat) (v : BitVec (8*n))
    (endBound : off + n ≤ 32) (lo : off ≤ i) (hi : i < off+n) :
    read (patch s (p + BitVec.ofNat 64 off) (n := n) v) (p + BitVec.ofNat 64 i) =
      v.extractLsb' (8*(i-off)) 8 := by
  unfold read
  rw [patchLookup _ _ _ _ _ (by omega), subOffset p off i (by omega)]
  have eq : (i + 2^64 - off % 2^64) % 2^64 = i-off := by omega
  rw [eq, if_pos (by omega)]; rfl

private theorem miss (s : RAMMachine) (p : Address) (off i n : Nat) (v : BitVec (8*n))
    (endBound : off + n ≤ 32) (inside : i < 32) (away : i < off ∨ off+n ≤ i) :
    read (patch s (p + BitVec.ofNat 64 off) (n := n) v) (p + BitVec.ofNat 64 i) =
      read s (p + BitVec.ofNat 64 i) := by
  unfold read
  rw [patchLookup _ _ _ _ _ (by omega), subOffset p off i (by omega), if_neg (by omega)]

private theorem patchAway (s : RAMMachine) (p : Address) (off n : Nat) (v : BitVec (8*n))
    (a : Address) (bound : off+n ≤ 32) (away : ¬ Within p 32 a) :
    (patch s (p + BitVec.ofNat 64 off) (n := n) v).mem[a.toNat]? = s.mem[a.toNat]? :=
  patchOutside _ _ _ _ _ (by omega) (outsideOutputPatch away bound)

private theorem ipList (c : Context) :
    (ipAt c.mapping.byteAt c.buffers.input).toArray.toList =
      let byte (i : Nat) := UInt8.ofBitVec (c.mapping.byteAt (c.buffers.input + 16 + BitVec.ofNat 64 i))
      [byte 0, byte 1, byte 2, byte 3, byte 4, byte 5, byte 6, byte 7,
       byte 8, byte 9, byte 10, byte 11, byte 12, byte 13, byte 14, byte 15] := by rfl

private theorem headers (family : Family) : nativeHeader .linux family =
    [if family = .ipv4 then 2 else 10,0] := by cases family <;> decide +kernel

private theorem ip4 (c : Context) (off i : Nat) (hi : i < 4) :
    ((ipWord c off 4 true).extractLsb' 0 32).extractLsb' (8 * i) 8 =
      c.mapping.byteAt (c.buffers.input + BitVec.ofNat 64 (off + i)) :=
  ipOctet c off 4 i true hi (by decide)

private theorem ip8 (c : Context) (off i : Nat) (hi : i < 8) :
    ((ipWord c off 8 false).extractLsb' 0 64).extractLsb' (8 * i) 8 =
      c.mapping.byteAt (c.buffers.input + BitVec.ofNat 64 (off + i)) :=
  ipOctet c off 8 i false hi (by decide)

private theorem splitPort (x y : BitVec 8) :
    (x ++ y).extractLsb' 0 8 = y ∧ (x ++ y).extractLsb' 8 8 = x := by bv_decide

private theorem payloadByte (c : Context) (family : Family) (i : Fin 32) :
    read (outputMemory c family) (c.physicalOutput + BitVec.ofNat 64 i.val) =
      ((expectedBytes .linux family c.buffers c.mapping.byteAt)[i.val]?.getD 0).toBitVec := by
  rcases i with ⟨i,hi⟩
  have choices : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 ∨ i = 16 ∨ i = 17 ∨ i = 18 ∨ i = 19 ∨ i = 20 ∨ i = 21 ∨ i = 22 ∨ i = 23 ∨ i = 24 ∨ i = 25 ∨ i = 26 ∨ i = 27 ∨ i = 28 ∨ i = 29 ∨ i = 30 ∨ i = 31 := by omega
  cases family <;> rcases choices with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    simp only [outputMemory,clearMemory,expectedBytes,nativeAddress,headers,ipList,
      portAt,ethPort,List.cons_append,List.nil_append,List.take,List.replicate,List.getElem?_cons_zero,
      List.getElem?_cons_succ,Option.getD_some,UInt8.toBitVec_ofBitVec,if_true,if_false,reduceCtorEq]
    repeat first
    | rw [miss _ _ 0 _ _ _ (by decide) (by decide) (by decide)]
    | rw [miss _ _ 2 _ _ _ (by decide) (by decide) (by decide)]
    | rw [miss _ _ 4 _ _ _ (by decide) (by decide) (by decide)]
    | rw [miss _ _ 8 _ _ _ (by decide) (by decide) (by decide)]
    | rw [miss _ _ 16 _ _ _ (by decide) (by decide) (by decide)]
    | rw [miss _ _ 24 _ _ _ (by decide) (by decide) (by decide)]
    first
    | rw [hit _ _ 0 _ _ _ (by decide) (by decide) (by decide)]
    | rw [hit _ _ 2 _ _ _ (by decide) (by decide) (by decide)]
    | rw [hit _ _ 4 _ _ _ (by decide) (by decide) (by decide)]
    | rw [hit _ _ 8 _ _ _ (by decide) (by decide) (by decide)]
    | rw [hit _ _ 16 _ _ _ (by decide) (by decide) (by decide)]
    | rw [hit _ _ 24 _ _ _ (by decide) (by decide) (by decide)]
  all_goals
    first
    | rfl
    | rw [portResult]; simp [(splitPort _ _).1,(splitPort _ _).2]
    | simp (disch := decide) only [Nat.reduceSub,ip4,ip8,BitVec.add_assoc,Nat.reduceAdd]; rfl

theorem verified : Expected := by
  intro c family e
  refine ⟨_, ?_, ?_, normalResult c family⟩
  · cases family <;> exact fetchedResult e
  unfold PhysicalResult read
  rw [resultMemEq]
  refine ⟨?_,?_,?_⟩
  · intro i
    rw [resultMemory, patchOutside _ _ _ _ _ (by decide)
      (e.physicalDisjoint _ ⟨i.val,i.isLt,rfl⟩)]
    exact payloadByte c family i
  · intro i
    rw [resultMemory,patchLookup _ _ _ _ _ (by decide),BitVec.add_comm c.physicalLength,
      BitVec.add_sub_cancel,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by have := i.isLt; omega),if_pos i.isLt]
    rcases i with ⟨i,hi⟩
    have cases8 : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega
    cases family <;> rcases cases8 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  · intro a out len
    rw [resultMemory,patchOutside _ _ _ _ _ (by decide) len]
    cases family <;> simp only [outputMemory,clearMemory]
    all_goals
      repeat first
      | rw [patchAway _ _ 0 _ _ _ (by decide) out]
      | rw [patchAway _ _ 2 _ _ _ (by decide) out]
      | rw [patchAway _ _ 4 _ _ _ (by decide) out]
      | rw [patchAway _ _ 8 _ _ _ (by decide) out]
      | rw [patchAway _ _ 16 _ _ _ (by decide) out]
      | rw [patchAway _ _ 24 _ _ _ (by decide) out]

#print axioms verified
end Quic.ShellSockaddr.RISCV64
