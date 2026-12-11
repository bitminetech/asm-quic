import Proofs.QuicCidPutX86Setup

namespace Quic.CidPut.X86_64

open X86 Contract Quic.Baseline
open Quic.Copy (address Inside Copied)
open Quic.Put24.Contract (Load)

theorem byteOfWrite (m : Mem) (base value : Val) (index bytes : Nat)
    (bound : index < bytes) (fit : base.toNat + bytes ≤ 2^64) :
    (m.writeN base value bytes).read (address base index) = (value >>> (8 * index)).setWidth 8 := by
  induction bytes generalizing m base value index with
  | zero => omega
  | succ bytes ih =>
    cases index with
    | zero =>
      unfold Mem.writeN
      rw [writeFrame]
      · simp [address, Mem.read_write_same]
      · intro j hj eq
        have n₁ := Quic.Copy.address_toNat base (j + 1) (by omega)
        rw [show base + 1 = address base 1 from rfl, addressOf, Nat.add_comm 1 j] at eq
        have en := congrArg BitVec.toNat eq
        rw [show address base 0 = base by simp [address], n₁] at en
        omega
    | succ index =>
      have next := Quic.Copy.address_toNat base 1 (by omega)
      unfold Mem.writeN
      rw [show address base (index + 1) = address (base + 1) index from by
        rw [show base + 1 = address base 1 from rfl, addressOf, Nat.add_comm]]
      rw [ih _ _ _ _ (by omega) (by change (address base 1).toNat + bytes ≤ _; omega)]
      rw [← BitVec.shiftRight_add]
      congr 2
      omega

theorem initializedByte (s : Cpu) (valid : s.regs.rdx.toNat + 32 ≤ 2^64)
    (words i : Nat) (bound : words ≤ 4) (hi : i < words * 8) :
    (setupMemory s words).read (address s.regs.rdx i) =
      if i < 8 then ((s.mem.readSize .q s.regs.rsi >>> (8 * i)).setWidth 8) else 0 := by
  induction words with
  | zero => omega
  | succ words ih =>
    by_cases old : i < words * 8
    · unfold setupMemory
      change ((setupMemory s words).writeN _ _ 8).read _ = _
      rw [writeFrame, ih (by omega) old]
      intro j hj same
      rw [addressOf] at same
      have x := Quic.Copy.address_toNat s.regs.rdx i (by omega)
      have y := Quic.Copy.address_toNat s.regs.rdx (words * 8 + j) (by omega)
      have e := congrArg BitVec.toNat same
      omega
    · have jsmall : i - words * 8 < 8 := by omega
      have idx : words * 8 + (i - words * 8) = i := by omega
      have baseNat := Quic.Copy.address_toNat s.regs.rdx (words * 8) (by omega)
      unfold setupMemory
      change ((setupMemory s words).writeN _ _ 8).read _ = _
      rw [← idx, ← addressOf]
      rw [byteOfWrite _ _ _ _ _ jsmall (by omega)]
      by_cases wordZero : words = 0
      · subst words
        simp [show i < 8 by omega]
      · have large : ¬ i < 8 := by omega
        simp [wordZero, idx, large]

theorem initializedFrame {os : OS} {load : Load os.profile} {s : State} (h : Entry load s)
    (a : Val) (outside : ¬ Inside s.cpu.regs.rdx 32 a) :
    (setupMemory s.cpu 4).read a = s.cpu.mem.read a := by
  apply setupFrame _ _ (by decide)
  intro i hi eq
  exact outside (eq ▸ insideOf h.geometry.dstValid hi)

end Quic.CidPut.X86_64
