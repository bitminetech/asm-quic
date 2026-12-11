import Expected.QuicTPIntX86_64Width
import Proofs.QuicTPIntX86_64Prefix
import Proofs.QuicVlenX86_64

namespace Quic.TPInt.X86_64

open X86
open Quic.Baseline (Region)

set_option maxRecDepth 12000
set_option maxHeartbeats 4000000

private theorem read_written_byte (m : Mem) (base value : Val) (n i : Nat)
    (hi : i < n) (small : n ≤ 8) :
    (m.writeN base value n).read (base + BitVec.ofNat 64 i) = (value >>> (8 * i)).setWidth 8 := by
  induction n generalizing m base value i with
  | zero => omega
  | succ n ih =>
    cases i with
    | zero =>
      simp only [Nat.mul_zero, BitVec.ushiftRight_zero, BitVec.add_zero]
      unfold Mem.writeN
      rw [writeOutside, Mem.read_write_same]
      unfold address
      intro j hj same
      have bad : 0#64 = BitVec.ofNat 64 (1 + j) := by
        have shifted : base = base + (BitVec.ofNat 64 1 + BitVec.ofNat 64 j) := by
          rw [← BitVec.add_assoc]
          exact same
        rw [← BitVec.ofNat_add] at shifted
        exact (BitVec.add_right_inj base).mp (by simpa only [BitVec.add_zero] using shifted)
      have natEq := congrArg BitVec.toNat bad
      change 0 = (1 + j) % 2 ^ 64 at natEq
      rw [Nat.mod_eq_of_lt (show 1 + j < 2 ^ 64 by omega)] at natEq
      omega
    | succ i =>
      have addr : base + BitVec.ofNat 64 (i + 1) = (base + 1) + BitVec.ofNat 64 i := by
        rw [BitVec.ofNat_add, BitVec.add_assoc]
        ac_rfl
      unfold Mem.writeN
      rw [addr, ih _ _ _ _ (by omega) (by omega), ← BitVec.shiftRight_add]
      congr 2
      omega

private theorem readN_bit (m : Mem) (a : Val) (n byte i : Nat)
    (within : byte < n) (bit : i < 8) (word : 8 * byte + i < 64) :
    (m.readN a n).getLsbD (8 * byte + i) = (m.read (a + BitVec.ofNat 64 byte)).getLsbD i := by
  induction n generalizing a byte with
  | zero => omega
  | succ n ih =>
    rw [Mem.readN, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth]
    cases byte with
    | zero => simp [bit, show i < 64 by omega]
    | succ byte =>
      have ge : ¬8 * (byte + 1) + i < 8 := by omega
      have sub : 8 * (byte + 1) + i - 8 = 8 * byte + i := by omega
      simp only [word, decide_true, ge, decide_false, Bool.not_false, Bool.true_and, sub,
        BitVec.getLsbD_of_ge (m.read a) _ (by omega : 8 ≤ 8 * (byte + 1) + i), Bool.or_false]
      rw [ih _ _ (by omega) (by omega), BitVec.add_assoc, show (1 : Val) = BitVec.ofNat 64 1 from rfl,
        ← BitVec.ofNat_add, Nat.add_comm 1 byte]

private theorem read_write_word (m : Mem) (addr value : Val) :
    (m.writeSize .q addr value).readSize .q addr = value := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have h : 8 * (i / 8) + i % 8 = i := by omega
  have b : i / 8 < 8 := by omega
  change ((m.writeN addr value 8).readN addr 8).getLsbD i = value.getLsbD i
  calc
    ((m.writeN addr value 8).readN addr 8).getLsbD i =
        ((m.writeN addr value 8).readN addr 8).getLsbD (8 * (i / 8) + i % 8) := by rw [h]
    _ = value.getLsbD i := by
      rw [readN_bit _ _ 8 _ _ b (by omega) (by omega), read_written_byte _ _ _ 8 _ b (by decide),
        BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight]
      simp [show i % 8 < 8 by omega, h]

private theorem frameRead (s : Cpu) (a : Val) (k : Nat) (h : apart a k (stackBase s) 160)
    (word : Val) (i : Nat) (hi : i < k) :
    ((writeWords s.mem (saves s)).writeSize .q (stackBase s) word).read (address a i) =
      s.mem.read (address a i) := by
  rw [show ((writeWords s.mem (saves s)).writeSize .q (stackBase s) word).read (address a i) =
      (writeWords s.mem (saves s)).read (address a i) from
    writeOutside _ _ _ _ 8 (fun j hj => h i hi j (by omega))]
  exact foldOutside _ _ _ (fun p hp => savesInside s p hp a k h i hi)

theorem through_width_equal : ThroughWidthExpected := by
  intro base s e
  obtain ⟨a, prefixExec, pc, live, mem, stack, input, output, value, id, cap, out, _⟩ :=
    prefix_equal base s e.wrapper
  have x1 : a.regs.rsi = widthPointer s := output
  have lower : (stackBase s).toNat = s.regs.rsp.toNat - 160 := by
    unfold stackBase
    rw [BitVec.toNat_sub]
    change (2^64 - 160 + s.regs.rsp.toNat) % 2^64 = s.regs.rsp.toNat - 160
    have := s.regs.rsp.isLt
    have := e.stackLow
    omega
  have outputNat : (widthPointer s).toNat = (stackBase s).toNat + 64 := by
    unfold widthPointer
    rw [BitVec.toNat_add, lower]
    change (s.regs.rsp.toNat - 160 + 64) % 2^64 = s.regs.rsp.toNat - 160 + 64
    have := s.regs.rsp.isLt
    have := e.stackLow
    omega
  have sourceRead : a.mem.readSize .q a.regs.rdi = s.mem.readSize .q s.regs.rsi := by
    rw [mem, input]
    apply Mem.readN_congr
    exact frameRead s s.regs.rsi 8 e.wrapper.valueStack _
  have returnRead : a.mem.readSize .q a.regs.rsp = address base 39 := by
    rw [mem, stack, read_write_word]
  have widthCode : widthImage (widthBase base) a.mem = Quic.Vlen.X86_64.bytes := by
    rw [← e.widthBytes, mem]
    unfold widthImage
    apply List.map_congr_left
    intro i hi
    apply congrArg UInt8.ofBitVec
    exact frameRead s (widthBase base) 53 e.widthStack _ i (List.mem_range.mp hi)
  have pre : Quic.Vlen.X86_64.Entry (widthBase base) a := by
    refine ⟨pc, live, ?_, ?_, ?_, e.widthValid, ?_, ?_, ?_, ?_, ?_, ?_, ?_, e.widthMovCanonical, ?_⟩
    · simpa only [Quic.Vlen.X86_64.inputRegion, input] using e.valueValid
    · change a.regs.rsi.toNat + 8 ≤ 2^64
      rw [x1, outputNat, lower]
      have := s.regs.rsp.isLt
      have := e.stackLow
      omega
    · change a.regs.rsp.toNat + 8 ≤ 2^64
      rw [stack, lower]
      have := s.regs.rsp.isLt
      have := e.stackLow
      omega
    · simpa only [Quic.Vlen.X86_64.inputRegion, Quic.Vlen.X86_64.outputRegion, input, x1] using e.inputOutput
    · simpa only [Quic.Vlen.X86_64.codeRegion, Quic.Vlen.X86_64.outputRegion, x1] using e.codeOutput
    · intro p hp
      change a.regs.rsp.toNat ≤ p.toNat ∧ p.toNat < a.regs.rsp.toNat + 8 at hp
      change ¬ (a.regs.rsi.toNat ≤ p.toNat ∧ p.toNat < a.regs.rsi.toNat + 8)
      rw [stack] at hp
      rw [x1, outputNat]
      omega
    · rw [input]; exact e.valueAligned
    · rw [x1, outputNat, lower]
      have := e.stackLow
      have := e.aligned
      omega
    · rw [stack, lower]
      have := e.stackLow
      have := e.aligned
      omega
    · rw [sourceRead]; exact e.valueBound
    · rw [returnRead]; exact e.returnCanonical
  let ret := Quic.Vlen.X86_64.final (widthBase base) a
  have valBound : (a.mem.readSize .q a.regs.rdi).toNat < 2^62 := by rw [sourceRead]; exact e.valueBound
  have leaf : ret.mem = a.mem.writeSize .q a.regs.rsi
      (BitVec.ofNat 64 (Quic.Vlen.width (UInt64.ofBitVec (a.mem.readSize .q a.regs.rdi)) valBound)) :=
    Quic.Vlen.X86_64.equal.referenceOutput (widthBase base) a pre
  obtain ⟨regs, retPC, retLive⟩ := Quic.Vlen.X86_64.equal.callingConvention (widthBase base) a pre
  refine ⟨a, ret, prefixExec, pre, widthCode, rfl, retPC.trans returnRead, retLive, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [show ret.regs = _ from regs]
    exact congrArg (fun w : Val => w+8) stack
  · exact congrArg Regs.rax regs
  · exact (congrArg Regs.r12 regs).trans value
  · exact (congrArg Regs.r13 regs).trans id
  · exact (congrArg Regs.r14 regs).trans cap
  · exact (congrArg Regs.r15 regs).trans out
  · change ret.mem = _
    have same (x y : Val) (eq : x = y) (hx : x.toNat < 2^62) (hy : y.toNat < 2^62) :
        Quic.Vlen.width (UInt64.ofBitVec x) hx = Quic.Vlen.width (UInt64.ofBitVec y) hy := by
      subst y
      rfl
    have widths := same _ _ sourceRead valBound e.valueBound
    let width := BitVec.ofNat 64 (Quic.Vlen.width (UInt64.ofBitVec (a.mem.readSize .q a.regs.rdi)) valBound)
    let saved := (writeWords s.mem (saves s)).writeSize .q (stackBase s) (address base 39)
    have setMem := congrArg (fun m : Mem => m.writeSize .q a.regs.rsi width) mem
    have setPtr := congrArg (fun p : Val => saved.writeSize .q p width) x1
    have setWidth := congrArg
      (fun n : Nat => saved.writeSize .q (widthPointer s) (BitVec.ofNat 64 n))
      widths
    exact leaf.trans (setMem.trans (setPtr.trans setWidth))

end Quic.TPInt.X86_64
