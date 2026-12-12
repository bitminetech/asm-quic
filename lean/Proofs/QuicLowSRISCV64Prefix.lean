import Proofs.QuicLowSRISCV64Run

set_option maxRecDepth 1000000
set_option maxHeartbeats 4000000
set_option linter.constructorNameAsVariable false

noncomputable section
namespace Quic.LowS.RISCV64
open Sail.ConcurrencyInterfaceV1.PreSail
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open EthLib.Base.ByteOrder

private theorem appendZero {m n : Nat} (x : BitVec m) (y : BitVec n) :
    BitVec.append x y = 0#(m+n) ↔ x = 0#m ∧ y = 0#n := by
  constructor
  · intro h
    have eq := congrArg BitVec.toNat h
    change x.toNat <<< n ||| y.toNat = 0 at eq
    have left : x.toNat <<< n ≤ x.toNat <<< n ||| y.toNat := Nat.left_le_or
    have right : y.toNat ≤ x.toNat <<< n ||| y.toNat := Nat.right_le_or
    rw [eq] at left right
    exact ⟨BitVec.eq_of_toNat_eq (Nat.shiftLeft_eq_zero_iff.mp (Nat.eq_zero_of_le_zero left)),
      BitVec.eq_of_toNat_eq (Nat.eq_zero_of_le_zero right)⟩
  · rintro ⟨rfl, rfl⟩
    apply BitVec.eq_of_toNat_eq
    simp

private theorem wordZero (m : LinuxMapping) (a : Address) (n : Nat) :
    mappedBytes m a n = BitVec.ofNat (8 * n) 0 ↔ ∀ i < n, m.byteAt (address a i) = 0 := by
  induction n generalizing a with
  | zero => simp [mappedBytes]
  | succ n ih =>
    cases n with
    | zero =>
      constructor
      · intro hz i hi
        have : i = 0 := by omega
        subst i
        simpa [address, mappedBytes] using hz
      · intro h
        simpa [address, mappedBytes] using h 0 (by decide)
    | succ n =>
      rw [mappedBytes]
      erw [appendZero, ih]
      have addr (i : Nat) : address (a + 1#64) i = address a (i + 1) := by
        simp [address, BitVec.ofNat_add, BitVec.add_comm (1#64), BitVec.add_assoc]
      constructor
      · rintro ⟨rest, first⟩ (i | i) hi
        · simpa [address] using first
        · rw [← addr i]
          exact rest i (by omega)
      · intro f
        refine ⟨fun i hi => ?_, ?_⟩
        · rw [addr]
          exact f (i + 1) (by omega)
        · simpa [address] using f 0 (by omega)

private theorem inputOr_all {l s} (h : Loaded l s) :
    inputOr s.mapping s.buffer = 0#64 ↔ ∀ i < 32, before s (address s.buffer i) = 0 := by
  have neutral : ∀ j < 4, (mappedBytes s.mapping (address s.buffer (8 * j)) 8 = 0#64 ↔
      ∀ i < 8, before s (address s.buffer (8 * j + i)) = 0) := by
    intro j hj
    rw [wordZero]
    have byte (i : Nat) (hi : i < 8) :
        s.mapping.byteAt (address (address s.buffer (8 * j)) i) = before s (address s.buffer (8 * j + i)) := by
      change s.mapping.byteAt (address s.buffer (8 * j) + BitVec.ofNat 64 i) = _
      rw [nextAddress]
      exact h.inputBytes _ (by omega)
    exact ⟨fun f i hi => (byte i hi).symm.trans (f i hi), fun f i hi => (byte i hi).trans (f i hi)⟩
  unfold inputOr
  simp only [BitVec.or_eq_zero_iff]
  rw [neutral 0 (by decide), neutral 1 (by decide), neutral 2 (by decide), neutral 3 (by decide)]
  constructor
  · rintro ⟨⟨⟨a, b⟩, c⟩, d⟩ i hi
    obtain h0 | h1 | h2 | h3 : i < 8 ∨ (8 ≤ i ∧ i < 16) ∨
        (16 ≤ i ∧ i < 24) ∨ (24 ≤ i ∧ i < 32) := by omega
    · simpa using a i h0
    · simpa [show 8 + (i - 8) = i by omega] using b (i - 8) (by omega)
    · simpa [show 16 + (i - 16) = i by omega] using c (i - 16) (by omega)
    · simpa [show 24 + (i - 24) = i by omega] using d (i - 24) (by omega)
  · intro f
    exact ⟨⟨⟨fun i hi => f _ (by omega), fun i hi => f _ (by omega)⟩,
      fun i hi => f _ (by omega)⟩, fun i hi => f _ (by omega)⟩

private theorem ofBE_zero (xs : List UInt8) :
    ofBE xs = 0 ↔ ∀ i (hi : i < xs.length), xs[i] = 0 := by
  induction xs with
  | nil => simp [ofBE_eq_foldl]
  | cons x xs ih =>
    rw [ofBE_cons, Nat.add_eq_zero_iff, Nat.mul_eq_zero, ih]
    have power : 256 ^ xs.length ≠ 0 := Nat.ne_of_gt (Nat.pow_pos (by decide))
    simp only [power, or_false]
    constructor
    · rintro ⟨zero, tail⟩ (i | i) hi
      · exact UInt8.toNat_inj.mp zero
      · exact tail i (by simpa using hi)
    · intro f
      exact ⟨congrArg UInt8.toNat (f 0 (by simp)), fun i hi => f (i + 1) (by simpa using hi)⟩

private theorem snapshotRead (read : Address → BitVec 8) (p : Address) (i : Nat)
    (inside : i < (snapshot read p).toList.length) :
    (List.get (snapshot read p).toList ⟨i, inside⟩).toBitVec = read (address p i) := by
  rw [List.get_eq_getElem, Vector.getElem_toList]
  unfold snapshot
  rw [Vector.getElem_ofFn]

theorem inputOr_zero {l s} (h : Loaded l s) :
    inputOr s.mapping s.buffer = 0#64 ↔ ofBE (key l s).bytes.toList = 0 := by
  rw [inputOr_all h, ofBE_zero]
  have byte (i : Nat) (hi : i < (key l s).bytes.toList.length) :
      (List.get (key l s).bytes.toList ⟨i, hi⟩).toBitVec = before s (address s.buffer i) := by
    exact snapshotRead (before s) s.buffer i hi
  constructor
  · intro f i hi
    exact UInt8.eq_of_toBitVec_eq ((byte i hi).trans (f i (by simpa using hi)))
  · intro f i hi
    have hlist : i < (key l s).bytes.toList.length := by simpa using hi
    exact (byte i hlist).symm.trans (congrArg UInt8.toBitVec (f i hlist))


theorem prefixSelect {l s} (h : Loaded l s) :
    let p := key l s
    ∃ u, Executes (prefixEvents p ++ [event p.entry 28]) s.machine u ∧
      u.regs.get? .PC = some (address l.actualEntry (if ofBE p.bytes.toList = 0 then 188 else 32)) ∧
      u.regs.get? .x10 = some s.buffer ∧ ProtectedFrame fullRAM s.machine u := by
  obtain ⟨t, trace, frame, pc, reg, buf⟩ := prefixRun h
  let p := key l s
  let dest := address l.actualEntry (if ofBE p.bytes.toList = 0 then 188 else 32)
  have branch : condition .BEQ (inputOr s.mapping s.buffer) 0 =
      decide (ofBE p.bytes.toList = 0) := by
    change decide (inputOr s.mapping s.buffer = 0#64) = _
    simp only [p, inputOr_zero h]
  have step := stepBranch h ⟨frame.1, fun a _ => frame.2 a trivial⟩
    (by decide) pc rfl (by decide) (nextAddress l.actualEntry 28 160)
    0 (inputOr s.mapping s.buffer) (readZero _) (stagedReg .x11 _ reg)
    (decide (ofBE p.bytes.toList = 0)) branch
  have effect : Executes [event l.actualEntry 28] t (setPCs t dest) := by
    simpa only [dest, decide_eq_true_eq, apply_ite (address l.actualEntry)] using step
  exact ⟨setPCs t dest, trace.append effect, atSetPCs _ _,
    (regSetPCs t dest .x10 (by decide) (by decide)).trans buf,
    frame_trans frame (frameSetPCs _ _ _)⟩

end Quic.LowS.RISCV64
