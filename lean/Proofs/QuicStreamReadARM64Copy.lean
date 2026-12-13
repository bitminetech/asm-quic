import Proofs.QuicStreamReadARM64Byte

namespace Quic.StreamRead.ARM64

open Arm64 Quic.Baseline
set_option maxRecDepth 4096
set_option maxHeartbeats 2000000

def copyTrace (base src dst : Word) (requested : Nat) : Nat → List Access
  | 0 => []
  | n + 1 => byteTrace base src dst (requested == 1) ++
      copyTrace base (src + 1) (dst + 1) (requested - 1) n

structure CopyLoan (base resume : Word) (s : CPU) (n : Nat) : Prop where
  ready : Ready base resume s
  steps : n = min (reg s 6).toNat (reg s 2).toNat
  pc : s.pc = site base (if n = 0 then 55 else 47)
  source : ∀ i < n, s.mem.canRead (address (reg s 10) i) 1 = true
  destination : ∀ i < n, s.mem.canWrite (address (reg s 4) i) 1 = true
  apart : ∀ i < n, ∀ j < n, address (reg s 10) i ≠ address (reg s 4) j
  code : ∀ i < n, ∀ j < 264, address (reg s 4) i ≠ address base j
  distinct : ∀ i < n, ∀ j < n, address (reg s 4) i = address (reg s 4) j → i = j

structure CopyResult (base resume : Word) (s t : CPU) (n : Nat) : Prop where
  ready : Ready base resume t
  pc : t.pc = site base 55
  src : reg t 10 = address (reg s 10) n
  dst : reg t 4 = address (reg s 4) n
  count : (reg t 6).toNat + n = (reg s 6).toNat
  preserved : ∀ r : BitVec 5, r ≠ 2#5 → r ≠ 4#5 → r ≠ 6#5 → r ≠ 9#5 → r ≠ 10#5 →
    reg t r = reg s r
  frame : CoreFrame s t
  permiss : t.mem.perm = s.mem.perm
  readable : ∀ a w, s.mem.canRead a w = true → t.mem.canRead a w = true
  bytes : ∀ i < n, t.mem.read8 (address (reg s 4) i) = s.mem.read8 (address (reg s 10) i)
  untouched : ∀ a, (∀ i < n, a ≠ address (reg s 4) i) → t.mem.read8 a = s.mem.read8 a

theorem word_dec {a : Word} (nonzero : 0 < a.toNat) : (a - 1).toNat = a.toNat - 1 := by
  change (a - 1#64).toNat = a.toNat - 1
  simp only [BitVec.toNat_sub, BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod]
  have bound := a.isLt
  omega

theorem word_one (a : Word) : a.toNat = 1 ↔ a = 1#64 := by
  constructor
  · intro one
    exact BitVec.eq_of_toNat_eq one
  · intro one
    exact congrArg BitVec.toNat one

theorem increment (a : Word) (i : Nat) : address (a + 1) i = address a (i+1) := by
  simpa [address, Nat.add_comm 1] using address_add a 1 i

theorem copySegment {base resume : Word} {s : CPU} {n : Nat} (h : CopyLoan base resume s n) :
    ∃ t, Walk base resume
      (copyTrace base (reg s 10) (reg s 4) (reg s 6).toNat n) s t ∧
      CopyResult base resume s t n := by
  induction n generalizing s with
  | zero =>
    refine ⟨s, .nil s, h.ready, by simpa using h.pc, by simp, by simp, by simp,
      fun _ _ _ _ _ _ => rfl, .refl _, rfl, fun _ _ h => h, fun i hi => (Nat.not_lt_zero _ hi).elim, fun _ _ => rfl⟩
  | succ n ih =>
    let u := afterByte base s
    have mem : u.mem = s.mem.write8 (reg s 4) (s.mem.read8 (reg s 10)) :=
      afterByteMemory _ _
    have apart₀ : ∀ j < 264, reg s 4 ≠ address base j := by
      simpa using h.code 0 (by omega)
    have walk := byteWalk h.ready (by simpa using h.pc)
      (by simpa using h.source 0 (by omega))
      (by simpa using h.destination 0 (by omega)) apart₀
    obtain ⟨src, dst, counter, chunk⟩ := afterByteRegs base s
    have minCount := h.steps
    have requestPos : 0 < (reg s 6).toNat := by omega
    have chunkPos : 0 < (reg s 2).toNat := by omega
    have afterCount : (reg u 6).toNat = (reg s 6).toNat - 1 := by
      rw [counter, word_dec requestPos]
    have lastIff : (reg s 6 = 1#64 ∨ reg s 2 = 1#64) ↔ n = 0 := by
      rw [← word_one, ← word_one]
      omega
    have q : u.pc = site base (if n = 0 then 55 else 47) := by
      have v := afterBytePC base s
      by_cases zero : n = 0
      · rw [if_pos (lastIff.mpr zero)] at v
        rwa [if_pos zero]
      · rw [if_neg (fun h => zero (lastIff.mp h))] at v
        rwa [if_neg zero]
    have steps : n = min (reg u 6).toNat (reg u 2).toNat := by
      rw [afterCount]
      by_cases last : reg s 6 = 1#64
      · have done : n = 0 := lastIff.mp (Or.inl last)
        rw [done, (word_one _).mpr last]
        simp
      · rw [chunk last, word_dec chunkPos]
        omega
    have permiss : u.mem.perm = s.mem.perm := by
      rw [mem]
      exact funext (permUnchanged _ _ _)
    have loan : CopyLoan base resume u n := by
      refine ⟨afterByteReady base resume s h.ready apart₀, steps, q, ?_, ?_, ?_, ?_, ?_⟩
      · intro i hi
        rw [mem, src, increment]
        exact readPermPreserved _ _ _ _ _ (h.source _ (by omega))
      · intro i hi
        rw [writePermUnchanged permiss, dst, increment]
        exact h.destination _ (by omega)
      · intro i hi j hj
        rw [src, dst, increment, increment]
        exact h.apart _ (by omega) _ (by omega)
      · intro i hi j hj
        rw [dst, increment]
        exact h.code _ (by omega) _ hj
      · intro i hi j hj eq
        rw [dst, increment, increment] at eq
        have same := h.distinct _ (by omega) _ (by omega) eq
        omega
    obtain ⟨t, tail, result⟩ := ih loan
    have sameBranch : ((reg s 6).toNat == 1) = (reg s 6 == 1) := by
      cases b : (reg s 6 == 1)
      · apply beq_eq_false_iff_ne.mpr
        exact fun yes => (beq_eq_false_iff_ne.mp b) ((word_one _).mp yes)
      · apply beq_iff_eq.mpr
        exact (word_one _).mpr (beq_iff_eq.mp b)
    refine ⟨t, ?_, result.ready, result.pc, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [copyTrace, sameBranch]
      rw [src, dst, afterCount] at tail
      exact walk.append tail
    · rw [result.src, src, increment, Nat.add_comm]
    · rw [result.dst, dst, increment, Nat.add_comm]
    · have counted := result.count
      omega
    · intro r a b c d e
      exact (result.preserved r a b c d e).trans (afterByteUnchanged _ _ a b c d e)
    · exact (afterByteFrame _ _).trans result.frame
    · exact result.permiss.trans permiss
    · intro a w read
      apply result.readable
      rw [mem]
      exact readPermPreserved _ _ _ _ _ read
    · intro i hi
      cases i with
      | zero =>
        simp only [address_zero]
        rw [result.untouched _ (fun j hj => ?_), mem]
        · exact readWritten _ _ _
        · rw [dst, increment]
          intro eq
          have impossible := h.distinct 0 (by omega) (j+1) (by omega) (by simpa using eq)
          omega
      | succ i =>
        have copied := result.bytes i (by omega)
        rw [src, dst, increment, increment, mem] at copied
        rw [readUnchanged _ _ _ _ (by simpa using h.apart (i+1) (by omega) 0 (by omega))] at copied
        exact copied
    · intro a untouched
      rw [result.untouched _ (fun i hi => ?_), mem]
      · exact readUnchanged _ _ _ _ (by simpa using untouched 0 (by omega))
      · rw [dst, increment]
        exact untouched _ (by omega)

end Quic.StreamRead.ARM64
