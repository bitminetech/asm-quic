import Proofs.QuicStreamReadX86Select
import Proofs.QuicStreamReadX86Frame

namespace Quic.StreamRead.X86_64

open X86 Quic.Baseline Quic.Put24.Contract
set_option maxRecDepth 4096
set_option maxHeartbeats 3000000

theorem afterByteMem (base : Address) (s : Cpu) :
    (afterByte base s).mem = s.mem.write s.regs.r8 (s.mem.read s.regs.rax) := by
  unfold afterByte
  split <;> simp [toSite, decrementRequest, decrementPayload, incrementDestination,
    incrementSource, sub, add, put, copiedInput, copiedOutput, Regs.get, Regs.set, Value.writeView]
  all_goals congr 1 <;> simp [Value.trunc, Size.mask] <;> exact BitVec.and_allOnes

theorem afterByteRegs (base : Address) (s : Cpu) :
    (afterByte base s).regs.rax = s.regs.rax + 1 ∧
    (afterByte base s).regs.r8 = s.regs.r8 + 1 ∧
    (afterByte base s).regs.r9 = s.regs.r9 - 1 ∧
    (s.regs.r9 ≠ 1 → (afterByte base s).regs.rdx = s.regs.rdx - 1) := by
  unfold afterByte
  split <;> simp_all [toSite, decrementRequest, decrementPayload, incrementDestination,
    incrementSource, sub, add, put, copiedInput, copiedOutput, Regs.get, Regs.set]

theorem byteLive (base : Address) (s : Cpu) : (afterByte base s).ms = s.ms := by
  unfold afterByte
  split <;> rfl

theorem afterBytePC (base : Address) (s : Cpu) :
    (afterByte base s).rip = site base (if s.regs.r9 = 1#64 ∨ s.regs.rdx = 1#64 then 59 else 51) := by
  unfold afterByte
  by_cases h : s.regs.r9 = 1#64 <;> simp [h, toSite]

theorem copiedImage {base : Address} {s : State} (image : Image base s)
    (apart : ∀ j < X86_64.image.length, address base j ≠ s.cpu.regs.r8) :
    Image base {s with cpu := copiedOutput base (copiedInput base s.cpu)} := by
  intro j hj
  refine ⟨?_, (image j hj).2⟩
  change (s.cpu.mem.write s.cpu.regs.r8 _).read (address base j) = _
  rw [Mem.read_write_ne _ _ _ _ (apart j hj)]
  exact (image j hj).1

def copyEvents (base src dst : Address) (count : Nat) : Nat → List Access
  | 0 => []
  | n + 1 => [readAt base 51 3 src 1, writeAt base 52 3 dst,
      idle base 53 4, idle base 54 4, idle base 55 4, idle base 56 2] ++
      (if count = 1 then [] else [idle base 57 4, idle base 58 2]) ++
      copyEvents base (src + 1) (dst + 1) (count - 1) n

structure CopyLoan (base stop : Address) (s : State) (n : Nat) : Prop where
  ready : Ready base stop s
  steps : n = min s.cpu.regs.r9.toNat s.cpu.regs.rdx.toNat
  pc : s.cpu.rip = site base (if n = 0 then 59 else 51)
  apart : ∀ i < n, ∀ j < n, address s.cpu.regs.rax i ≠ address s.cpu.regs.r8 j
  code : ∀ i < n, ∀ j < image.length, address base j ≠ address s.cpu.regs.r8 i
  distinct : ∀ i < n, ∀ j < n, address s.cpu.regs.r8 i = address s.cpu.regs.r8 j → i = j

structure CopyResult (base stop : Address) (s t : State) (n : Nat) : Prop where
  ready : Ready base stop t
  pc : t.cpu.rip = site base 59
  src : t.cpu.regs.rax = address s.cpu.regs.rax n
  dst : t.cpu.regs.r8 = address s.cpu.regs.r8 n
  count : t.cpu.regs.r9.toNat + n = s.cpu.regs.r9.toNat
  frame : frame s t
  stable : let r := t.cpu.regs
    r.rcx = s.cpu.regs.rcx ∧ r.rdi = s.cpu.regs.rdi ∧ r.rsi = s.cpu.regs.rsi ∧
      r.r11 = s.cpu.regs.r11 ∧ r.rsp = s.cpu.regs.rsp
  bytes : ∀ i < n, t.cpu.mem.read (address s.cpu.regs.r8 i) = s.cpu.mem.read (address s.cpu.regs.rax i)
  untouched : ∀ a, (∀ i < n, a ≠ address s.cpu.regs.r8 i) → t.cpu.mem.read a = s.cpu.mem.read a

private theorem wordDec {a : Val} (nonzero : 0 < a.toNat) : (a - 1).toNat = a.toNat - 1 := by
  change (a - 1#64).toNat = a.toNat - 1
  simp only [BitVec.toNat_sub, BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod]
  have bound := a.isLt
  omega

private theorem wordOne (a : Val) : a.toNat = 1 ↔ a = 1#64 :=
  ⟨fun h => BitVec.eq_of_toNat_eq h, congrArg BitVec.toNat⟩

private theorem increment (a : Address) (i : Nat) : address (a + 1) i = address a (i+1) := by
  simpa [address, Nat.add_comm 1] using address_add a 1 i

theorem copyRange {base stop : Address} {s : State} {n : Nat} (h : CopyLoan base stop s n) :
    ∃ t, Walk base stop (copyEvents base s.cpu.regs.rax s.cpu.regs.r8 s.cpu.regs.r9.toNat n) s t ∧
      CopyResult base stop s t n := by
  induction n generalizing s with
  | zero =>
    exact ⟨s, .nil s, h.ready, by simpa using h.pc, by simp, by simp, by simp,
      ⟨rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl, rfl, rfl⟩, fun i hi => (Nat.not_lt_zero _ hi).elim,
      fun _ _ => rfl⟩
  | succ n ih =>
    let u := {s with cpu := afterByte base s.cpu}
    have mem : u.cpu.mem = s.cpu.mem.write s.cpu.regs.r8 (s.cpu.mem.read s.cpu.regs.rax) :=
      afterByteMem _ _
    have apart₀ : ∀ j < image.length, address base j ≠ s.cpu.regs.r8 := by
      simpa using h.code 0 (by omega)
    have imageAfter := copiedImage h.ready.loaded apart₀
    have walk : Walk base stop (byteTrace base s.cpu) s u :=
      byteWalk h.ready (by simpa using h.pc) imageAfter
    obtain ⟨src, dst, counter, chunk⟩ := afterByteRegs base s.cpu
    change u.cpu.regs.rax = _ at src
    change u.cpu.regs.r8 = _ at dst
    change u.cpu.regs.r9 = _ at counter
    have minCount := h.steps
    have requestPos : 0 < s.cpu.regs.r9.toNat := by omega
    have chunkPos : 0 < s.cpu.regs.rdx.toNat := by omega
    have afterCount : u.cpu.regs.r9.toNat = s.cpu.regs.r9.toNat - 1 := by
      rw [counter, wordDec requestPos]
    have lastIff : (s.cpu.regs.r9 = 1#64 ∨ s.cpu.regs.rdx = 1#64) ↔ n = 0 := by
      rw [← wordOne, ← wordOne]
      omega
    have q : u.cpu.rip = site base (if n = 0 then 59 else 51) := by
      change (afterByte base s.cpu).rip = _
      simp only [afterBytePC, lastIff]
    have steps : n = min u.cpu.regs.r9.toNat u.cpu.regs.rdx.toNat := by
      rw [afterCount]
      by_cases last : s.cpu.regs.r9 = 1#64
      · have done : n = 0 := lastIff.mp (Or.inl last)
        rw [done, (wordOne _).mpr last]
        simp
      · change n = min _ (afterByte base s.cpu).regs.rdx.toNat
        rw [chunk last, wordDec chunkPos]
        omega
    have ready : Ready base stop u := by
      refine ⟨?_, (byteLive _ _).trans h.ready.live, h.ready.apart, h.ready.canonical⟩
      intro j hj
      refine ⟨?_, (h.ready.loaded j hj).2⟩
      rw [mem, Mem.read_write_ne _ _ _ _ (apart₀ j hj)]
      exact (h.ready.loaded j hj).1
    have loan : CopyLoan base stop u n := by
      refine ⟨ready, steps, q, ?_, ?_, ?_⟩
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
    refine ⟨t, ?_, result.ready, result.pc, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [src, dst, afterCount] at tail
      simpa only [copyEvents, wordOne, byteTrace, List.append_assoc] using walk.append tail
    · rw [result.src, src, increment, Nat.add_comm]
    · rw [result.dst, dst, increment, Nat.add_comm]
    · have counted := result.count
      omega
    · exact frameTrans (afterByteFrame base s) result.frame
    · obtain ⟨a, b, c, d, e⟩ := afterByteStable base s.cpu
      obtain ⟨f, g, h, i, j⟩ := result.stable
      exact ⟨f.trans a, g.trans b, h.trans c, i.trans d, j.trans e⟩
    · intro i hi
      cases i with
      | zero =>
        simp only [address_zero]
        rw [result.untouched _ (fun j hj => ?_), mem]
        · exact Mem.read_write_same _ _ _
        · rw [dst, increment]
          intro eq
          have impossible := h.distinct 0 (by omega) (j+1) (by omega) (by simpa using eq)
          omega
      | succ i =>
        have copied := result.bytes i (by omega)
        rw [src, dst, increment, increment, mem] at copied
        rw [Mem.read_write_ne _ _ _ _ (by simpa using h.apart (i+1) (by omega) 0 (by omega))] at copied
        exact copied
    · intro a untouched
      rw [result.untouched _ (fun i hi => ?_), mem]
      · exact Mem.read_write_ne _ _ _ _ (by simpa using untouched 0 (by omega))
      · rw [dst, increment]
        exact untouched _ (by omega)

end Quic.StreamRead.X86_64
