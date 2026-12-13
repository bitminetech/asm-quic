import Proofs.QuicCertMessageX86_64Steps

namespace Quic.CertMessage.X86_64

open X86 Quic.Baseline

private theorem readWritten (m : Mem) (p : Val) (b : Byte) : (m.write p b).read p = b := by
  simp [Mem.read, Mem.write]

private theorem readUnchanged (m : Mem) (p q : Val) (b : Byte) (h : q ≠ p) :
    (m.write p b).read q = m.read q := by simp [Mem.read, Mem.write, Ne.symm h]

def loopTrace (base src dest : Val) : Nat → List Access
  | 0 => []
  | n + 1 => byteTrace base src dest ++ loopTrace base (src + 1) (dest + 1) n

theorem loopTraceLength (base src dest : Val) (n : Nat) :
    (loopTrace base src dest n).length = 6 * n := by
  induction n generalizing src dest with
  | zero => rfl
  | succ n ih => simp [loopTrace, byteTrace, ih]; omega

structure CopyLoan (base : Address) (n : Nat) (s : State) : Prop where
  count : s.cpu.regs.rax.toNat = n
  pc : s.cpu.rip = atOffset base (if n = 0 then 148 else 131)
  image : Image base s
  live : s.cpu.ms = none
  dataApart : ∀ i < n, ∀ j < n, atOffset s.cpu.regs.rdi i ≠ atOffset s.cpu.regs.rdx j
  codeApart : ∀ i < n, ∀ j < 173, atOffset s.cpu.regs.rdx i ≠ atOffset base j
  destDistinct : ∀ i < n, ∀ j < n,
    atOffset s.cpu.regs.rdx i = atOffset s.cpu.regs.rdx j → i = j

structure CopyResult (base : Address) (n : Nat) (s t : State) : Prop where
  pc : t.cpu.rip = atOffset base 148
  image : Image base t
  live : t.cpu.ms = none
  transcript : t.cpu.regs.rcx = s.cpu.regs.rcx
  total : t.cpu.regs.r10 = s.cpu.regs.r10
  destinationEnd : t.cpu.regs.rdx = atOffset s.cpu.regs.rdx n
  core : CoreFrame s.cpu t.cpu
  stack : t.cpu.regs.rsp = s.cpu.regs.rsp
  metadata : {t with cpu := s.cpu} = s
  copied : ∀ i < n, t.cpu.mem.read (atOffset s.cpu.regs.rdx i) = s.cpu.mem.read (atOffset s.cpu.regs.rdi i)
  unchanged : ∀ a, (∀ i < n, a ≠ atOffset s.cpu.regs.rdx i) → t.cpu.mem.read a = s.cpu.mem.read a

private theorem nextIndex (r : Val) (i : Nat) :
    atOffset (r + 1) i = atOffset r (i + 1) := by
  simpa [atOffset, Nat.add_comm] using offset_add r 1 i

theorem copyLoop (branchCanonical : canonical (atOffset base 131) = true) (away : ∀ i < 173, atOffset base i ≠ resume) {s : State} {n : Nat}
    (h : CopyLoan base n s) :
    ∃ t, Segment base resume s (loopTrace base s.cpu.regs.rdi s.cpu.regs.rdx n) t ∧
      CopyResult base n s t := by
  induction n generalizing s with
  | zero =>
    refine ⟨s, .atEnd _, ?_⟩
    exact ⟨by simpa using h.pc, h.image, h.live, rfl, rfl, by simp [atOffset], .refl _, rfl, rfl,
      fun i hi => (Nat.not_lt_zero _ hi).elim, fun _ _ => rfl⟩
  | succ n ih =>
    let u : State := {s with cpu := afterByte base s.cpu}
    have writeMem : u.cpu.mem = s.cpu.mem.write s.cpu.regs.rdx (s.cpu.mem.read s.cpu.regs.rdi) := rfl
    have apart₀ (j : Nat) (hj : j < 173) : s.cpu.regs.rdx ≠ atOffset base j := by
      simpa [atOffset] using h.codeApart 0 (by omega) j hj
    have step := byteStep (resume := resume) (by simpa using h.pc) away h.image h.live branchCanonical apart₀
    have source : u.cpu.regs.rdi = s.cpu.regs.rdi + 1 := rfl
    have dest : u.cpu.regs.rdx = s.cpu.regs.rdx + 1 := rfl
    have reg₀ : u.cpu.regs.rcx = s.cpu.regs.rcx := rfl
    have reg₆ : u.cpu.regs.r10 = s.cpu.regs.r10 := rfl
    have total : u.cpu.regs.rax.toNat = n := by
      change (s.cpu.regs.rax - 1#64).toNat = n
      have nonzero := h.count
      simp only [BitVec.toNat_sub, BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod]
      have bound := s.cpu.regs.rax.isLt
      omega
    have pc : u.cpu.rip = atOffset base (if n = 0 then 148 else 131) := by
      change atOffset base (if s.cpu.regs.rax = 1 then 148 else 131) = _
      have countEq := h.count
      have iff₁ : s.cpu.regs.rax = 1 ↔ n = 0 := by
        constructor
        · intro e
          have one := congrArg BitVec.toNat e
          change s.cpu.regs.rax.toNat = 1 at one
          omega
        · intro e
          apply BitVec.eq_of_toNat_eq
          change s.cpu.regs.rax.toNat = 1
          omega
      simp only [iff₁]
    have image : Image base u := preserveImage h.image apart₀ _
    have tailLoan : CopyLoan base n u := by
      refine ⟨total, pc, image, h.live, ?_, ?_, ?_⟩
      · intro i hi j hj
        rw [source, dest, nextIndex, nextIndex]
        exact h.dataApart _ (by omega) _ (by omega)
      · intro i hi j hj
        rw [dest, nextIndex]
        exact h.codeApart _ (by omega) _ hj
      · intro i hi j hj same
        rw [dest, nextIndex, nextIndex] at same
        have := h.destDistinct _ (by omega) _ (by omega) same
        omega
    obtain ⟨t, trace, facts⟩ := ih tailLoan
    have trace' := Segment.join step trace
    rw [source, dest] at trace'
    refine ⟨t, trace', facts.pc, facts.image, facts.live, facts.transcript.trans reg₀,
      facts.total.trans reg₆, by rw [facts.destinationEnd, dest, nextIndex], (byteFrame base s.cpu).trans facts.core, facts.stack, ?_, ?_, ?_⟩
    · exact congrArg (fun v : State => {v with cpu := s.cpu}) facts.metadata
    · intro i hi
      cases i with
      | zero =>
        simp only [show ∀ r : Val, atOffset r 0 = r by simp [atOffset]]
        rw [facts.unchanged _ (fun j hj => ?_), writeMem, readWritten]
        rw [dest, nextIndex]
        intro same
        have contradiction₁ := h.destDistinct 0 (by omega) (j + 1) (by omega)
          (by simpa [atOffset] using same)
        omega
      | succ i =>
        have copy := facts.copied i (by omega)
        rw [source, dest, nextIndex, nextIndex, writeMem] at copy
        have different := h.dataApart (i + 1) hi 0 (by omega)
        have different' : atOffset s.cpu.regs.rdi (i + 1) ≠ s.cpu.regs.rdx := by simpa [atOffset] using different
        rw [readUnchanged _ _ _ _ different'] at copy
        exact copy
    · intro a hnone
      rw [facts.unchanged _ (fun i hi => ?_), writeMem, readUnchanged]
      · simpa [atOffset] using hnone 0 (by omega)
      · rw [dest, nextIndex]
        exact hnone (i + 1) (by omega)

end Quic.CertMessage.X86_64
