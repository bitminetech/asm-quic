import Proofs.QuicTlsAppendARM64

namespace Quic.TlsAppend.ARM64

open Arm64 Quic.Baseline

def CoreFrame (s t : CPU) : Prop :=
  (∀ r : BitVec 5, 7 < r.toNat → t.regs.read r = s.regs.read r) ∧
  {t with regs := s.regs, pc := s.pc, pstate := s.pstate, mem := s.mem} = s

theorem CoreFrame.refl (s : CPU) : CoreFrame s s := by
  exact ⟨fun _ _ => rfl, by cases s; rfl⟩

theorem CoreFrame.trans {s t u : CPU} (a : CoreFrame s t) (b : CoreFrame t u) :
    CoreFrame s u := by
  refine ⟨fun r h => (b.1 r h).trans (a.1 r h), ?_⟩
  have same := congrArg
    (fun x : CPU => {x with regs := s.regs, pc := s.pc, pstate := s.pstate, mem := s.mem}) b.2
  exact same.trans a.2

private theorem addrShift (p : Address) (a b : Nat) :
    atOffset (atOffset p a) b = atOffset p (a + b) := by
  simp [atOffset, BitVec.ofNat_add, BitVec.add_assoc]

theorem readWritten (m : Memory) (p : Address) (b : Byte) : (m.write8 p b).read8 p = b := by
  simp [Memory.read8, Memory.write8]

theorem readUnchanged (m : Memory) (p q : Address) (b : Byte) (h : q ≠ p) :
    (m.write8 p b).read8 q = m.read8 q := by simp [Memory.read8, Memory.write8, h]

theorem permUnchanged (m : Memory) (p : Address) (b : Byte) (q : Address) :
    (m.write8 p b).perm q = m.perm q := by
  by_cases h : q = p
  · subst q
    cases h : m.cells p with
    | none => simp [Memory.write8, Memory.perm, Memory.rawPerm, h]
    | some v =>
      obtain ⟨perm, byte⟩ := v
      cases perm <;> simp [Memory.write8, Memory.perm, Memory.rawPerm, Perm.rwx, h]
  · simp [Memory.write8, Memory.perm, h]

theorem allPermUnchanged {m m' : Memory} (h : m'.perm = m.perm)
    (p : Address) (test : Option Perm → Bool) (n : Nat) :
    m'.allPerm test p n = m.allPerm test p n := by
  induction n generalizing p with
  | zero => rfl
  | succ n ih => simp [Memory.allPerm, h, ih]

private theorem writeNoLazy (m : Memory) (p : Address) (f : BitVec 8) (q : Address)
    (n : Nat) (safe : m.allNoLazyFree q n = true) : (m.write8 p f).allNoLazyFree q n = true := by
  induction n generalizing q with
  | zero => rfl
  | succ n ih =>
    simp only [Memory.allNoLazyFree, Bool.and_eq_true] at safe ⊢
    refine ⟨?_, ih _ safe.2⟩
    by_cases h : q = p
    · subst q
      cases hp : m.rawPerm p <;> simp [Memory.write8, Memory.isLazyFree, hp]
    · simpa [Memory.write8, Memory.isLazyFree, h] using safe.1

theorem readPermPreserved (m : Memory) (p : Address) (b : Byte) (q : Address) (n : Nat)
    (h : m.canRead q n = true) : (m.write8 p b).canRead q n = true := by
  simp only [Memory.canRead, Bool.and_eq_true] at h ⊢
  exact ⟨(allPermUnchanged (funext (permUnchanged m p b)) q _ n).trans h.1,
    writeNoLazy m p b q n h.2⟩

theorem writePermUnchanged {m m' : Memory} (h : m'.perm = m.perm) (p : Address) (n : Nat) :
    m'.canWrite p n = m.canWrite p n := allPermUnchanged h p _ n

def loopTrace (base src dest : Word) : Nat → List Access
  | 0 => []
  | n + 1 => byteTrace base src dest ++ loopTrace base (src + 1) (dest + 1) n

theorem loopTraceLength (base src dest : Word) (n : Nat) :
    (loopTrace base src dest n).length = 4 * n := by
  induction n generalizing src dest with
  | zero => rfl
  | succ n ih => simp [loopTrace, byteTrace, ih]; omega

structure CopyLoan (base : Address) (n : Nat) (s : CPU) : Prop where
  count : (reg s 4).toNat = n
  pc : s.pc = site base (if n = 0 then 15 else 11)
  image : Image base s.mem
  live : s.status = .Running
  source : ∀ i < n, s.mem.canRead (atOffset (reg s 1) i) 1 = true
  dest : ∀ i < n, s.mem.canWrite (atOffset (reg s 5) i) 1 = true
  dataApart : ∀ i < n, ∀ j < n, atOffset (reg s 1) i ≠ atOffset (reg s 5) j
  codeApart : ∀ i < n, ∀ j < 80, atOffset (reg s 5) i ≠ atOffset base j
  destDistinct : ∀ i < n, ∀ j < n,
    atOffset (reg s 5) i = atOffset (reg s 5) j → i = j

structure CopyResult (base : Address) (n : Nat) (s t : CPU) : Prop where
  pc : t.pc = site base 15
  image : Image base t.mem
  live : t.status = .Running
  transcript : reg t 0 = reg s 0
  total : reg t 6 = reg s 6
  core : CoreFrame s t
  permissions : t.mem.perm = s.mem.perm
  readable : ∀ v n, s.mem.canRead v n = true → t.mem.canRead v n = true
  copied : ∀ i < n, t.mem.read8 (atOffset (reg s 5) i) = s.mem.read8 (atOffset (reg s 1) i)
  unchanged : ∀ a, (∀ i < n, a ≠ atOffset (reg s 5) i) → t.mem.read8 a = s.mem.read8 a

private theorem byteFrame (base : Address) (s : CPU) : CoreFrame s (afterByte base s) := by
  refine ⟨?_, ?_⟩
  · intro r hr
    have distinct : r ≠ 1#5 ∧ r ≠ 4#5 ∧ r ≠ 5#5 ∧ r ≠ 7#5 := by
      refine ⟨?_, ?_, ?_, ?_⟩ <;> (intro eq; subst r; contradiction)
    simp [afterByte, State.setPC, State.setPState, State.setMem, State.writeReg64,
      RegFile.read, RegFile.write, distinct.1, distinct.2.1, distinct.2.2.1, distinct.2.2.2]
  · rfl

private theorem nextIndex (r : Word) (i : Nat) :
    atOffset (r + 1) i = atOffset r (i + 1) := by
  simpa [atOffset, Nat.add_comm] using addrShift r 1 i

theorem copyLoop (away : ∀ i < 20, site base i ≠ resume) {s : CPU} {n : Nat}
    (h : CopyLoan base n s) :
    ∃ t, Segment base resume s (loopTrace base (reg s 1) (reg s 5) n) t ∧
      CopyResult base n s t := by
  induction n generalizing s with
  | zero =>
    refine ⟨s, .atEnd _, ?_⟩
    exact ⟨by simpa using h.pc, h.image, h.live, rfl, rfl, .refl _, rfl, fun _ _ h => h,
      fun i hi => (Nat.not_lt_zero _ hi).elim, fun _ _ => rfl⟩
  | succ n ih =>
    let u := afterByte base s
    have writeMem : u.mem = s.mem.write8 (reg s 5) (s.mem.read8 (reg s 1)) := rfl
    have read₀ : s.mem.canRead (reg s 1) 1 = true := by simpa [atOffset] using h.source 0 (by omega)
    have write₀ : s.mem.canWrite (reg s 5) 1 = true := by simpa [atOffset] using h.dest 0 (by omega)
    have apart₀ (j : Nat) (hj : j < 80) : reg s 5 ≠ atOffset base j := by
      simpa [atOffset] using h.codeApart 0 (by omega) j hj
    have step := byteStep (resume := resume) (by simpa using h.pc) away h.image h.live read₀ write₀ apart₀
    have source : reg u 1 = reg s 1 + 1 := rfl
    have dest : reg u 5 = reg s 5 + 1 := rfl
    have reg₀ : reg u 0 = reg s 0 := rfl
    have reg₆ : reg u 6 = reg s 6 := rfl
    have total : (reg u 4).toNat = n := by
      change (reg s 4 - 1#64).toNat = n
      have nonzero := h.count
      simp only [BitVec.toNat_sub, BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod]
      have bound := (reg s 4).isLt
      omega
    have pc : u.pc = site base (if n = 0 then 15 else 11) := by
      change site base (if reg s 4 = 1 then 15 else 11) = _
      have countEq := h.count
      have iff₁ : reg s 4 = 1 ↔ n = 0 := by
        constructor
        · intro e
          have one := congrArg BitVec.toNat e
          change (reg s 4).toNat = 1 at one
          omega
        · intro e
          apply BitVec.eq_of_toNat_eq
          change (reg s 4).toNat = 1
          omega
      simp only [iff₁]
    have permissions : u.mem.perm = s.mem.perm := by
      rw [writeMem]
      funext q
      exact permUnchanged _ _ _ q
    have image : Image base u.mem := by rw [writeMem]; exact preserveImage h.image apart₀ _
    have tailLoan : CopyLoan base n u := by
      refine ⟨total, pc, image, h.live, ?_, ?_, ?_, ?_, ?_⟩
      · intro i hi
        rw [writeMem, source, nextIndex]
        exact readPermPreserved _ _ _ _ _ (h.source _ (by omega))
      · intro i hi
        rw [writePermUnchanged permissions, dest, nextIndex]
        exact h.dest _ (by omega)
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
      facts.total.trans reg₆, (byteFrame base s).trans facts.core, facts.permissions.trans permissions,
      ?_, ?_, ?_⟩
    · intro v w hv
      apply facts.readable
      rw [writeMem]
      exact readPermPreserved _ _ _ _ _ hv
    · intro i hi
      cases i with
      | zero =>
        simp only [show ∀ r : Word, atOffset r 0 = r by simp [atOffset]]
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
        have different' : atOffset (reg s 1) (i + 1) ≠ reg s 5 := by simpa [atOffset] using different
        rw [readUnchanged _ _ _ _ different'] at copy
        exact copy
    · intro a hnone
      rw [facts.unchanged _ (fun i hi => ?_), writeMem, readUnchanged]
      · simpa [atOffset] using hnone 0 (by omega)
      · rw [dest, nextIndex]
        exact hnone (i + 1) (by omega)

end Quic.TlsAppend.ARM64
