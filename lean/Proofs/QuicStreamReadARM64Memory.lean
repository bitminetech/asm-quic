import Proofs.QuicStreamReadARM64Steps

namespace Quic.StreamRead.ARM64

open Arm64 Quic.Baseline

def CoreFrame (s t : CPU) : Prop :=
  (∀ r : BitVec 5, 10 < r.toNat → t.regs.read r = s.regs.read r) ∧
  {t with regs := s.regs, pc := s.pc, pstate := s.pstate, mem := s.mem} = s

theorem CoreFrame.refl (s : CPU) : CoreFrame s s := by
  exact ⟨fun _ _ => rfl, by cases s; rfl⟩

theorem CoreFrame.trans {s t u : CPU} (a : CoreFrame s t) (b : CoreFrame t u) :
    CoreFrame s u := by
  refine ⟨fun r h => (b.1 r h).trans (a.1 r h), ?_⟩
  have same := congrArg
    (fun x : CPU => {x with regs := s.regs, pc := s.pc, pstate := s.pstate, mem := s.mem}) b.2
  exact same.trans a.2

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

theorem framePC (s : CPU) (pc : Word) : CoreFrame s (s.setPC pc) :=
  ⟨fun _ _ => rfl, by cases s; rfl⟩

theorem frameMem (s : CPU) (m : Memory) : CoreFrame s (s.setMem m) :=
  ⟨fun _ _ => rfl, by cases s; rfl⟩

theorem framePS (s : CPU) (p : PState) : CoreFrame s (s.setPState p) :=
  ⟨fun _ _ => rfl, by cases s; rfl⟩

theorem frameReg (s : CPU) (r : BitVec 5) (v : Word) (h : r.toNat ≤ 10) :
    CoreFrame s (s.writeReg64 (g r) v) := by
  have low : r ≠ 31#5 := by intro eq; subst r; contradiction
  refine ⟨?_, ?_⟩
  · intro q hq
    have different : q ≠ r := by intro eq; subst q; omega
    simp [State.writeReg64, RegFile.read, RegFile.write, low, different]
  · simp only [State.writeReg64]

theorem framePut (base : Address) (i : Nat) (s : CPU) (r : BitVec 5) (a : Word)
    (scratch : r.toNat ≤ 10) : CoreFrame s (put base i s r a) :=
  (frameReg s r a scratch).trans (framePC _ _)

theorem frameStatus (base : Address) (i : Nat) (s : CPU) (r : BitVec 5) (a b : Word)
    (scratch : r.toNat ≤ 10) : CoreFrame s (statusResult base i s r a b) :=
  (frameReg s r _ scratch).trans <| (framePS _ _).trans (framePC _ _)

theorem frameStore (base : Address) (i : Nat) (s : CPU) (a : Address) (v : Byte) :
    CoreFrame s (storedByte base i s a v) := (frameMem _ _).trans (framePC _ _)

theorem frameFlags (base : Address) (i : Nat) (s : CPU) (f : PState) :
    CoreFrame s (flags base i s f) := (framePS _ _).trans (framePC _ _)

theorem imageAfterWrite {base : Address} {m : Memory} (img : Image base m)
    {p : Address} {b : Byte} (apart : ∀ j < 264, p ≠ address base j) :
    Image base (m.write8 p b) := by
  intro k
  have code := img k
  have apartWord (j : Nat) (small : j < 4) : site base k.val + BitVec.ofNat 64 j ≠ p := by
    intro hit
    apply apart (4*k.val + j)
    · have index : k.val < 66 := k.isLt
      omega
    · exact hit.symm.trans (address_add base (4*k.val) j)
  have word :
      (m.write8 p b).read32 (site base k.val) = m.read32 (site base k.val) := by
    simp only [Memory.read32]
    rw [readUnchanged _ _ _ _ (apartWord 3 (by decide)),
      readUnchanged _ _ _ _ (apartWord 2 (by decide)), readUnchanged _ _ _ _ (apartWord 1 (by decide))]
    exact congrArg _ (readUnchanged _ _ _ _ (by simpa using apartWord 0 (by decide)))
  refine ⟨code.1, ?_, word.trans code.2.2⟩
  change (m.write8 p b).allPerm _ _ _ = true
  rw [allPermUnchanged (funext (permUnchanged m p b))]
  exact code.2.1

theorem Ready.storeByte {base resume : Address} {s : CPU} (h : Ready base resume s)
    (i : Nat) (p : Address) (b : Byte) (apart : ∀ j < 264, p ≠ address base j) :
    Ready base resume (storedByte base i s p b) :=
  ⟨imageAfterWrite h.loaded apart, h.live, h.apart⟩

end Quic.StreamRead.ARM64
