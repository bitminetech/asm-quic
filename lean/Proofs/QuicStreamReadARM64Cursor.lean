import Proofs.QuicStreamReadARM64Arithmetic

namespace Quic.StreamRead.ARM64

open Arm64 Quic.Baseline
set_option maxRecDepth 4096
set_option maxHeartbeats 8000000

def chunkAddress (s : CPU) : Address := reg s 1 + reg s 7
def chunkLength (s : CPU) : Word := s.mem.read64 (chunkAddress s + 8)
def chunkNext (s : CPU) : Word := s.mem.read64 (chunkAddress s)

def HeaderChecks (s : CPU) : Prop :=
  reg s 7 ≠ 0#64 ∧ reg s 7 &&& 7#64 = 0#64 ∧ reg s 7 ≤ reg s 3

def ChunkChecks (s : CPU) : Prop :=
  chunkLength s ≠ 0#64 ∧ chunkLength s ≤ reg s 3 - reg s 7 ∧ chunkLength s ≤ reg s 0

theorem headerContinue (base : Address) (s : CPU) (header : HeaderChecks s) (chunk : ChunkChecks s) :
    let path := headerTest base s
    let t := path.cpu
    path.result = .checked ∧ t.pc = site base 41 ∧
    reg t 0 = reg s 0 - chunkLength s ∧ reg t 1 = reg s 1 ∧ reg t 2 = chunkLength s ∧
    reg t 3 = reg s 3 ∧ reg t 4 = reg s 4 ∧ reg t 5 = reg s 5 ∧ reg t 6 = reg s 6 ∧
    reg t 7 = chunkNext s ∧ reg t 10 = chunkAddress s := by
  rcases header with ⟨link, align, bound⟩
  rcases chunk with ⟨len, capacity, remaining⟩
  simp only [headerTest]
  rw [if_neg link, if_neg (not_not_intro align), if_neg (BitVec.not_lt.mpr bound)]
  change _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _
  simp only [chunkLength, chunkAddress] at len capacity remaining
  rw [if_neg len, if_neg (BitVec.not_lt.mpr capacity), if_neg (BitVec.not_lt.mpr remaining)]
  simp [chunkNext, chunkLength, chunkAddress]

theorem headerTerminal (base : Address) (s : CPU) (link : reg s 7 = 0#64) :
    (headerTest base s).cpu = advanceTo base 59 s := by
  simp only [headerTest, if_pos link]

theorem headerReject (base : Address) (s : CPU) (link : reg s 7 ≠ 0#64)
    (failure : ¬ (HeaderChecks s ∧ ChunkChecks s)) :
    (headerTest base s).cpu.pc = site base 60 := by
  simp only [headerTest, if_neg link]
  split
  · rfl
  rename_i align
  split
  · rfl
  rename_i bound
  split
  · rfl
  rename_i len
  split
  · rfl
  rename_i capacity
  split
  · rfl
  rename_i remaining
  exact False.elim (failure ⟨⟨link, Classical.not_not.mp align, BitVec.not_lt.mp bound⟩,
    ⟨len, BitVec.not_lt.mp capacity, BitVec.not_lt.mp remaining⟩⟩)

theorem selectReadOnly (base : Address) (s : CPU) : ReadOnly s (selected base s) := by
  have a : ReadOnly s (flags base 42 s (compareFlags (reg s 5) (reg s 2))) := ReadOnly.flags _ _ _ _
  unfold selected
  split
  · exact ((a.trans (ReadOnly.advanceTo _ _ _)).trans (ReadOnly.put _ _ _ _ _ (by decide))).trans
      (ReadOnly.advanceTo _ _ _)
  split
  · exact (a.trans (ReadOnly.advanceTo _ _ _)).trans (ReadOnly.advanceTo _ _ _)
  · exact ((((a.trans (ReadOnly.advanceTo _ _ _)).trans (ReadOnly.advanceTo _ _ _)).trans
      (ReadOnly.put _ _ _ _ _ (by decide))).trans (ReadOnly.put _ _ _ _ _ (by decide))).trans
      (ReadOnly.put _ _ _ _ _ (by decide))

theorem selectSkip (base : Address) (s : CPU) (skip : reg s 2 ≤ reg s 5) :
    let t := selected base s
    t.pc = site base 28 ∧ reg t 5 = reg s 5 - reg s 2 ∧
    ∀ r, r ≠ (5 : BitVec 5) → reg t r = reg s r := by
  simp only [selected, if_pos skip]
  refine ⟨rfl, reg_put (by decide), ?_⟩
  intro r away
  rw [reg_advanceTo, reg_put_other away]
  rfl

theorem selectDone (base : Address) (s : CPU) (unskipped : reg s 5 < reg s 2)
    (empty : reg s 6 = 0#64) :
    let t := selected base s
    t.pc = site base 28 ∧ ∀ r, reg t r = reg s r := by
  simp only [selected, if_neg (BitVec.not_le.mpr unskipped), if_pos empty]
  exact ⟨rfl, fun _ => rfl⟩

theorem selectCopy (base : Address) (s : CPU) (unskipped : reg s 5 < reg s 2)
    (nonempty : reg s 6 ≠ 0#64) :
    let t := selected base s
    t.pc = site base 47 ∧ reg t 10 = reg s 10 + 16 + reg s 5 ∧ reg t 2 = reg s 2 - reg s 5 ∧
    (∀ r, r ≠ (2 : BitVec 5) → r ≠ (10 : BitVec 5) → reg t r = reg s r) := by
  simp only [selected, if_neg (BitVec.not_le.mpr unskipped), if_neg nonempty]
  refine ⟨rfl, ?_, ?_, ?_⟩
  · simp
  · simp
  · intro r two ten
    rw [reg_put_other two, reg_put_other ten, reg_put_other ten]
    rfl

end Quic.StreamRead.ARM64
