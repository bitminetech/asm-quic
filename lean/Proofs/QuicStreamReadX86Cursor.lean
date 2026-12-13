import Proofs.QuicStreamReadX86CopyRange
import Proofs.QuicStreamReadX86Header

namespace Quic.StreamRead.X86_64

open X86 Quic.Baseline Quic.Put24.Contract
set_option maxHeartbeats 1800000

def HeaderChecks (s : Cpu) : Prop :=
  s.regs.r11 ≠ 0#64 ∧ s.regs.r11 &&& 7#64 = 0#64 ∧ s.regs.r11 ≤ s.regs.rcx

def ChunkChecks (s : Cpu) : Prop :=
  chunkLength s ≠ 0#64 ∧ chunkLength s ≤ s.regs.rcx - s.regs.r11 ∧ chunkLength s ≤ s.regs.rdi

theorem headerAccept (base : Address) (s : Cpu) (header : HeaderChecks s) (chunk : ChunkChecks s) :
    afterHeader base s = checkedHeader base s := by
  obtain ⟨link, aligned, room⟩ := header
  obtain ⟨nonempty, fit, remaining⟩ := chunk
  have mask : ¬ s.regs.r11 &&& 7 ≠ 0#64 := not_not_intro aligned
  simp only [afterHeader, if_neg link, if_neg mask, if_neg (BitVec.not_lt.mpr room),
    if_neg nonempty, if_neg (BitVec.not_lt.mpr fit), if_neg (BitVec.not_lt.mpr remaining)]

theorem headerReject (base : Address) (s : Cpu) (link : s.regs.r11 ≠ 0#64)
    (invalid : ¬ (HeaderChecks s ∧ ChunkChecks s)) : (afterHeader base s).rip = site base 65 := by
  simp only [afterHeader, if_neg link]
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
  rename_i fit
  split
  · rfl
  rename_i remain
  exact False.elim (invalid ⟨⟨link, Classical.not_not.mp align, BitVec.not_lt.mp bound⟩,
    ⟨len, BitVec.not_lt.mp fit, BitVec.not_lt.mp remain⟩⟩)

theorem headerNullPC (base : Address) (s : Cpu) (link : s.regs.r11 = 0#64) :
    (afterHeader base s).rip = site base 63 := by
  simp only [afterHeader, if_pos link]
  rfl

theorem headerStable (base : Address) (s : State) :
    let t := afterHeader base s.cpu
    frame s {s with cpu := t} ∧ t.mem = s.cpu.mem ∧ t.ms = s.cpu.ms ∧
      t.regs.rsp = s.cpu.regs.rsp ∧ t.regs.r8 = s.cpu.regs.r8 ∧
      t.regs.r9 = s.cpu.regs.r9 ∧ t.regs.r10 = s.cpu.regs.r10 ∧
      t.regs.rsi = s.cpu.regs.rsi ∧ t.regs.rcx = s.cpu.regs.rcx := by
  unfold afterHeader
  repeat' first | split | exact ⟨⟨rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem headerCheckedRegs (base : Address) (s : Cpu) :
    let t := checkedHeader base s
    t.rip = site base 45 ∧ t.regs.rdi = s.regs.rdi - chunkLength s ∧
      t.regs.rdx = chunkLength s ∧ t.regs.r11 = nextChunk s ∧
      t.regs.rax = chunkAddress s + 16 :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem selectStable (base : Address) (s : State) :
    let t := afterSelect base s.cpu
    frame s {s with cpu := t} ∧ t.mem = s.cpu.mem ∧ t.ms = s.cpu.ms ∧
      t.regs.rsp = s.cpu.regs.rsp ∧ t.regs.r8 = s.cpu.regs.r8 ∧
      t.regs.r9 = s.cpu.regs.r9 ∧ t.regs.r11 = s.cpu.regs.r11 ∧
      t.regs.rdi = s.cpu.regs.rdi ∧ t.regs.rsi = s.cpu.regs.rsi ∧ t.regs.rcx = s.cpu.regs.rcx := by
  unfold afterSelect
  repeat' first | split | exact ⟨⟨rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem selectWhole (base : Address) (s : Cpu) (skip : s.regs.rdx ≤ s.regs.r10) :
    let t := afterSelect base s
    t.rip = site base 29 ∧ t.regs.r10 = s.regs.r10 - s.regs.rdx := by
  simp only [afterSelect, if_pos skip]
  exact ⟨rfl, rfl⟩

theorem selectEmpty (base : Address) (s : Cpu) (skip : s.regs.r10 < s.regs.rdx) (empty : s.regs.r9 = 0) :
    let t := afterSelect base s
    t.rip = site base 29 ∧ t.regs.r10 = s.regs.r10 := by
  simp only [afterSelect, if_neg (BitVec.not_le.mpr skip), if_pos empty]
  exact ⟨rfl, rfl⟩

theorem selectPartial (base : Address) (s : Cpu) (skip : s.regs.r10 < s.regs.rdx) (nonempty : s.regs.r9 ≠ 0) :
    let t := afterSelect base s
    t.rip = site base 51 ∧ t.regs.rdx = s.regs.rdx - s.regs.r10 ∧ t.regs.rax = s.regs.rax + s.regs.r10 := by
  simp only [afterSelect, if_neg (BitVec.not_le.mpr skip), if_neg nonempty]
  exact ⟨rfl, rfl, rfl⟩

end Quic.StreamRead.X86_64
