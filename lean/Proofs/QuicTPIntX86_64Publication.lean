import Expected.QuicTPIntX86_64Publication
import Proofs.QuicTPIntX86_64Bridge
import Proofs.QuicTPIntX86_64Prefix
import Expected.QuicTPIntX86_64PublicationTrace

namespace Quic.TPInt.X86_64

open X86

set_option maxRecDepth 12000
set_option maxHeartbeats 5000000
set_option linter.unusedSimpArgs false

private theorem advance (base : Val) (i j : Nat) :
    address base i + BitVec.ofNat 64 j = address base (i+j) := by
  simp [address, BitVec.ofNat_add, BitVec.add_assoc]

private theorem publication_setup_runs :
  ∀ (base : Val) (s : Cpu), s.rip = address base 286 → s.ms = none →
    memoryImage base s.mem = bytes → apart base 318 s.regs.r15 8 →
    (Fetched base s (publicationPCs base)
      {s with
        mem := s.mem.writeSize .q s.regs.r15 s.regs.rdx
        regs := {s.regs with rdi := s.regs.r15+8, rcx := s.regs.rdx}
        rip := address base 296} ∧
    AddressFetched base s (publicationEvents base s.regs.r15)
      {s with
        mem := s.mem.writeSize .q s.regs.r15 s.regs.rdx
        regs := {s.regs with rdi := s.regs.r15+8, rcx := s.regs.rdx}
        rip := address base 296}) := by
  intro base s pc live image apart
  let a := {s with mem := s.mem.writeSize .q s.regs.r15 s.regs.rdx, rip := address base 289}
  let b := {a with regs := {a.regs with rdi := s.regs.r15+8}, rip := address base 293}
  let t := {b with regs := {b.regs with rcx := s.regs.rdx}, rip := address base 296}
  have mask (v : Val) : v &&& Size.mask .q = v := BitVec.and_allOnes
  have ex0 : step ⟨.mov .q (.mem {base := some .r15}) (.reg .rdx), 3⟩ s = a := by
    have k : s.rip+3#64 = address base 289 := pc ▸ advance base 286 3
    simp [step, Cpu.stopped, live, Op.lockIllegal, wellFormed2, Operand.isMem, Cpu.readOperand,
      Cpu.writeOperand, Cpu.getReg, Cpu.writeMem, Cpu.setRip, Ea.addr, Ea.offset, Regs.get,
      Value.trunc, mask, a, k]
  have ex1 : step ⟨.lea .q .rdi {base := some .r15, disp := 8}, 4⟩ a = b := by
    have k : a.rip+4#64 = address base 293 := advance base 289 4
    simp [step, Cpu.stopped, live, Ea.offset, Cpu.setReg, Cpu.setRip, Regs.get, Regs.set,
      Value.writeView, a, b, k]
  have ex2 : step ⟨.mov .q (.reg .rcx) (.reg .rdx), 3⟩ b = t := by
    rw [moveRegQ b _ _ live]
    have k : b.rip+3#64 = address base 296 := advance base 293 3
    rw [k]
    rfl
  have mapped : memoryImage base a.mem = bytes := by
    rw [← image]
    unfold memoryImage
    apply List.map_congr_left
    intro i hi
    apply congrArg UInt8.ofBitVec
    exact writeOutside _ _ _ _ 8 (apart i (List.mem_range.mp hi))
  have run := observed_next base s a t _ 286 live pc image (by decide) (by decide +kernel) ex0 <|
    observed_next base a b t _ 289 live rfl mapped (by decide) (by decide +kernel) ex1 <|
    observed_next base b t t _ 293 live rfl mapped (by decide) (by decide +kernel) ex2 ⟨.done t,.done t⟩
  exact ⟨run.1,by simpa [publicationEvents,observeWrapper,Ea.addr,Ea.offset,Regs.get,pc,a,b] using run.2⟩

theorem publication_setup_equal : PublicationSetupExpected :=
  fun base s pc live image apart => (publication_setup_runs base s pc live image apart).1

private theorem publication_finish_runs :
  ∀ (base : Val) (s : Cpu), s.rip = address base 298 → s.ms = none →
    memoryImage base s.mem = bytes →
    ∃ t, Fetched base s [address base 298, address base 301] t ∧ AddressFetched base s (suffixEvents base) t ∧
      t.rip = address base 303 ∧ t.ms = none ∧ t.flags.df = s.flags.df ∧ t.mem = s.mem ∧
      t.regs = {s.regs with rax := 0} := by
  intro base s pc live image
  let a := {s with regs := {s.regs with rax := s.regs.rdi}, rip := address base 301}
  let t := {(a.undefBit.2.setFlags (Flags.logic .d 0 a.undefBit.1 a.flags)) with
    regs := {a.regs with rax := 0}
    rip := address base 303}
  have ex0 : step ⟨.mov .q (.reg .rax) (.reg .rdi), 3⟩ s = a := by
    rw [moveRegQ s _ _ live,pc,advance]
    rfl
  have ex1 : step ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩ a = t := by
    have k : a.rip+2#64 = address base 303 := advance base 301 2
    simp [step, Cpu.stopped, live, Op.lockIllegal, wellFormed2, Operand.isMem, Cpu.readOperand,
      Cpu.writeOperand, Cpu.getReg, Cpu.setReg, Cpu.setRip, Cpu.setFlags, Regs.get, Regs.set,
      Value.trunc, Value.writeView, k, a, t]
  have run := observed_next base s a t _ 298 live pc image (by decide) (by decide +kernel) ex0 <|
    observed_next base a t t _ 301 live rfl image (by decide) (by decide +kernel) ex1 ⟨.done t,.done t⟩
  exact ⟨t,run.1,by simpa [suffixEvents,observeWrapper,pc,a] using run.2,rfl,live,rfl,rfl,rfl⟩

theorem publication_finish_equal : PublicationFinishExpected := by
  intro base s pc live image
  obtain ⟨t,run,_,facts⟩ := publication_finish_runs base s pc live image
  exact ⟨t,run,facts⟩

theorem publication_trace_equal : PublicationTraceExpected := by
  constructor
  · intro base s pc live image apart
    exact (publication_setup_runs base s pc live image apart).2
  · intro base s pc live image
    obtain ⟨t,run,events,_⟩ := publication_finish_runs base s pc live image
    exact ⟨t,run,events⟩

end Quic.TPInt.X86_64
