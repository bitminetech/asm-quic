import Expected.QuicHpMaskX86_64

namespace Quic.HpMask.X86_64
open X86

def setup (s : Cpu) : Cpu :=
  ((sites .linuxX86).take 22).foldl (fun c site => step site.instr c) s

def spillMem (s : Cpu) : Mem :=
  let m := s.mem.writeSize .q (s.regs.rsp - 8) s.regs.rbx
  let m := m.writeSize .q (s.regs.rsp - 16) s.regs.rbp
  let m := m.writeSize .q (s.regs.rsp - 24) s.regs.r12
  let m := m.writeSize .q (s.regs.rsp - 32) s.regs.r13
  let m := m.writeSize .q (s.regs.rsp - 40) s.regs.r14
  m.writeSize .q (s.regs.rsp - 48) s.regs.r15

def setupMem (s : Cpu) : Mem :=
  let saved := spillMem s
  let sp := s.regs.rsp - 184
  let m := saved.writeSize .q (sp + 112) (saved.readSize .q s.regs.rsi)
  let m := m.writeSize .q (sp + 120) (saved.readSize .q (s.regs.rsi + 8))
  let m := m.writeSize .q (sp + 48) 16
  let m := m.writeSize .q (sp + 32) 40
  let m := m.writeSize .q (sp + 40) 24
  let m := m.writeSize .q (sp + 56) 0
  let m := m.writeSize .q (sp + 64) 0
  m.writeSize .q (sp + 72) 40

def checkedStatus (s : Cpu) : Cpu :=
  let test := step ⟨.bin .test .q (.reg .rax) (.reg .rax), 3⟩ s
  step ⟨.jcc .ne 18, 2⟩ test

def copyBlock (s : Cpu) : Cpu :=
  (((sites .linuxX86).drop 25).take 4).foldl (fun c site => step site.instr c) s

def commitMask (s : Cpu) : Cpu :=
  let afterBranch := checkedStatus s
  if s.regs.rax = 0#64 then copyBlock afterBranch else afterBranch

def SetupRegistersExpected : Prop :=
  ∀ (s : Cpu), s.ms = none →
    let c := setup s
    c.regs.rdi = s.regs.rdi ∧ c.regs.rsi = s.regs.rsp - 184 + 112 ∧
      c.regs.rdx = s.regs.rsp - 184 + 32 ∧ c.regs.rcx = s.regs.rsp - 184 + 72 ∧
      c.regs.rbp = s.regs.rdx ∧ c.regs.rsp = s.regs.rsp - 184 ∧
      c.rip = s.rip + 107 ∧ c.ms = none ∧ c.mem = setupMem s

def CallStepExpected : Prop :=
  ∀ (profile : Profile) (s : Cpu), s.ms = none → canonical (s.rip + 5#64 + callDisplacement profile) = true →
    step ⟨.call (.rel (callDisplacement profile)), 5⟩ s =
      (s.push .q (s.rip + 5#64)).setRip (s.rip + 5#64 + callDisplacement profile)

def StatusBranchExpected : Prop :=
  ∀ (s : Cpu), s.ms = none → canonical (s.rip + 23#64) = true →
    let t := checkedStatus s
    t.rip = (if s.regs.rax = 0#64 then s.rip + 5 else s.rip + 23#64) ∧
      t.mem = s.mem ∧ t.regs = s.regs ∧ t.ms = none

def CopyBlockExpected : Prop :=
  ∀ (s : Cpu), s.ms = none →
    let c := copyBlock s
    c.rip = s.rip + 18 ∧ c.ms = none ∧ c.regs.rax = s.regs.rax ∧ c.regs.rsp = s.regs.rsp ∧
      c.mem = ((s.mem.writeSize .q s.regs.rbp (s.mem.readSize .q (s.regs.rsp + 96))).writeSize
        .q (s.regs.rbp + 8) (s.mem.readSize .q (s.regs.rsp + 104)))

def CommitMaskExpected : Prop :=
  ∀ (s : Cpu), s.ms = none → canonical (s.rip + 23#64) = true →
    let c := commitMask s
    c.rip = s.rip + 23 ∧ c.regs.rsp = s.regs.rsp ∧ c.regs.rax = s.regs.rax ∧ c.ms = none ∧
      c.mem = if s.regs.rax = 0#64 then
        ((s.mem.writeSize .q s.regs.rbp (s.mem.readSize .q (s.regs.rsp + 96))).writeSize
          .q (s.regs.rbp + 8) (s.mem.readSize .q (s.regs.rsp + 104)))
      else s.mem

def restore (s : Cpu) : Cpu :=
  ((sites .linuxX86).drop 29).foldl (fun c site => step site.instr c) s

def RestoreExpected : Prop :=
  ∀ (s : Cpu), s.ms = none → canonical (s.mem.readSize .q (s.regs.rsp + 184#64)) = true →
    let t := restore s
    t.rip = s.mem.readSize .q (s.regs.rsp + 184#64) ∧ t.regs.rsp = s.regs.rsp + 192 ∧
      t.mem = s.mem ∧ t.ms = none ∧ t.regs.rax = s.regs.rax ∧
      t.regs.r15 = s.mem.readSize .q (s.regs.rsp + 136) ∧
      t.regs.r14 = s.mem.readSize .q (s.regs.rsp + 144) ∧
      t.regs.r13 = s.mem.readSize .q (s.regs.rsp + 152) ∧
      t.regs.r12 = s.mem.readSize .q (s.regs.rsp + 160) ∧
      t.regs.rbp = s.mem.readSize .q (s.regs.rsp + 168) ∧
      t.regs.rbx = s.mem.readSize .q (s.regs.rsp + 176)

end Quic.HpMask.X86_64
