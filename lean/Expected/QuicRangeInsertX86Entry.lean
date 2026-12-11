import Expected.QuicRangeInsertX86Iteration

namespace Quic.RangeInsert.X86_64
open X86

def count (s : Cpu) : Val := s.mem.readSize .q (s.regs.rdi + 72)
def index (s : Cpu) : Val := s.mem.readSize .q s.regs.rsi
def packet (s : Cpu) : Val := s.mem.readSize .q s.regs.rdx
def returnAddress (s : Cpu) : Val := s.mem.readSize .q s.regs.rsp

def accepted (s : Cpu) : Prop :=
  (count s).toNat ≤ 12 ∧ (index s).toNat ≤ (count s).toNat

def insertionCursor (s : Cpu) : Val :=
  if (count s).toNat = 12 then count s - 1 else count s

def preloadTrace (base : Val) (s : Cpu) : List Event :=
  [event base 0 (some (.read (s.regs.rdi + 72))),
   event base 4 (some (.read s.regs.rsi)), event base 7, event base 11]

def rejectTrace (base stack : Val) : List Event :=
  [event base 100, event base 105 (some (.read stack))]

def discardTrace (base stack : Val) : List Event :=
  [event base 97, event base 99 (some (.read stack))]

def entryTrace (base : Val) (s : Cpu) : List Event :=
  preloadTrace base s ++
    if 12 < (count s).toNat then rejectTrace base s.regs.rsp
    else [event base 13, event base 16] ++
      if (count s).toNat < (index s).toNat then rejectTrace base s.regs.rsp
      else [event base 18, event base 22] ++
        if (index s).toNat = 12 then discardTrace base s.regs.rsp
        else [event base 24, event base 28] ++
          (if (count s).toNat = 12 then [event base 30] else []) ++
          [event base 33 (some (.read s.regs.rdx)), event base 36]

def EntryExpected : Prop :=
  ∀ base s, HasImage base s.mem → s.ms = none → s.rip = base →
    canonical (addr base 100) = true → canonical (addr base 97) = true →
    canonical (addr base 33) = true → canonical (returnAddress s) = true →
    ∃ t, Traced base (entryTrace base s) s t ∧ t.mem = s.mem ∧ t.ms = none ∧
      (∀ r : GPR, r ≠ .rax → r ≠ .rsp → r ≠ .rsi → r ≠ .rdx → r ≠ .r8 → r ≠ .r9 →
        t.regs.get r = s.regs.get r) ∧
      (accepted s ∧ (index s).toNat < 12 →
        t.rip = addr base 39 ∧ t.regs.rdi = s.regs.rdi ∧ t.regs.rsp = s.regs.rsp ∧
        t.regs.rsi = index s ∧ t.regs.rdx = packet s ∧
        t.regs.r8 = insertionCursor s ∧ t.regs.r9 = insertionCursor s) ∧
      (accepted s ∧ (index s).toNat = 12 →
        t.rip = returnAddress s ∧ t.regs.rsp = s.regs.rsp + 8 ∧ t.regs.rax = 0) ∧
      (¬ accepted s →
        t.rip = returnAddress s ∧ t.regs.rsp = s.regs.rsp + 8 ∧ t.regs.rax = 2)

end Quic.RangeInsert.X86_64
