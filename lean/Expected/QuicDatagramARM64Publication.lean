import Arm64.Trusted.ISA.Semantics

namespace Quic.Datagram.ARM64

open Arm64

abbrev Word := BitVec 64

def reg (s : State) (n : BitVec 5) : Word := s.readReg64 (.gpr n)

/-- Decode the finalized packet's flags and encode the history info word
for packet spaces 0, 1, and 2. An absent SRF_ELICIT positively marks the
history entry as non-eliciting. -/
def historyInfo (space flags : Word) : Word :=
  space ||| (if flags &&& 2 = 0 then 8 else 0)

def Classifies (p : Program) (base : Word) (s : State) (flags : Word) : Prop :=
  ∃ loaded masked inverted ready,
    Step p s loaded ∧ Step p loaded masked ∧ Step p masked inverted ∧
    Step p inverted ready ∧ reg ready 14 = historyInfo (reg s 14) flags ∧
    ready.mem = s.mem ∧ ready.pc = base + 16 ∧ ready.status = .Running

/-- At the publication cutpoint the four memory writes implement the
24-byte entry format, with the updated count published last. x9 and x10
are the prepared descriptor and next entry pointers respectively. -/
def pairMemory (s : State) : Memory :=
  (s.mem.write64 (reg s 10) (reg s 12)).write64 (reg s 10 + 8) (reg s 13)

def entryMemory (s : State) : Memory :=
  (pairMemory s).write64 (reg s 10 + 16) (reg s 14)

def publishedMemory (s : State) : Memory :=
  (entryMemory s).write64 (reg s 9 + 16) (reg s 11 + 1)

structure Writable (s : State) : Prop where
  first : s.mem.canWrite (reg s 10) 8 = true
  second : s.mem.canWrite (reg s 10 + 8) 8 = true
  info : (pairMemory s).canWrite (reg s 10 + 16) 8 = true
  count : (entryMemory s).canWrite (reg s 9 + 16) 8 = true

def Publishes (p : Program) (base : Word) (s : State) : Prop :=
  ∃ pair info added done,
    Step p s pair ∧ Step p pair info ∧ Step p info added ∧ Step p added done ∧
    pair.mem = pairMemory s ∧ info.mem = entryMemory s ∧
    added.mem = entryMemory s ∧ done.mem = publishedMemory s ∧
    done.pc = base + 16 ∧ done.status = .Running

end Quic.Datagram.ARM64
