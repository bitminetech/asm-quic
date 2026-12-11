import Expected.QuicConnNewHistoryX86

namespace Quic.ConnNew.X86_64

open X86

def descriptorOffsets : List Nat := [0, 4, 11, 14, 21, 29]

def memoryImage (entry : Val) (memory : Mem) : List UInt8 :=
  (List.range descriptorImage.length).map fun i =>
    UInt8.ofBitVec (memory.read (entry + BitVec.ofNat 64 i))

def fetch (entry : Val) (s : Cpu) : Option Instr :=
  decodeDescriptor ((memoryImage entry s.mem).drop ((s.rip - entry).toNat))

inductive DescriptorSteps (entry : Val) : Nat → Cpu → Cpu → Prop where
  | done (s : Cpu) : DescriptorSteps entry 0 s s
  | next {n : Nat} {s t u : Cpu} {i : Instr}
      (running : s.ms = none) (decoded : fetch entry s = some i)
      (effect : step i s = t) (tail : DescriptorSteps entry n t u) :
      DescriptorSteps entry (n + 1) s u

def FetchedExpected : Prop :=
  ∀ entry (s : Cpu), s.rip = entry → s.ms = none →
    memoryImage entry s.mem = descriptorImage →
    (∀ i j : Nat, i < descriptorImage.length → j < 24 →
       entry + BitVec.ofNat 64 i ≠ descriptorAddress s + BitVec.ofNat 64 j) →
    ∃ t, DescriptorSteps entry 6 s t ∧
      t.mem = ((s.mem.writeSize .q (descriptorAddress s) 0).writeSize .q
        (descriptorAddress s + 8) 0).writeSize .q (descriptorAddress s + 16) 0 ∧
      t.regs = { s.regs with rax := descriptorAddress s } ∧
      t.rip = entry + 37 ∧ t.ms = none

end Quic.ConnNew.X86_64
