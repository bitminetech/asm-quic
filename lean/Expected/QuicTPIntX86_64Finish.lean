import Expected.QuicTPIntX86_64CopyTrace
import Expected.QuicTPIntX86_64Capacity
import Expected.QuicTPIntX86_64Publication

namespace Quic.TPInt.X86_64

open X86

def capacityEvents (base : Val) : List Observation :=
  (capacityPCs base).map Quic.Vput.X86_64.Observation.fetch

def publicationEvents (base dst : Val) : List Observation :=
  [.fetch (address base 286), .write dst 8, .fetch (address base 289), .fetch (address base 293)]

def suffixEvents (base : Val) : List Observation :=
  [.fetch (address base 298), .fetch (address base 301)]

def FinishObserved (base : Val) (s t : Cpu) (n : Nat) : Prop :=
  ∃ gate, AddressFetched base s (capacityEvents base) gate ∧
    if s.regs.r14.toNat < n then t = gate
    else ∃ a b, AddressFetched base gate (publicationEvents base s.regs.r15) a ∧
      AddressFetched base a (copyEvents (address base 296) (s.regs.rsp+32) (s.regs.r15+8) n) b ∧
      AddressFetched base b (suffixEvents base) t

structure FinishRun (base : Val) (s t : Cpu) (n : Nat) : Prop where
  addresses : FinishObserved base s t n
  steps : ∃ gate : Cpu, Fetched base s (capacityPCs base) gate ∧
    if s.regs.r14.toNat < n then t = gate
    else ∃ start copied : Cpu,
      Fetched base gate (publicationPCs base) start ∧
      Fetched base start (List.replicate (n+1) (address base 296)) copied ∧
      Fetched base copied [address base 298,address base 301] t

def FinishExpected : Prop :=
  ∀ (base : Val) (s : Cpu) (wire : List UInt8),
    s.rip = address base 262 → s.ms = none → s.flags.df = false →
    memoryImage base s.mem = bytes →
    canonical (address base 303) = true →
    wire.length ≤ 24 →
    s.regs.rdi = address (s.regs.rsp+32) wire.length →
    apart base 318 s.regs.r15 32 →
    apart (s.regs.rsp+32) wire.length s.regs.r15 32 →
    (∀ i (h : i < wire.length), s.mem.read (address (s.regs.rsp+32) i) = wire[i].toBitVec) →
    ∃ t, FinishRun base s t wire.length ∧
      t.rip = address base 303 ∧ t.ms = none ∧ t.flags.df = false ∧
      memoryImage base t.mem = bytes ∧ t.regs.rsp = s.regs.rsp ∧
      (if s.regs.r14.toNat < wire.length then t.regs.rax = 1 ∧ t.mem = s.mem
       else t.regs.rax = 0 ∧ t.mem.readSize .q s.regs.r15 = BitVec.ofNat 64 wire.length ∧
         (∀ i (h : i < wire.length), t.mem.read (address (s.regs.r15+8) i) = wire[i].toBitVec) ∧
         ∀ a, (∀ j < 8+wire.length, a ≠ address s.regs.r15 j) → t.mem.read a = s.mem.read a)

end Quic.TPInt.X86_64
