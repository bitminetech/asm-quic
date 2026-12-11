import Expected.QuicPersistentCongestionARM64Execution
import Expected.QuicPersistentCongestionRISCV64Execution
import Expected.QuicPersistentCongestionX86_64
import Expected.QuicPut24Contract

namespace Quic.PersistentCongestion.Linked

open scoped Classical

open Quic.CCLost (Apart connectionSize relativeAddress)
open Quic.Put24.Contract (Profile Load)

structure Site where
  distance : Nat
  setup : List UInt8
  call : List UInt8
  continuation : List UInt8

def linkedEntry : Profile → Word
  | .linuxX86 => 0x2415f0
  | .windowsX86 => 0x14001cff0
  | .macosX86 => 0x100012d00
  | .linuxArm => 0x251ac0
  | .windowsArm => 0x14001b790
  | .macosArm => 0x1000128a0
  | .linuxRV => 0x562d0

def incoming : Profile → Site
  | .linuxX86 | .windowsX86 | .macosX86 =>
    ⟨1303, [0xe8,0xa7,0,0,0, 0x48,0x83,0x7c,0x24,0x60,0, 0x74,0x0d,
      0x48,0x89,0xdf, 0x48,0x8d,0x74,0x24,0x60], [0xe8,0x12,0x05,0,0], [0x31,0xc0]⟩
  | .linuxArm | .windowsArm | .macosArm =>
    ⟨1376, [0x35,0,0,0x94, 0xe9,0x53,0x40,0xf9, 0x89,0,0,0xb4,
      0xe0,0x03,0x13,0xaa, 0xe1,0x83,0x02,0x91], [0x58,0x01,0x00,0x94], [0,0,0x80,0xd2]⟩
  | .linuxRV =>
    ⟨1108, [0xef,0x00,0x20,0x0c, 0xca,0x72, 0x63,0x86,0x02,0,
      0x26,0x85, 0x0c,0x19], [0xef,0x00,0x40,0x45], [0x01,0x45]⟩

def returnPC {p : Profile} (l : Load p) : Word :=
  relativeAddress l.actualCall (incoming p).call.length

def littleEndian (bytes : List UInt8) : Nat :=
  bytes.foldr (fun b n => b.toNat + 256*n) 0

/-- Signed call displacement, with x86 relative to the following instruction
and BL/JAL relative to the call instruction itself. -/
def callDisplacement (p : Profile) : Word :=
  let bytes := (incoming p).call
  let raw := littleEndian bytes
  match p with
  | .linuxX86 | .windowsX86 | .macosX86 =>
      (BitVec.ofNat 32 (littleEndian (bytes.drop 1))).signExtend 64 + BitVec.ofNat 64 bytes.length
  | .linuxArm | .windowsArm | .macosArm =>
      (BitVec.ofNat 28 (4*(raw % 2^26))).signExtend 64
  | .linuxRV =>
      (BitVec.ofNat 21 (raw / 2^31 * 2^20 + (raw / 2^12 % 256)*2^12 +
        (raw / 2^20 % 2)*2^11 + (raw / 2^21 % 1024)*2)).signExtend 64

def CallerImage {p : Profile} (l : Load p) (byte : Word → BitVec 8) (conn : Word) : Prop :=
  let site := incoming p
  let first := l.actualCall - BitVec.ofNat 64 site.setup.length
  let text := site.setup ++ site.call ++ site.continuation
  l.linkedEntry = linkedEntry p ∧ l.linkedCall = linkedEntry p - BitVec.ofNat 64 site.distance ∧
  l.displacement = BitVec.ofNat 64 site.distance ∧
  (Quic.Baseline.Region.mk first text.length).Valid ∧ Apart conn connectionSize first text.length ∧
  ∀ i (h : i < text.length), byte (relativeAddress first i) = text[i].toBitVec

def CallTargetExpected : Prop :=
  ∀ p (l : Load p), l.displacement = BitVec.ofNat 64 (incoming p).distance →
    l.actualCall + callDisplacement p = l.actualEntry

/-- The machine reads the submitted history summary. The producer owns the
invariant tying the summary and supplied history to the loss batch. -/
def ExactSummary (st : RecoveryState) (history : List Packet) (summary : Word) : Prop :=
  summary.toNat = maximumSpan st.firstRTT history

def X86Expected (p : Profile) : Prop :=
  ∀ (l : Load p) (s : X86.Cpu) (history : List Packet),
    X86_64.Entry l.actualEntry s →
    CallerImage l s.mem.read (X86_64.conn s) →
    s.mem.readSize .q s.regs.rsp = returnPC l →
    ExactSummary (X86_64.before s) history (s.mem.readSize .q (X86_64.spanPtr s)) →
    l.actualCall + callDisplacement p = l.actualEntry ∧
    ∃ t trace, X86_64.Fetched l.actualEntry s trace t ∧ X86_64.NormalReturn s t ∧
      t.rip = returnPC l ∧ trace.length ≤ 25 ∧
      t.mem = if (X86_64.before s).establishes history then
        ((s.mem.writeSize .q (X86_64.conn s + 0x8b8) 2400).writeSize .q
          (X86_64.conn s + 0x8c8) 0).writeSize .q (X86_64.conn s + 0x8d8) (X86_64.before s).latestRTT
      else s.mem

def ARMExpected (p : Profile) : Prop :=
  ∀ (l : Load p) (s : Arm64.State) (history : List Packet),
    ARM64.Entry l.actualEntry s →
    CallerImage l s.mem.read8 (ARM64.conn s) →
    s.readReg64 (.gpr 30) = returnPC l →
    ExactSummary (ARM64.before s) history (s.mem.read64 (ARM64.spanPtr s)) →
    l.actualCall + callDisplacement p = l.actualEntry ∧
    ∃ t trace, ARM64.Fetched (ARM64.program l.actualEntry) s trace t ∧ ARM64.NormalReturn s t ∧
      t.pc = returnPC l ∧ trace.length ≤ 27 ∧
      t.mem = if (ARM64.before s).establishes history then
        ((s.mem.write64 (ARM64.conn s + 0x8b8) 2400).write64
          (ARM64.conn s + 0x8c8) 0).write64 (ARM64.conn s + 0x8d8) (ARM64.before s).latestRTT
      else s.mem

open Quic.RISCV64.WordRAM Quic.RISCV64.LinuxRAM in
def LinuxRVExpected : Prop :=
  ∀ (l : Load .linuxRV) (e : RISCV64.Entry) (history : List Packet),
    e.base = l.actualEntry →
    CallerImage l (fun a => mappedBytes e.map a 1 |>.truncate 8) e.conn →
    e.target = returnPC l →
    ExactSummary (RISCV64.before e) history (RISCV64.spanValue e) →
    l.actualCall + callDisplacement .linuxRV = l.actualEntry ∧
    ∃ t trace, RISCV64.Fetched e.base e.initial trace t ∧ RISCV64.NormalReturn e t ∧
      t.regs.get? .PC = some (returnPC l) ∧ trace.length ≤ 39 ∧
      t.mem = if (RISCV64.before e).establishes history then
        (patchWord (patchWord (patchWord e.initial (e.physical 0x8b8) 2400)
          (e.physical 0x8c8) 0) (e.physical 0x8d8) (RISCV64.before e).latestRTT).mem
      else e.initial.mem

end Quic.PersistentCongestion.Linked
