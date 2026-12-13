import Models.QuicDerDigitsX86_64

namespace Quic.DerDigits.X86_64
open X86
open Quic.Baseline (Address)
open Quic.Put24.Contract (Load Profile)

inductive OS where | linux | windows | macos

def OS.profile : OS → Profile
  | .linux => .linuxX86
  | .windows => .windowsX86
  | .macos => .macosX86

def extent (s : Cpu) : BitVec 64 := s.mem.readSize .q s.regs.rsi

def key {os : OS} (l : Load os.profile) (s : Cpu) : Public :=
  ⟨l.actualEntry, s.regs.rdi, s.regs.rsi, s.regs.rdx, s.regs.rsp, callReturn l,
    slice s.mem.read s.regs.rdi (extent s).toNat⟩

structure Loaded (os : OS) (l : Load os.profile) (s : Cpu) : Prop where
  identity : l.linkedEntry = linkedEntry os.profile
  callSite : l.linkedCall ∈ linkedCalls os.profile
  geometry : EntryGeometry os.profile (key (os := os) l s)
  spanBorrow : SpanBorrow (key (os := os) l s) (fun a => X86.canonical a = true)
  pc : s.rip = l.actualEntry
  live : s.ms = none
  image : HasImage l.actualEntry s.mem
  stackAligned : s.regs.rsp.toNat % 16 = 8
  returnWord : s.mem.readSize .q s.regs.rsp = callReturn l
  canonical : canonical (callReturn l) = true
  codeCanonical : ∀ i, i ∈ offsets → X86.canonical (address l.actualEntry i) = true
  returnOutside : ¬ (region l.actualEntry 54).Contains (callReturn l)

def bodyTrace (base p : Address) : List Access :=
  sites base [5, 8] ++ readAt base 10 p 1 :: sites base [13, 17, 21]

def loopTrace (base p : Address) : List UInt8 → List Access
  | [] => sites base [5, 8]
  | b :: bs =>
    bodyTrace base p ++
      if 48 ≤ b.toNat ∧ b.toNat ≤ 57 then
        sites base [23, 27, 31, 35, 39] ++ loopTrace base (p + 1) bs
      else sites base [41]

def trace (p : Public) : List Access :=
  [readAt p.entry 0 p.countPointer 8, event p.entry 3] ++
    loopTrace p.entry p.span p.bytes ++
    [writeAt p.entry 48 p.output 8, event p.entry 51, readAt p.entry 53 p.stack 8]

def Frame (s t : Cpu) : Prop :=
  (∀ r : GPR, r ≠ .rax → r ≠ .rcx → r ≠ .rsi → r ≠ .rdi → r ≠ .rsp →
    t.regs.get r = s.regs.get r) ∧ t.flags.df = s.flags.df ∧ t.oracle.bits = s.oracle.bits ∧
  { t with regs := s.regs, rip := s.rip, flags := s.flags, mem := s.mem, oracle := s.oracle } = s

def registered (os : OS) : Model os.profile where
  State := Cpu
  image := image
  entry := Loaded os
  key := fun l => key (os := os) l
  run := fun l s events t => Executes l.actualEntry events s t ∧ t.rip = callReturn l ∧
    (∀ e ∈ events, e.pc ≠ callReturn l)
  trace := trace
  before := fun s => s.mem.read
  word := fun s => s.mem.readSize .q
  status := fun s => s.regs.rax
  abi := fun l s t => t.rip = callReturn l ∧ t.ms = none ∧ t.regs.rsp = s.regs.rsp + 8 ∧ Frame s t
  permissions := fun _ _ => True
  bound := fun n => 11*n + 7
  ordinary := ordinary

def LinuxExpected : Prop := Quic.Baseline.Equal (requirements (registered .linux))
def WindowsExpected : Prop := Quic.Baseline.Equal (requirements (registered .windows))
def MacosExpected : Prop := Quic.Baseline.Equal (requirements (registered .macos))

end Quic.DerDigits.X86_64
