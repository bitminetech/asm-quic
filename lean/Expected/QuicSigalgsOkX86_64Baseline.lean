import Models.QuicSigalgsOkX86_64

namespace Quic.SigalgsOk.X86_64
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
    (extent s).toNat, slice s.mem.read s.regs.rdi ((extent s).toNat)⟩

structure Loaded (os : OS) (l : Load os.profile) (s : Cpu) : Prop where
  identity : l.linkedEntry = linkedEntry os.profile ∧ ∃ caller, l.linkedCall = linkedCall os.profile caller
  callerBytes : LoadedCaller l s.mem.read
  geometry : EntryGeometry os.profile (key (os := os) l s)
  pc : s.rip = l.actualEntry
  live : s.ms = none
  image : HasImage l.actualEntry s.mem
  stackAligned : s.regs.rsp.toNat % 16 = 8
  returnWord : s.mem.readSize .q s.regs.rsp = callReturn l
  canonical : canonical (callReturn l) = true
  codeCanonical : ∀ i, i ∈ offsets → X86.canonical (address l.actualEntry i) = true
  dataCanonical : ∀ a, (region s.regs.rdi (extent s).toNat).Contains a ∨
    (region s.regs.rsi 8).Contains a ∨ (region s.regs.rdx 8).Contains a ∨
    (region s.regs.rsp 8).Contains a → X86.canonical a = true
  returnOutside : ¬ (region l.actualEntry 90).Contains (callReturn l)

def event (p : Public) (i : Nat) (r w : Option (Address × Nat) := none) : Access :=
  ⟨address p.entry offsets[i]!, width offsets[i]!, r, w⟩

def sites (p : Public) (indices : List Nat) : List Access :=
  indices.map (fun i => event p i)

def readAt (p : Public) (i off : Nat) : Access :=
  event p i (some (address p.span off, 1)) none

def store (p : Public) : List Access :=
  [event p 26 none (some (p.output, 8)), event p 27, event p 28 (some (p.stack, 8))]

def scanTrace (p : Public) (off : Nat) : List UInt8 → List Access
  | hi :: lo :: rest =>
    event p 15 :: readAt p 16 off :: readAt p 17 (off + 1) ::
      sites p [18, 19] ++
      (if hi == 4 then sites p [20, 21] else []) ++
      (if hi == 4 && lo == 3 then event p 25 :: store p
       else sites p [22, 23] ++
        if rest.isEmpty then event p 24 :: store p else scanTrace p (off + 2) rest)
  | _ => store p

def trace (p : Public) : List Access :=
  event p 0 (some (p.countPointer, 8)) none :: sites p [1, 2, 3] ++
  if p.extent < 4 then store p else
    sites p [4, 5] ++ if 65535 < p.extent then store p else
      sites p [6, 7] ++ if p.extent % 2 ≠ 0 then store p else
        readAt p 8 0 :: readAt p 9 1 :: sites p [10, 11, 12, 13, 14] ++
          match p.bytes with
          | hi :: lo :: rest =>
            if uint16 hi lo = rest.length then scanTrace p 2 rest else store p
          | _ => store p

def Frame (s t : Cpu) : Prop :=
  (∀ r : GPR, r ≠ .rax → r ≠ .rdi → r ≠ .rcx → r ≠ .rsi → r ≠ .r8 → r ≠ .rsp →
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
  bound := fun n => 28 + 9 * (n / 2)
  ordinary := ordinary

def LinuxExpected : Prop := Quic.Baseline.Equal (requirements (registered .linux))
def WindowsExpected : Prop := Quic.Baseline.Equal (requirements (registered .windows))
def MacosExpected : Prop := Quic.Baseline.Equal (requirements (registered .macos))

end Quic.SigalgsOk.X86_64
