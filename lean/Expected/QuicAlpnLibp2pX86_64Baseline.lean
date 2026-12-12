import Models.QuicAlpnLibp2pX86_64

namespace Quic.AlpnLibp2p.X86_64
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
  returnOutside : ¬ (region l.actualEntry 144).Contains (callReturn l)

def event (p : Public) (i : Nat) (r w : Option (Address × Nat) := none) : Access :=
  ⟨site p.entry i, (opAt i).len, r, w⟩

def sites (p : Public) (indices : List Nat) : List Access :=
  indices.map (fun i => event p i)

def readAt (p : Public) (i off : Nat) : Access :=
  event p i (some (address p.span off, 1)) none

def store (p : Public) : List Access :=
  [event p 47 none (some (p.output, 8)), event p 48, event p 49 (some (p.stack, 8))]

def reject (p : Public) : List Access := event p 46 :: store p

def compareName (p : Public) (off index : Nat) : List UInt8 → List UInt8 → List Access
  | b :: bs, expected :: name =>
    readAt p (23 + 3 * index) (off + index) ::
      sites p [24 + 3 * index, 25 + 3 * index] ++
      if b == expected then compareName p off (index + 1) bs name else []
  | [], [] => [event p 41]
  | _, _ => []

def scanTrace (p : Public) : Nat → Nat → List UInt8 → List Access
  | fuel + 1, off, size :: rest =>
    readAt p 14 off :: event p 15 :: event p 16 ::
    if size == 0 then reject p else
      sites p [17, 18, 19, 20] ++
      if rest.length < size.toNat then reject p else
        sites p [21, 22] ++
        (if size == 6 then compareName p (off+1) 0 (rest.take 6) protocol else []) ++
        sites p [42, 43, 44] ++
        if size.toNat = rest.length then event p 45 :: store p
        else scanTrace p fuel (off + 1 + size.toNat) (rest.drop size.toNat)
  | _, _, _ => reject p

def trace (p : Public) : List Access :=
  event p 0 (some (p.countPointer, 8)) none :: sites p [1, 2, 3] ++
  if p.extent < 4 then reject p else
    sites p [4, 5] ++ if 65535 < p.extent then reject p else
      readAt p 6 0 :: readAt p 7 1 :: sites p [8, 9, 10, 11, 12] ++
        match p.bytes with
        | hi :: lo :: rest =>
          if uint16 hi lo = rest.length then event p 13 :: scanTrace p rest.length 2 rest
          else reject p
        | _ => reject p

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
  bound := fun n => 25 + 31 * (n / 2)
  ordinary := ordinary

def LinuxExpected : Prop := Quic.Baseline.Equal (requirements (registered .linux))
def WindowsExpected : Prop := Quic.Baseline.Equal (requirements (registered .windows))
def MacosExpected : Prop := Quic.Baseline.Equal (requirements (registered .macos))

end Quic.AlpnLibp2p.X86_64
