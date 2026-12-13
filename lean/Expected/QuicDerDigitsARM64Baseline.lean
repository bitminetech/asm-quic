import Models.QuicDerDigitsARM64

namespace Quic.DerDigits.ARM64
open Arm64
open Quic.Baseline (Address Region)
open Quic.Put24.Contract (Load Profile)

inductive OS where | linux | windows | macos

def OS.profile : OS → Profile
  | .linux => .linuxArm
  | .windows => .windowsArm
  | .macos => .macosArm

def input (s : State) := s.readReg64 .x0
def count (s : State) := s.readReg64 .x1
def output (s : State) := s.readReg64 .x2
def accum (s : State) := s.readReg64 .x3

def key {os : OS} (l : Load os.profile) (s : State) : Public :=
  ⟨l.actualEntry, input s, count s, output s, s.sp, callReturn l,
    slice s.mem.read8 (input s) (s.mem.read64 (count s)).toNat⟩

structure Loaded (os : OS) (l : Load os.profile) (s : State) : Prop where
  identity : l.linkedEntry = linkedEntry os.profile
  callSite : l.linkedCall ∈ linkedCalls os.profile
  geometry : EntryGeometry os.profile (key (os := os) l s)
  pc : s.pc = l.actualEntry
  live : s.status = .Running
  image : HasImage l.actualEntry s.mem
  countReadable : s.mem.canRead (count s) 8 = true
  spanBorrow : SpanBorrow (key (os := os) l s) (fun a => s.mem.canRead a 1 = true)
  outputWritable : s.mem.canWrite (output s) 8 = true
  stackAligned : s.sp.toNat % 16 = 0
  link : s.readReg64 .lr = callReturn l
  returnAligned : (callReturn l).toNat % 4 = 0
  returnExecutable : s.mem.canExec (callReturn l) 4 = true
  returnOutside : ¬ (region l.actualEntry 60).Contains (callReturn l)

def bodyTrace (base p : Address) : List Access :=
  event base 8 :: readAt base 12 p 1 :: sites base [16, 20, 24]

def loopTrace (base p : Address) : List UInt8 → List Access
  | [] => sites base [8]
  | b :: bs =>
    bodyTrace base p ++
      if 48 ≤ b.toNat ∧ b.toNat ≤ 57 then
        sites base [28, 32, 36, 40] ++ loopTrace base (p + 1) bs
      else sites base [44]

def trace (p : Public) : List Access :=
  [readAt p.entry 0 p.countPointer 8, event p.entry 4] ++
    loopTrace p.entry p.span p.bytes ++
    [writeAt p.entry 48 p.output 8, event p.entry 52, event p.entry 56]

def ordinary (base : Address) : List Address := (List.range 15).map (site base)

def Frame (s t : State) : Prop :=
  (∀ i : BitVec 5, i ≠ 0#5 → i ≠ 1#5 → i ≠ 3#5 → i ≠ 4#5 → t.regs.read i = s.regs.read i) ∧
  { t with regs := s.regs, pc := s.pc, pstate := s.pstate, mem := s.mem } = s

def registered (os : OS) : Model os.profile where
  State := State
  image := image
  entry := Loaded os
  key := fun l => key (os := os) l
  run := fun l s events t => Executes l.actualEntry events s t ∧ t.pc = callReturn l ∧
    (∀ e ∈ events, e.pc ≠ callReturn l)
  trace := trace
  before := fun s => s.mem.read8
  word := fun s => s.mem.read64
  status := input
  abi := fun l s t => t.pc = callReturn l ∧ t.status = .Running ∧ Frame s t
  permissions := fun s t => ∀ a, t.mem.perm a = s.mem.perm a
  bound := fun n => 9*n + 6
  ordinary := ordinary

def LinuxExpected : Prop := Quic.Baseline.Equal (requirements (registered .linux))
def WindowsExpected : Prop := Quic.Baseline.Equal (requirements (registered .windows))
def MacosExpected : Prop := Quic.Baseline.Equal (requirements (registered .macos))

end Quic.DerDigits.ARM64
