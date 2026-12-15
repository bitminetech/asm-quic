import Expected.QuicV2ARM64Plan

namespace Quic.V2.ARM64
open Arm64 hiding TraceEvent
open Quic.Put24.Contract (Load)
open Quic.Vget (TraceEvent Apart AlignedExtent relativeAddress wireBytes)
open Quic.Vget.ARM64 (OS Fetched Entry expectedTrace)
open Registered (Public Lease Owned publicKey)

def advance (s : State) : Option State := do
  let i ← (Program.ofWords 0 [] [] noSyscalls).fetchMem s.mem s.pc
  return (Program.ofWords 0 [] [] noSyscalls).evalInst i s

def Away (b r : Word) := 228 ≤ (r-b).toNat ∧ 88 ≤ (r-(b-57008)).toNat

inductive Route (b : Word) : State → List TraceEvent → List Word → State → Prop where
  | body {s t es} : FetchedReturn (program b) s es t → Route b s es [] t
  | scalar {s t es} : Fetched (program b) s es t → Route b s es [] t
  | invoke {q t} : Entry (b-57008) q →
      Fetched (Quic.Vget.ARM64.program (b-57008)) q (expectedTrace (b-57008) q) t →
      t.pc = q.readReg64 .lr →
      Route b q (expectedTrace (b-57008) q) [q.readReg64 .lr] t
  | append {s t u xs ys a c} : Route b s xs a t → Route b t ys c u →
      Route b s (xs ++ ys) (a ++ c) u

def originalKey {os : OS} (l : Load os.profile) (s : State) :=
  publicKey l s.sp (entryWire s) (entryCount s) (entryOut s) (wireExtent s) s.mem.read8

structure Call (os : OS) where
  l : Load os.profile
  s : State
  lease : Lease
  owned : Owned os.profile (originalKey l s) lease
  linked : Linked.loaded l s.mem.read8 lease.executable
    (Registered.frame os.profile (originalKey l s)) ⟨entryOut s,24⟩ imageBytes Quic.Vget.ARM64.imageBytes
  entry : FirstShortEntry l.actualEntry s
  lr : s.readReg64 .lr = Linked.resume l
  away : Away l.actualEntry (Linked.resume l)
  alignedLink : (l.actualEntry + 144).toNat % 4 = 0
  frameBody : Apart l.actualEntry (4 * words.length) (frameBase s) 144
  outBody : Apart l.actualEntry (4 * words.length) (entryOut s) 24
  wireRead : ∀ i < min 16 (wireExtent s).toNat, s.mem.canRead (relativeAddress (entryWire s) i) 1 = true
  read : ∀ off ∈ [104,112,120,128], s.mem.canRead (frameBase s + off) 8 = true
  write : ∀ off ∈ [104,112,120,128], s.mem.canWrite (frameBase s + off) 8 = true
  copyRead : ∀ i < 8, s.mem.canRead (relativeAddress (frameBase s + 96) i) 1 = true
  copyWrite : ∀ i < 8, s.mem.canWrite (relativeAddress (frameBase s + 96) i) 1 = true
  outWrite : ∀ off ∈ [0,8,16], s.mem.canWrite (entryOut s + off) 8 = true
  staging : AlignedExtent (frameBase s + 96) 8
  count : AlignedExtent (frameBase s + 104) 8

variable {os : OS}

def Call.key (a : Call os) := originalKey a.l a.s
def Call.bytes (a : Call os) := wireBytes (wireExtent a.s) a.s.mem.read8 (entryWire a.s)

def ABI (s t : State) :=
  t.status = .Running ∧ platform t = platform s ∧ t.sp = s.sp ∧
    (∀ r off, (r,off) ∈ savedRegisters → t.readReg64 (.gpr r) = s.readReg64 (.gpr r))

def Local (s : State) (m : Memory) :=
  ∀ p, (∀ i < 144, p ≠ relativeAddress (frameBase s) i) → m.cells p = s.mem.cells p

def Published (s t : State) (v : Output) :=
  ∃ m, Local s m ∧ t.mem =
    ((m.write64 (entryOut s) (BitVec.ofNat 64 v.2.1)).write64
      (entryOut s + 8) (BitVec.ofNat 64 v.2.2)).write64 (entryOut s + 16) (BitVec.ofNat 64 v.1)

def model (os : OS) : Registered.Model os.profile where
  image := imageBytes
  callee := Quic.Baseline.Equal (Quic.Vget.ARM64.requirementsFor os)
  Call := Call os
  State := State
  input := Call.bytes
  key := Call.key
  lease := Call.lease
  initial := Call.s
  step := fun _ => advance
  stop := fun a t => t.pc = Linked.resume a.l
  abi := fun a => ABI a.s
  status := fun t => some (t.readReg64 (.gpr 0))
  unchanged := fun a t => Local a.s t.mem
  published := fun a => Published a.s
  execution := fun a t es => Route a.l.actualEntry a.s es (links a.key) t
  plan := plan

def LinuxExpected := Quic.Baseline.Equal (Registered.requirements (model .linux))
def MacosExpected := Quic.Baseline.Equal (Registered.requirements (model .macos))
def WindowsExpected := Quic.Baseline.Equal (Registered.requirements (model .windows))

end Quic.V2.ARM64
