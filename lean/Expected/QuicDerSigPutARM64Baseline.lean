import Models.QuicDerSigPutARM64
import Expected.QuicDerIntPutARM64Baseline

namespace Quic.DerSigPut.ARM64

open Arm64
open Quic.Baseline (Address Region)
open Quic.DerIntPut (Access address region slice callReturn)
open Quic.Put24.Contract (Load)

abbrev OS := Quic.DerIntPut.ARM64.OS

def key {os : OS} (l : Load os.profile) (s : State) : Public :=
  let src := s.readReg64 .x0
  ⟨l.actualEntry, nestedEntry l, src, s.readReg64 .x1, s.readReg64 .x2, s.sp, callReturn l,
    scalarControl (slice s.mem.read8 src 32),
    scalarControl (slice s.mem.read8 (address src 32) 32)⟩

structure Loaded (os : OS) (l : Load os.profile) (s : State) : Prop where
  linked : ∃ a b, Linked l a b
  geometry : Geometry os.profile (key (os := os) l s) imageARM64.length
  pc : s.pc = l.actualEntry
  live : s.status = .Running
  image : HasImage l.actualEntry s.mem
  integerImage : Quic.DerIntPut.ARM64.HasImage (nestedEntry l) s.mem
  stackAligned : s.sp.toNat % 16 = 0
  link : s.readReg64 .lr = callReturn l
  returnAligned : (callReturn l).toNat % 4 = 0
  returnExecutable : s.mem.canExec (callReturn l) 4 = true
  sourceReadable : ∀ i < 64, s.mem.canRead (address (s.readReg64 .x0) i) 1 = true
  destinationWritable : ∀ i < 72, s.mem.canWrite (address (s.readReg64 .x1) i) 1 = true
  writtenWritable : s.mem.canWrite (s.readReg64 .x2) 8 = true
  stackWordRead : ∀ i < 8, s.mem.canRead (address ((key (os := os) l s).stackBase os.profile) (8*i)) 8 = true
  stackWordWrite : ∀ i < 8, s.mem.canWrite (address ((key (os := os) l s).stackBase os.profile) (8*i)) 8 = true

def Frame (s t : State) : Prop :=
  (∀ i : BitVec 5, 6 ≤ i.toNat → t.regs.read i = s.regs.read i) ∧
  { t with regs := s.regs, pc := s.pc, pstate := s.pstate, mem := s.mem } = s

def MappedCalls {os : OS} (l : Load os.profile) (s : State) (es : List Access) (t : State) : Prop :=
  ∃ a b startR endR startS endS first r second encodedS last,
    Linked l a b ∧
    es = first ++ r ++ second ++ encodedS ++ last ∧
    Executes l.actualEntry (nestedEntry l) first s startR ∧
    Quic.DerIntPut.ARM64.Loaded os a startR ∧
    (Quic.DerIntPut.ARM64.registered os).run a startR r endR ∧
    Executes l.actualEntry (nestedEntry l) second endR startS ∧
    Quic.DerIntPut.ARM64.Loaded os b startS ∧
    (Quic.DerIntPut.ARM64.registered os).run b startS encodedS endS ∧
    Executes l.actualEntry (nestedEntry l) last endS t

def registered (os : OS) : Model os.profile where
  State := State
  image := imageARM64
  entry := Loaded os
  key := key (os := os)
  run := fun l s es t => Executes l.actualEntry (nestedEntry l) es s t ∧
    t.pc = callReturn l ∧ (∀ e ∈ es, e.pc ≠ callReturn l)
  before := fun s => s.mem.read8
  word := fun s => s.mem.read64
  status := fun s => s.readReg64 .x0
  abi := fun l s t => t.pc = callReturn l ∧ t.status = .Running ∧ Frame s t
  permissions := fun s t => ∀ a, t.mem.perm a = s.mem.perm a
  exactTrace := traceArm
  mappedCalls := MappedCalls (os := os)
  ordinary := fun p => offsetsARM64.map (address p.entry) ++ Quic.DerIntPut.ARM64.ordinary p.integerEntry

def LinuxExpected : Prop := Quic.Baseline.Equal (requirements (registered .linux))
def WindowsExpected : Prop := Quic.Baseline.Equal (requirements (registered .windows))
def MacosExpected : Prop := Quic.Baseline.Equal (requirements (registered .macos))

end Quic.DerSigPut.ARM64
