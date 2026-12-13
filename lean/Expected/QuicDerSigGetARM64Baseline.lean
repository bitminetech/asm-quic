import Models.QuicDerSigGetARM64
import Expected.QuicDerSigGetBaseline
import Expected.QuicDerIntGetARM64Baseline

namespace Quic.DerSigGet.ARM64

open Arm64
open Quic.Baseline (Address Region)
open Quic.DerIntGet (Access address region slice callReturn)
open Quic.Put24.Contract (Load)

abbrev OS := Quic.DerIntGet.ARM64.OS


structure Invocation where
  state : State
  extents : Extents

def key {os : OS} (l : Load os.profile) (s : State) : Public :=
  let input := s.readReg64 .x0
  let bounds := s.readReg64 .x1
  let count := (s.mem.read64 bounds).toNat
  ⟨l.actualEntry, integerActual l, input, bounds, s.readReg64 .x2, s.readReg64 .x3,
    s.sp, callReturn l, count, (s.mem.read64 (address bounds 8)).toNat,
    (s.mem.read64 (address bounds 16)).toNat, slice s.mem.read8 input count⟩

structure Loaded (os : OS) (l : Load os.profile) (g : Invocation) : Prop where
  linked : Incoming l
  geometry : Geometry os.profile imageARM64.length Quic.DerIntGet.ARM64.image.length
    (key (os := os) l g.state) g.extents
  pc : g.state.pc = l.actualEntry
  live : g.state.status = .Running
  image : HasImage l.actualEntry g.state.mem
  integerImage : Quic.DerIntGet.ARM64.HasImage (integerActual l) g.state.mem
  stackAligned : g.state.sp.toNat % 16 = 0
  link : g.state.readReg64 .lr = callReturn l
  returnAligned : (callReturn l).toNat % 4 = 0
  returnExecutable : g.state.mem.canExec (callReturn l) 4 = true
  inputReadable : ∀ i < g.extents.input,
    g.state.mem.canRead (address (g.state.readReg64 .x0) i) 1 = true
  boundsReadable : ∀ i < 3,
    g.state.mem.canRead (address (g.state.readReg64 .x1) (8*i)) 8 = true
  foundWritable : 8 ≤ g.extents.found → g.state.mem.canWrite (g.state.readReg64 .x2) 8 = true
  signatureWritable : ∀ i < g.extents.signature,
    g.state.mem.canWrite (address (g.state.readReg64 .x3) i) 1 = true
  stackWord : ∀ i < 10, let a := address (g.state.sp - 80) (8*i)
    g.state.mem.canRead a 8 = true ∧ g.state.mem.canWrite a 8 = true

def Frame (s t : State) : Prop :=
  (∀ i : BitVec 5, 18 ≤ i.toNat → t.regs.read i = s.regs.read i) ∧
  {t with regs := s.regs, pc := s.pc, pstate := s.pstate, mem := s.mem} = s

def WrapperRun {os : OS} (l : Load os.profile) (es : List Access) (s t : State) : Prop :=
  Executes l.actualEntry (integerActual l) es s t ∧
  ∀ e ∈ es, (region l.actualEntry imageARM64.length).Contains e.pc

def IntegerRun {os : OS} (l : Load os.profile) (inputExtent site : Nat)
    (es : List Access) (s t : State) : Prop :=
  ∃ inner : Load os.profile, Nested l inner site ∧
    let start : Quic.DerIntGet.ARM64.Guest := ⟨s, ⟨inputExtent, 8, 32⟩⟩
    let finish : Quic.DerIntGet.ARM64.Guest := ⟨t, ⟨inputExtent, 8, 32⟩⟩
    Quic.DerIntGet.ARM64.Loaded os inner start ∧
    (Quic.DerIntGet.ARM64.registered os).run inner start es finish

def MappedCalls {os : OS} (l : Load os.profile) (s : Invocation) (es : List Access)
    (t : Invocation) : Prop :=
  WrapperRun (os := os) l es s.state t.state ∨
  (∃ p r q firstStart firstEnd,
    es = p ++ r ++ q ∧
    WrapperRun (os := os) l p s.state firstStart ∧
    IntegerRun (os := os) l s.extents.input 116 r firstStart firstEnd ∧
    WrapperRun (os := os) l q firstEnd t.state) ∨
  (∃ p r q v u firstStart firstEnd secondStart secondEnd,
    es = p ++ r ++ q ++ v ++ u ∧
    WrapperRun (os := os) l p s.state firstStart ∧
    IntegerRun (os := os) l s.extents.input 116 r firstStart firstEnd ∧
    WrapperRun (os := os) l q firstEnd secondStart ∧
    IntegerRun (os := os) l s.extents.input 152 v secondStart secondEnd ∧
    WrapperRun (os := os) l u secondEnd t.state)

def registered (os : OS) : Model os.profile where
  State := Invocation
  image := imageARM64
  integerImage := Quic.DerIntGet.ARM64.image
  entry := Loaded os
  key := fun l g => key (os := os) l g.state
  run := fun l s es t => Executes l.actualEntry (integerActual l) es s.state t.state ∧
    t.state.pc = callReturn l ∧ (∀ e ∈ es, e.pc ≠ callReturn l) ∧ t.extents = s.extents
  byte := fun s => s.state.mem.read8
  word := fun s => s.state.mem.read64
  status := fun s => s.state.readReg64 .x0
  abi := fun l s t => t.state.pc = callReturn l ∧ t.state.status = .Running ∧ Frame s.state t.state
  permissions := fun s t => t.extents = s.extents ∧ ∀ a, t.state.mem.perm a = s.state.mem.perm a
  mappedCalls := MappedCalls (os := os)
  ordinary := fun p => offsetsARM64.map (address p.entry) ++
    Quic.DerIntGet.ARM64.ordinary p.integerEntry

def LinuxExpected : Prop := Quic.Baseline.Equal (requirements (registered .linux))
def WindowsExpected : Prop := Quic.Baseline.Equal (requirements (registered .windows))
def MacosExpected : Prop := Quic.Baseline.Equal (requirements (registered .macos))

end Quic.DerSigGet.ARM64
