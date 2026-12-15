import Expected.QuicStateSizeContract
import Expected.QuicLayoutARM64

namespace Quic.StateSize.ARM64

open Arm64 hiding TraceEvent
open Quic.Baseline (Address Region Equal)
open Quic.Put24.Contract (Load Profile Event)
open Quic.Layout.ARM64 (OS configPtr extentPtr outputPtr byteAt)
open Quic.Layout.Registered (Observation)
open Quic.StateSize.Registered
set_option maxRecDepth 18000
set_option maxHeartbeats 2500000
set_option linter.unusedSimpArgs false

abbrev TraceEvent := Address × Option (Address × Nat) × Option (Address × Nat)

def words (_os : OS) : List (BitVec 32) :=
  [0xa9ba7bfd, 0x910003fd, 0xa90153f3, 0xa9025bf5, 0xa90363f7, 0xa9046bf9, 0xa90573fb, 0xd100c3ff, 0xaa0103f3, 0x910003e1, 0x910043e2, 0xd2801809, 0xf9000029, 0xd2800409, 0xf9000429, 0x97ffff8d, 0xb5000060, 0xf9400be9, 0xf9000269, 0x9100c3ff, 0xa94573fb, 0xa9446bf9, 0xa94363f7, 0xa9425bf5, 0xa94153f3, 0xa8c67bfd, 0xd65f03c0]

def serialized (os : OS) : List UInt8 :=
  (words os).flatMap fun w => (List.range 4).map fun i =>
    UInt8.ofBitVec (w.extractLsb' (8*i) 8)

def program (os : OS) (base : Address) : Program := Program.ofWords base (words os)

def hasImage (os : OS) (base : Address) (m : Memory) : Prop :=
  ∀ i : Fin (words os).length,
    let p := base + BitVec.ofNat 64 (4*i.val)
    p.toNat % 4 = 0 ∧ m.canExec p 4 = true ∧ m.read32 p = (words os)[i.val]

def observe (s : State) (i : Instr) : TraceEvent :=
  (s.pc,
    match i with
    | .ldp .W64 _ _ _ (.Offset r off) => some (s.readReg64 r + off, 16)
    | .ldp .W64 _ _ _ (.PostIndex r _) => some (s.readReg64 r, 16)
    | .ldr _ width _ _ (.Offset r off) => some (s.readReg64 r + off, width.bytes)
    | _ => none,
    match i with
    | .str width _ (.Offset r off) => some (s.readReg64 r + off, width.bytes)
    | .stp .W64 _ _ (.PreIndex r off) => some (s.readReg64 r + off, 16)
    | .stp .W64 _ _ (.Offset r off) => some (s.readReg64 r + off, 16)
    | _ => none)

inductive Fetched (prog : Program) : State → List TraceEvent → State → Prop where
  | done (s : State) : Fetched prog s [] s
  | next {s t : State} {i : Instr} {trace : List TraceEvent}
      (running : s.status = .Running)
      (fetch : prog.fetchMem s.mem s.pc = some i)
      (remaining : Fetched prog (prog.evalInst i s) trace t) :
      Fetched prog s (observe s i :: trace) t


def toObs (o : TraceEvent) : Observation :=
  ⟨o.1,[⟨.fetch,o.1,4⟩],o.2.1.toList.map (fun (a,w) => ⟨.read,a,w⟩),
    o.2.2.toList.map (fun (a,w) => ⟨.write,a,w⟩)⟩

def Segment (prog : Program) (s : State) (dest : Address) (tr : List Observation) (t : State) :=
  ∃ events, Fetched prog s events t ∧ t.pc = dest ∧
    (∀ o ∈ events, o.1 ≠ dest) ∧ tr = events.map toObs

structure Invocation (os : OS) where
  cpu : State
  child : Load os.profile

def buffers {os : OS} (l : Load os.profile) (a : Invocation os) : Buffers :=
  ⟨l.actualEntry,a.child.actualEntry,configPtr a.cpu,extentPtr a.cpu,a.cpu.sp,a.cpu.readReg64 .lr⟩

def work (s : State) := s.sp - 144

structure Entry (os : OS) (l : Load os.profile) (a : Invocation os) : Prop where
  geometry : Geometry os.profile (buffers l a)
  dispatch : Bound l a.child a.cpu.mem.read8 (a.cpu.readReg64 (.gpr 16))
  ret : a.cpu.readReg64 .lr = resume l
  pc : a.cpu.pc = l.actualEntry
  running : a.cpu.status = .Running
  image : hasImage os l.actualEntry a.cpu.mem
  layout : Quic.Layout.ARM64.HasImage a.child.actualEntry a.cpu.mem
  setup : Quic.Layout.Registered.LinkedCall os.profile a.child a.cpu.mem.read8
    (fun address n => a.cpu.mem.canExec address n = true) ⟨work a.cpu + 16,32⟩
  callerApart : ∀ r ∈ [(buffers l a).stack os.profile,(buffers l a).output],
    r.Disjoint (callerRegion l)
  configRead : ∀ i, i + 8 ≤ 192 → a.cpu.mem.canRead (configPtr a.cpu + BitVec.ofNat 64 i) 8 = true
  writeResult : a.cpu.mem.canWrite (extentPtr a.cpu) 8 = true
  readStack : ∀ i n, i + n ≤ 144 → a.cpu.mem.canRead (work a.cpu + BitVec.ofNat 64 i) n = true
  writeStack : ∀ i n, i + n ≤ 144 → a.cpu.mem.canWrite (work a.cpu + BitVec.ofNat 64 i) n = true

def savedFrame (s t : State) : Prop :=
  t.pc = s.readReg64 .lr ∧ t.sp = s.sp ∧ t.status = .Running ∧
  (∀ r : BitVec 5, r = 18 ∨ 19 ≤ r.toNat → t.regs.read r = s.regs.read r) ∧
  Quic.Layout.ARM64.ambient t = Quic.Layout.ARM64.ambient s ∧ t.mem.perm = s.mem.perm

def prePlan : List Site :=
  [⟨0, 4, .stack true 48 16⟩,
    ⟨4, 4, .none⟩,
    ⟨8, 4, .stack true 64 16⟩,
    ⟨12, 4, .stack true 80 16⟩,
    ⟨16, 4, .stack true 96 16⟩,
    ⟨20, 4, .stack true 112 16⟩,
    ⟨24, 4, .stack true 128 16⟩,
    ⟨28, 4, .none⟩,
    ⟨32, 4, .none⟩,
    ⟨36, 4, .none⟩,
    ⟨40, 4, .none⟩,
    ⟨44, 4, .none⟩,
    ⟨48, 4, .stack true 0 8⟩,
    ⟨52, 4, .none⟩,
    ⟨56, 4, .stack true 8 8⟩,
    ⟨60, 4, .none⟩]

def postPlan (ok : Bool) : List Site :=
  [⟨64,4,.none⟩] ++ (if ok then [⟨68,4,.stack false 16 8⟩,⟨72,4,.output⟩] else []) ++
  [⟨76, 4, .none⟩,
    ⟨80, 4, .stack false 128 16⟩,
    ⟨84, 4, .stack false 112 16⟩,
    ⟨88, 4, .stack false 96 16⟩,
    ⟨92, 4, .stack false 80 16⟩,
    ⟨96, 4, .stack false 64 16⟩,
    ⟨100, 4, .stack false 48 16⟩,
    ⟨104, 4, .none⟩]

def registered (os : OS) : Model os.profile where
  child := Quic.Layout.ARM64.registered os
  Initial := Invocation os
  Final := State
  entry := Entry os
  callee := Invocation.child
  buffers := buffers
  config := fun a => byteAt a.cpu (configPtr a.cpu)
  before := fun a v => some (UInt8.ofBitVec (a.cpu.mem.read8 v))
  after := fun t v => some (UInt8.ofBitVec (t.mem.read8 v))
  code := prePlan
  finish := postPlan
  enter := fun l a => Segment (program os l.actualEntry) a.cpu a.child.actualEntry
  leave := fun l _ s => Segment (program os l.actualEntry) s (resume l)
  result := fun t => some (configPtr t)
  abi := fun _ a t => savedFrame a.cpu t

def LinuxExpected : Prop := Equal (registered .linux).claim
def MacosExpected : Prop := Equal (registered .macos).claim
def WindowsExpected : Prop := Equal (registered .windows).claim

end Quic.StateSize.ARM64
