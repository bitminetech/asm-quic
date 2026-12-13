import Arm64.Trusted.ISA.Semantics
import Expected.QuicRecvPNBaseline

namespace Quic.RecvPN.ARM64

open Arm64 Quic.Baseline
open Quic.Put24.Contract (Profile Load)
open Linked (addr retPC)

inductive OS where
  | linux | macos | windows

def OS.profile : OS → Profile
  | .linux => .linuxArm
  | .macos => .macosArm
  | .windows => .windowsArm

def words (code : Linked.Code) : List (BitVec 32) :=
  (List.range (code.bytes.length / 4)).map fun i =>
    code.bytes[4 * i + 3]!.toBitVec ++ code.bytes[4 * i + 2]!.toBitVec ++
    code.bytes[4 * i + 1]!.toBitVec ++ code.bytes[4 * i]!.toBitVec

def program (base : Address) (code : Linked.Code) : Program :=
  Program.ofWords base (words code) [] noSyscalls

def recvProgram {p : Profile} (l : Load p) : Program :=
  program l.actualEntry (Linked.recvCode p)

def insertProgram {p : Profile} (l : Load p) : Program :=
  program (Linked.insertEntry l) (Linked.insertCode p)

def removeProgram {p : Profile} (l : Load p) : Program :=
  program (Linked.removeEntry l) (Linked.removeCode p)

inductive Slice where
  | recv | insert | remove

def slice {p : Profile} (l : Load p) : Slice → Program
  | .recv => recvProgram l
  | .insert => insertProgram l
  | .remove => removeProgram l

def fetchAt (base : Address) (code : Linked.Code) (s : State) : Option Instr :=
  if code.starts.contains (s.pc - base).toNat then (program base code).fetchMem s.mem s.pc
  else none

def fetch {p : Profile} (l : Load p) (s : State) : Option (Slice × Instr) :=
  ((fetchAt l.actualEntry (Linked.recvCode p) s).map (Slice.recv, ·)).orElse fun _ =>
    ((fetchAt (Linked.insertEntry l) (Linked.insertCode p) s).map (Slice.insert, ·)).orElse fun _ =>
      (fetchAt (Linked.removeEntry l) (Linked.removeCode p) s).map (Slice.remove, ·)

def observe (inst : Instr) (s : State) : Access :=
  match inst with
  | .ldr _ size _ _ mode => ⟨s.pc, s.pc, 4, some ((evalAddrMode s mode).1, size.bytes), none⟩
  | .str size _ mode => ⟨s.pc, s.pc, 4, none, some ((evalAddrMode s mode).1, size.bytes)⟩
  | .ldp .W64 _ _ _ mode => ⟨s.pc, s.pc, 4, some ((evalAddrMode s mode).1, 16), none⟩
  | .stp .W64 _ _ mode => ⟨s.pc, s.pc, 4, none, some ((evalAddrMode s mode).1, 16)⟩
  | _ => ⟨s.pc, s.pc, 4, none, none⟩

def callsAt {p : Profile} (l : Load p) (inst : Instr) (s t : State) : List Call :=
  match inst with
  | .bl _ =>
    let space := t.readReg64 .x0
    let idx := t.readReg64 .x1
    let insert := t.pc == Linked.insertEntry l
    let pn := if insert then t.readReg64 .x2 else 0
    [⟨if insert then .insert else .remove, t.pc, s.pc, t.readReg64 .lr,
      t.sp, space, idx, pn, (t.mem.read64 (addr space countOffset)).toNat,
      (t.mem.read64 idx).toNat, if insert then (t.mem.read64 pn).toNat else 0⟩]
  | _ => []

inductive Executes {p : Profile} (l : Load p) : State → List Access → List Call → State → Prop where
  | done (s : State) (returned : s.pc = retPC l) : Executes l s [] [] s
  | step {s t : State} {i : Instr} {text : Slice} {es : List Access} {cs : List Call}
      (live : s.status = .Running) (notReturned : s.pc ≠ retPC l)
      (loaded : fetch l s = some (text, i))
      (tail : Executes l ((slice l text).evalInst i s) es cs t) :
      Executes l s (observe i s :: es) (callsAt l i s ((slice l text).evalInst i s) ++ cs) t

def HasImage (base : Address) (code : Linked.Code) (m : Memory) : Prop :=
  ∀ index : Fin (words code).length,
    let a := addr base (4 * index)
    a.toNat % 4 = 0 ∧ m.canExec a 4 = true ∧ m.read32 a = (words code)[index]

def CallerImage {p : Profile} (l : Load p) (m : Memory) : Prop :=
  ∀ i < (Linked.callerCode p).length,
    m.read8 (addr (Linked.callerStart l) i) = (Linked.callerCode p)[i]!.toBitVec

structure Guest where
  machine : State
  layout : Layout
  outside : List (Region × Bool)

def entryBytes (s : Guest) (a : Nat) : UInt8 := UInt8.ofBitVec (s.machine.mem.read8 (BitVec.ofNat 64 a))

structure Loaded (os : OS) (l : Load os.profile) (s : Guest) : Prop where
  identity : Linked.identity l
  geom : Geometry l s.layout s.machine.sp
  borrow : Borrowed l s.layout s.machine.sp s.outside
  valid : ValidInput (entryBytes s) s.layout.space.base.toNat s.layout.packet.base.toNat
  stateArg : s.machine.readReg64 .x0 = s.layout.space.base
  pnArg : s.machine.readReg64 .x1 = s.layout.packet.base
  seenArg : s.machine.readReg64 .x2 = s.layout.seen.base
  start : s.machine.pc = l.actualEntry
  link : s.machine.readReg64 .lr = retPC l
  running : s.machine.status = .Running
  recvText : HasImage l.actualEntry (Linked.recvCode os.profile) s.machine.mem
  insertText : HasImage (Linked.insertEntry l) (Linked.insertCode os.profile) s.machine.mem
  removeText : HasImage (Linked.removeEntry l) (Linked.removeCode os.profile) s.machine.mem
  callerText : CallerImage l s.machine.mem
  callerExec : s.machine.mem.canExec (retPC l) 4 = true
  read : ∀ a n, (n = 8 ∨ n = 16) →
    (Fits s.layout.spaceRegion a n ∨ Fits s.layout.packetRegion a n ∨
      Fits (stackRegion os.profile s.machine.sp) a n) → s.machine.mem.canRead a n = true
  write : ∀ a n, (n = 8 ∨ n = 16) →
    (Fits s.layout.spaceRegion a n ∨ Fits s.layout.seenRegion a n ∨
      Fits (localStack os.profile s.machine.sp) a n) → s.machine.mem.canWrite a n = true

def preserved (s t : State) : Prop :=
  (∀ r : BitVec 5, 18 ≤ r.toNat → t.regs.read r = s.regs.read r) ∧
  { t with regs := s.regs, mem := s.mem, pstate := s.pstate, pc := s.pc } = s

def model (os : OS) : Model os.profile where
  State := Guest
  layout := Guest.layout
  outside := Guest.outside
  stack := fun s => s.machine.sp
  byte := fun s => s.machine.mem.read8
  status := fun s => s.machine.readReg64 .x0
  entry := Loaded os
  run := fun l s es cs t => t.layout = s.layout ∧ t.outside = s.outside ∧
    Executes l s.machine es cs t.machine
  abi := fun l s t => t.machine.pc = retPC l ∧ t.machine.status = .Running ∧ preserved s.machine t.machine
  stable := fun s t => (∀ a, t.machine.mem.perm a = s.machine.mem.perm a) ∧
    t.machine.trace = s.machine.trace

end Quic.RecvPN.ARM64
