import Arm64.Trusted.ISA.Semantics
import Models.QuicOnAckLinked

namespace Quic.OnAck.ARM64

open Arm64

abbrev Word := BitVec 64

def armWord (site : Nat) : BitVec 32 :=
  BitVec.ofNat 32 (Linked.readLE Linked.arm64Image.read site 4)

def addr (base : Word) (site : Nat) : Word := base + BitVec.ofNat 64 site

def program (base : Word) : Program :=
  Program.ofWords base ((List.range 201).map fun i => armWord (4 * i))

def code (base : Word) (m : Memory) (site : Nat) : Prop :=
  (addr base site).toNat % 4 = 0 ∧ m.canExec (addr base site) 4 = true ∧
    m.read32 (addr base site) = armWord site

def reg (s : State) (r : BitVec 5) : Word := s.readReg64 (.gpr r)

abbrev Event := Word × List (Word × Nat)

def observe (s : State) (instruction : Instr) : Event :=
  (s.pc, match instruction with
    | .ldp .W64 false _ _ (.Offset (.gpr r) off) =>
      let address := reg s r + off
      [(address, 8), (address + 8, 8)]
    | _ => [])

inductive Fetched (p : Program) : State → List Event → State → Prop where
  | done (s : State) : Fetched p s [] s
  | next {s t u : State} {i : Instr} {events : List Event}
      (running : s.status = .Running) (fetch : p.fetchMem s.mem s.pc = some i)
      (step : p.evalInst i s = t) (rest : Fetched p t events u) :
      Fetched p s (observe s i :: events) u

structure Search where
  entry : Nat
  miss : Nat
  pn : BitVec 5
  cursor : BitVec 5
  pointer : BitVec 5
  start : BitVec 5
  finish : BitVec 5

def historySearch : Search := ⟨0xdc, 0x108, 12, 13, 14, 15, 16⟩
def recordSearch : Search := ⟨0x168, 0x118, 10, 11, 12, 13, 14⟩

def searchAddr (s : State) (cursor : Word) : Word := reg s 21 + (cursor <<< 4)

def rangeContains (m : Memory) (a pn : Word) : Bool :=
  decide ((m.read64 a).toNat ≤ pn.toNat ∧ pn.toNat ≤ (m.read64 (a + 8)).toNat)

def searchDecoded (search : Search) : List Instr :=
  [ .addSubShift .W64 .SUBS .xzr (.gpr search.cursor) (.gpr 22) .LSL 0,
    .bCond .CS (BitVec.ofNat 64 search.miss - BitVec.ofNat 64 (search.entry + 4)),
    .addSubShift .W64 .ADD (.gpr search.pointer) (.gpr 21) (.gpr search.cursor) .LSL 4,
    .ldp .W64 false (.gpr search.start) (.gpr search.finish) (.Offset (.gpr search.pointer) 0),
    .addSubImm .W64 .ADD (.gpr search.cursor) (.gpr search.cursor) 1 false,
    .addSubShift .W64 .SUBS .xzr (.gpr search.pn) (.gpr search.start) .LSL 0,
    .bCond .CC (-24),
    .addSubShift .W64 .SUBS .xzr (.gpr search.pn) (.gpr search.finish) .LSL 0,
    .bCond .HI (-32) ]

def rangeAddress (ranges : Word) (index : Nat) : Word :=
  ranges + (BitVec.ofNat 64 index <<< 4)

/-- Search all authorized ranges starting at the chosen index. -/
def firstRange (m : Memory) (ranges pn : Word) : Nat → Nat → Option Nat
  | _, 0 => none
  | index, fuel + 1 =>
    if rangeContains m (rangeAddress ranges index) pn then some index
    else firstRange m ranges pn (index + 1) fuel

def rangeReads (ranges : Word) (fromIndex count : Nat) : List (Word × Nat) :=
  (List.range count).flatMap fun i =>
    let p := rangeAddress ranges (fromIndex + i)
    [(p, 8), (p + 8, 8)]

end Quic.OnAck.ARM64
