import Arm64.Trusted.ISA.Semantics

namespace Quic.ConnFree

abbrev Word := BitVec 64

/-- The two u64 fields in the connection slot and the position of the history
    allocation's u64 offset in the sent-ring trailer. -/
def sentOffset : Word := 0x890
def sentCapacity : Word := 0x898
def historyOffset : Word := 0
def recordSize : Word := 128

def trailer (state ring capacity : Word) : Word :=
  state + ring + recordSize * capacity

/-- Ownership requested from the heap dependency, in order. The count field
    supplies no ownership information. A missing ring has no trailer. -/
def releases (ring history : Word) : List Word :=
  if ring = 0 then [] else if history = 0 then [ring] else [history, ring]

namespace ARM64

open Arm64

/-- Ordinary AArch64 steps with instructions fetched from memory. -/
inductive Segment (program : Program) : Nat → State → State → Prop where
  | done (s : State) : Segment program 0 s s
  | next {n : Nat} {s t u : State}
      (head : Step program s t) (tail : Segment program n t u) :
      Segment program (n + 1) s u

structure Sites where
  /-- The first sent-ring load after TLS cleanup. -/
  entry : Word
  /-- The token load following the sent-ring cleanup. -/
  token : Word
  /-- Linked entry point of the heap-release dependency. -/
  heap : Word
  /-- The instruction after the history-release call. -/
  afterHistory : Word
  /-- The instruction after the ring-release call. -/
  afterRing : Word

def stateBase (s : State) : Word := s.readReg64 (.gpr 27)
def connection (s : State) : Word := s.readReg64 (.gpr 19)
def ring (s : State) : Word := s.mem.read64 (connection s + sentOffset)
def capacity (s : State) : Word := s.mem.read64 (connection s + sentCapacity)
def historyAddress (s : State) : Word := trailer (stateBase s) (ring s) (capacity s) + historyOffset
def history (s : State) : Word := s.mem.read64 (historyAddress s)

def Readable (s : State) : Prop :=
  s.mem.canRead (connection s + sentOffset) 8 = true ∧
    (ring s ≠ 0 → s.mem.canRead (connection s + sentCapacity) 8 = true ∧
      s.mem.canRead (historyAddress s) 8 = true)

def HeapEntry (s t : State) (sites : Sites) (argument resume : Word) : Prop :=
  t.pc = sites.heap ∧ t.readReg64 (.gpr 0) = argument ∧
    t.readReg64 (.gpr 30) = resume ∧ t.status = .Running ∧ t.mem = s.mem

/-- First dispatch of the ring-cleanup code. Execution ends at the token
    load or at the actual heap entry. -/
def FirstDispatch (program : Program) (sites : Sites) (s : State) : Prop :=
  if ring s = 0 then
    ∃ n t, 0 < n ∧ Segment program n s t ∧
      t.pc = sites.token ∧ t.status = .Running ∧ t.mem = s.mem
  else if history s = 0 then
    ∃ n t, 0 < n ∧ Segment program n s t ∧ HeapEntry s t sites (ring s) sites.afterRing
  else
    ∃ n t, 0 < n ∧ Segment program n s t ∧
      HeapEntry s t sites (history s) sites.afterHistory ∧
      t.readReg64 (.gpr 22) = ring s

/-- Ring dispatch starting at the return from the history release.
    The dependency must return to the linked instruction with x22 saved
    and the continuation's code image present in memory. -/
def RingDispatch (program : Program) (sites : Sites) (s : State) (savedRing : Word) : Prop :=
  ∃ n t, 0 < n ∧ Segment program n s t ∧ HeapEntry s t sites savedRing sites.afterRing

end ARM64
end Quic.ConnFree
