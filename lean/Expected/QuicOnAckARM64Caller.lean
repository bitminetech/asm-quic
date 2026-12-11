import Models.QuicOnAckARM64Portable
import Models.QuicOnAckARM64Rebound

namespace Quic.OnAck.ARM64.Portable

open Arm64

inductive CallerLink where
  | initial
  | retirementRebound

def CallerLink.callWord : CallerLink → BitVec 32
  | .initial => 0x97fff0cb
  | .retirementRebound => 0x97fff0bf

def CallerLink.displacement : CallerLink → Word
  | .initial => -15572#64
  | .retirementRebound => -15620#64

/-- The seven instructions preparing the public request are identical in all
three ARM64 profiles, with the direct branch re-encoded after relinking. -/
def callerWords (link : CallerLink := .initial) : Array (BitVec 32) :=
  #[0x9102c3e1, 0xcb1b0269, 0xa9005829, 0xf9402f8a,
    0xa901283a, 0xaa1b03e0, 0xaa1703e2, link.callWord]

def callerCode (base : Word) (m : Memory) (index : Fin 8) (link : CallerLink := .initial) : Prop :=
  let pc := addr base (4 * index.val)
  pc.toNat % 4 = 0 ∧ m.canExec pc 4 = true ∧ m.read32 pc = (callerWords link)[index.val]!

def callerRequest (s : State) : Word := s.sp + 176#64
def callerDelay (s : State) : Word := reg s 28#5 + 88#64

def callerRequestHead (s : State) : Memory :=
  (s.mem.write64 (callerRequest s) (reg s 19#5 - reg s 27#5)).write64
    (callerRequest s + 8#64) (reg s 22#5)

def callerRequestFull (s : State) : Memory :=
  ((callerRequestHead s).write64 (callerRequest s + 16#64) (reg s 26#5)).write64
    (callerRequest s + 24#64) (s.mem.read64 (callerDelay s))

/-- The parser has already accepted the ACK and owns its disjoint stack request
and the scratch range buffer at this cut. The read grant for the delay is for
the post-head-store memory. Those two stores are byte-disjoint from the delay. -/
structure CallerMemory (base : Word) (s : State) (link : CallerLink := .initial) : Prop where
  image : ∀ i : Fin 8,
    callerCode base (if i.val < 3 then s.mem
      else if i.val < 5 then callerRequestHead s else callerRequestFull s) i link
  stackAligned : s.spAligned = true
  writeHead : s.mem.canWrite (callerRequest s) 8 = true ∧
    s.mem.canWrite (callerRequest s + 8#64) 8 = true
  readDelay : (callerRequestHead s).canRead (callerDelay s) 8 = true
  delayApart : ∀ k < 8, ∀ l < 8,
    callerDelay s + BitVec.ofNat 64 k ≠ callerRequest s + BitVec.ofNat 64 l ∧
    callerDelay s + BitVec.ofNat 64 k ≠ callerRequest s + 8#64 + BitVec.ofNat 64 l
  writeTail : (callerRequestHead s).canWrite (callerRequest s + 16#64) 8 = true ∧
    (callerRequestHead s).canWrite (callerRequest s + 24#64) 8 = true

def CallerExpectedFor (link : CallerLink) : Prop :=
  ∀ (base target : Word) (s : State),
    s.status = .Running → s.pc = base → CallerMemory base s link →
    addr base 28 + link.displacement = target →
    ∃ t events, Fetched (program target) s events t ∧
      t.status = .Running ∧ t.pc = target ∧ t.sp = s.sp ∧
      t.mem = callerRequestFull s ∧ reg t 30#5 = addr base 32 ∧
      reg t 0#5 = reg s 27#5 ∧ reg t 1#5 = callerRequest s ∧ reg t 2#5 = reg s 23#5 ∧
      (∀ r, r ≠ 0#5 → r ≠ 1#5 → r ≠ 2#5 → r ≠ 9#5 → r ≠ 10#5 → r ≠ 30#5 →
        reg t r = reg s r) ∧ events.length = 8

def CallerExpected : Prop :=
  ∀ (base target : Word) (s : State),
    s.status = .Running → s.pc = base → CallerMemory base s →
    addr base 28 - 15572#64 = target →
    ∃ t events, Fetched (program target) s events t ∧
      t.status = .Running ∧ t.pc = target ∧ t.sp = s.sp ∧
      t.mem = callerRequestFull s ∧ reg t 30#5 = addr base 32 ∧
      reg t 0#5 = reg s 27#5 ∧ reg t 1#5 = callerRequest s ∧ reg t 2#5 = reg s 23#5 ∧
      (∀ r, r ≠ 0#5 → r ≠ 1#5 → r ≠ 2#5 → r ≠ 9#5 → r ≠ 10#5 → r ≠ 30#5 →
        reg t r = reg s r) ∧ events.length = 8

def ReboundCallerExpected : Prop :=
  ∀ (base target : Word) (s : State),
    s.status = .Running → s.pc = base → CallerMemory base s .retirementRebound →
    addr base 28 - 15620#64 = target →
    ∃ t events, Fetched (Rebound.program target) s events t ∧
      t.status = .Running ∧ t.pc = target ∧ t.sp = s.sp ∧
      t.mem = callerRequestFull s ∧ reg t 30#5 = addr base 32 ∧
      reg t 0#5 = reg s 27#5 ∧ reg t 1#5 = callerRequest s ∧ reg t 2#5 = reg s 23#5 ∧
      (∀ r, r ≠ 0#5 → r ≠ 1#5 → r ≠ 2#5 → r ≠ 9#5 → r ≠ 10#5 → r ≠ 30#5 →
        reg t r = reg s r) ∧ events.length = 8

end Quic.OnAck.ARM64.Portable
