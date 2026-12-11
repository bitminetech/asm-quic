import Expected.QuicOnAckARM64Portable

namespace Quic.OnAck.ARM64.Portable

open Arm64

def saveArea (s : State) : Word := s.sp - 128#64

def prologueStores (s : State) : List (Word × Word) :=
  let f := saveArea s
  [(f, reg s 29#5), (f + 8, reg s 30#5),
   (f + 16, reg s 19#5), (f + 24, reg s 20#5),
   (f + 32, reg s 21#5), (f + 40, reg s 22#5),
   (f + 48, reg s 23#5), (f + 56, reg s 24#5),
   (f + 64, reg s 25#5), (f + 72, reg s 26#5),
   (f + 80, reg s 27#5), (f + 88, reg s 28#5)]

def storesBefore : Nat → Nat
  | 0 => 0
  | 1 | 2 => 2
  | 3 => 4
  | 4 => 6
  | 5 => 8
  | 6 => 10
  | _ => 12

def prologueMem (s : State) (i : Nat) : Memory :=
  ((prologueStores s).take (storesBefore i)).foldl (fun m (a, v) => m.write64 a v) s.mem

structure PrologueMemory (base : Word) (s : State) : Prop where
  image : ∀ i : Fin 8, code base (prologueMem s i) (4 * i.val)
  aligned : s.spAligned = true
  writable :
    ∀ i : Fin 8, i.val = 0 ∨ 2 ≤ i.val ∧ i.val ≤ 6 →
      let a := saveArea s + BitVec.ofNat 64 (8 * storesBefore i.val)
      (prologueMem s i).canWrite a 8 = true ∧
        (prologueMem s i).canWrite (a + 8) 8 = true

def PrologueExpected : Prop :=
  ∀ (base : Word) (s : State), s.status = .Running → s.pc = base →
    PrologueMemory base s →
    ∃ t events, Fetched (program base) s events t ∧ t.status = .Running ∧
      t.pc = addr base 0x20 ∧ t.sp = s.sp - 176#64 ∧ t.mem = prologueMem s 8 ∧
      reg t 29#5 = saveArea s ∧
      (∀ r, r ≠ 29#5 → reg t r = reg s r) ∧ events.length = 8

/-- All thirteen fetched instructions from the public entry through the portable argument loads. -/
def LoadedEntryExpected : Prop :=
  ∀ (base : Word) (s : State), s.status = .Running → s.pc = base →
    PrologueMemory base s →
    (∀ j : Fin 5, code base (prologueMem s 8) (0x20 + 4 * j.val)) →
    (∀ j : Fin 4,
      (prologueMem s 8).canRead (reg s 1#5 + BitVec.ofNat 64 (8 * j.val)) 8 = true) →
    ∃ t events, Fetched (program base) s events t ∧ t.status = .Running ∧
      t.pc = addr base 0x34 ∧ t.sp = s.sp - 176#64 ∧
      t.mem = prologueMem s 8 ∧ reg t 27#5 = reg s 0#5 ∧
      reg t 19#5 = reg s 0#5 + (prologueMem s 8).read64 (reg s 1#5) ∧
      reg t 20#5 = (prologueMem s 8).read64 (reg s 1#5 + 8#64) ∧
      reg t 21#5 = reg s 2#5 ∧
      reg t 22#5 = (prologueMem s 8).read64 (reg s 1#5 + 16#64) ∧
      reg t 23#5 = (prologueMem s 8).read64 (reg s 1#5 + 24#64) ∧ events.length = 13

/-- Dispatch the empty request directly to the return sequence. A nonempty
request reaches its first connection read with the batch flags cleared. -/
def RangeGateExpected : Prop :=
  ∀ (base : Word) (s : Arm64.State), s.status = .Running → s.pc = addr base 0x34 →
    code base s.mem 0x34 → code base s.mem 0x38 →
    ∃ t events, Fetched (program base) s events t ∧ t.status = .Running ∧
      t.pc = addr base (if reg s 22#5 = 0#64 then 0x304 else 0x3c) ∧
      t.mem = s.mem ∧ t.sp = s.sp ∧ reg t 25#5 = 0#64 ∧
      (∀ r, r ≠ 25#5 → reg t r = reg s r) ∧ events.length = 2

end Quic.OnAck.ARM64.Portable
