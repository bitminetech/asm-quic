import Expected.QuicConnDrainContract
import Expected.QuicCloseTimerARM64Baseline

namespace Quic.ConnDrain.ARM64

open Arm64
open Quic.PTOPeriodUncapped (apart extent connectionSize countOffset smoothOffset varianceOffset delayOffset)
open Quic.PTOPeriodUncapped.ARM64 (ptr addr)
open Quic.CloseTimer.ARM64 (Event Fetched observe)

def words : List (BitVec 32) :=
  [0xf9400409, 0xf100113f, 0x54000182, 0xf1000d3f, 0x54000060, 0xf9400049,
   0xf9002809, 0xd2800089, 0xf9000409, 0xf9402409, 0xb27e0129, 0x9276f929,
   0xf9002409, 0x14000013, 0xd2800000, 0xd65f03c0]

def program (base : Word) : Program := Program.ofWords base words

def HasImage (base : Word) (memory : Memory) : Prop :=
  ∀ i : Fin words.length,
    let a := addr base i
    a.toNat % 4 = 0 ∧ memory.canExec a 4 = true ∧ memory.read32 a = words[i.val]

def timerBase (base : Word) : Word := base + 128

def lifecycle (s : State) : Word := s.mem.read64 (ptr s 0 + stateOffset)

def flags (s : State) : Word := s.mem.read64 (ptr s 0 + flagsOffset)

def prefixStores (s : State) : List (Word × Word) :=
  (if lifecycle s = 3 then [] else [(ptr s 0 + errorOffset, s.mem.read64 (ptr s 2))]) ++
  [(ptr s 0 + stateOffset, 4), (ptr s 0 + flagsOffset, (flags s ||| 4) &&& ~~~512)]

def applyStores (memory : Memory) (stores : List (Word × Word)) : Memory :=
  stores.foldl (fun mem (a, v) => mem.write64 a v) memory

def prefixMemory (s : State) : Memory := applyStores s.mem (prefixStores s)

def plain (base : Word) (n : Nat) : Event := (addr base n, [], [])

def frontTrace (base : Word) (s : State) : List Event :=
  [(addr base 0, [(ptr s 0 + stateOffset, 8)], []), plain base 1, plain base 2] ++
  if 4 ≤ (lifecycle s).toNat then [plain base 14, plain base 15]
  else [plain base 3, plain base 4] ++
    (if lifecycle s = 3 then [] else
      [(addr base 5, [(ptr s 2, 8)], []), (addr base 6, [], [(ptr s 0 + errorOffset, 8)])]) ++
    [plain base 7, (addr base 8, [], [(ptr s 0 + stateOffset, 8)]),
     (addr base 9, [(ptr s 0 + flagsOffset, 8)], []), plain base 10, plain base 11,
     (addr base 12, [], [(ptr s 0 + flagsOffset, 8)]), plain base 13]

structure Entry (base : Word) (s : State) : Prop where
  image : HasImage base s.mem
  pc : s.pc = base
  timer : Quic.CloseTimer.ARM64.Entry (timerBase base) (s.setPC (timerBase base))
  errorExtent : extent (ptr s 2) 8
  errorConn : apart (ptr s 2) 8 (ptr s 0) connectionSize
  errorClock : apart (ptr s 2) 8 (ptr s 1) 8
  errorStack : apart (ptr s 2) 8 (Quic.CloseTimer.ARM64.stackBase s) 48
  connAlign : (ptr s 0).toNat % 8 = 0
  clockAlign : (ptr s 1).toNat % 8 = 0
  errorAlign : (ptr s 2).toNat % 8 = 0
  codeConn : apart base (4 * words.length) (ptr s 0) connectionSize
  readState : s.mem.canRead (ptr s 0 + stateOffset) 8 = true
  readFlags : s.mem.canRead (ptr s 0 + flagsOffset) 8 = true
  readError : s.mem.canRead (ptr s 2) 8 = true
  writeState : s.mem.canWrite (ptr s 0 + stateOffset) 8 = true
  writeError : s.mem.canWrite (ptr s 0 + errorOffset) 8 = true
  writeFlags : s.mem.canWrite (ptr s 0 + flagsOffset) 8 = true

def Saved (s t : State) : Prop :=
  t.sp = s.sp ∧ t.status = .Running ∧
  ptr t 29 = ptr s 29 ∧ ptr t 30 = ptr s 30 ∧
  (∀ r : BitVec 5, 18 ≤ r.toNat → r.toNat < 29 → ptr t r = ptr s r) ∧
  Quic.PTOPeriodUncapped.ARM64.ambient t = Quic.PTOPeriodUncapped.ARM64.ambient s

def PrefixExpected : Prop :=
  ∀ base s, Entry base s →
    ∃ t, Fetched (program base) s (frontTrace base s) t ∧ Saved s t ∧
      if 4 ≤ (lifecycle s).toNat then
        t.pc = ptr s 30 ∧ ptr t 0 = 0 ∧ t.mem = s.mem
      else
        t.pc = timerBase base ∧ ptr t 0 = ptr s 0 ∧ ptr t 1 = ptr s 1 ∧ t.mem = prefixMemory s

def timerScratch (s : State) : List (Word × Word) :=
  let f := Quic.CloseTimer.ARM64.stackBase s
  [(f, ptr s 29), (f + 8, ptr s 30), (f + 16, ptr s 0), (f + 24, ptr s 1), (f + 32, 2)]

def scratchResult (s : State) : List (Word × Word) :=
  ((Quic.PTOPeriodUncapped.result (Quic.CloseTimer.ARM64.ptoInputs s)).2.toList.map fun period =>
    (Quic.CloseTimer.ARM64.stackBase s + 40, period))

def expectedMemory (s : State) : Memory :=
  let stores := (outcome s.mem.read64 (ptr s 0) (ptr s 2) (ptr s 1)).2
  if 4 ≤ (lifecycle s).toNat then s.mem
  else
    let beforeTimer := if lifecycle s = 3 then 2 else 3
    let timer := stores.drop beforeTimer
    applyStores s.mem
      (stores.take beforeTimer ++ timerScratch s ++ timer.take 1 ++ scratchResult s ++ timer.drop 1)

end Quic.ConnDrain.ARM64

namespace Quic.ConnDrain.ARM64

open Arm64
open Quic.PTOPeriodUncapped.ARM64 (addr ptr)

def TimerHistory (base : Word) (s : State) (trace : List Quic.CloseTimer.ARM64.Event) (t : State) : Prop :=
  ∃ initial resumed,
    Quic.CloseTimer.ARM64.LeafArgs s initial ∧
    Quic.CloseTimer.ARM64.PreparedPrefix base s initial ∧
    Quic.PTOPeriodUncapped.ARM64.Fetched
      (Quic.PTOPeriodUncapped.ARM64.program (Quic.CloseTimer.ARM64.ptoBase base)) initial
      (Quic.PTOPeriodUncapped.ARM64.fullTrace (Quic.CloseTimer.ARM64.ptoBase base) initial) resumed ∧
    Quic.CloseTimer.ARM64.Fetched (Quic.CloseTimer.ARM64.program base) resumed
      (Quic.CloseTimer.ARM64.suffixTrace base s) t ∧
    trace = Quic.CloseTimer.ARM64.scheduleTrace base s initial

def WholeExpected (base : Word) : Prop :=
  ∀ s, Entry base s →
    ∃ middle t trace,
      Quic.CloseTimer.ARM64.Fetched (program base) s (frontTrace base s) middle ∧ Saved s middle ∧
      (if 4 ≤ (lifecycle s).toNat then t = middle ∧ trace = []
       else Quic.CloseTimer.ARM64.Entry (timerBase base) middle ∧
         ptr middle 0 = ptr s 0 ∧ ptr middle 1 = ptr s 1 ∧ middle.mem = prefixMemory s ∧
         TimerHistory (timerBase base) middle trace t) ∧
      Saved s t ∧ t.pc = ptr s 30 ∧ ptr t 0 = 0 ∧ t.mem = expectedMemory s ∧
      (frontTrace base s ++ trace).length ≤ 73

end Quic.ConnDrain.ARM64
