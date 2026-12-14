import Expected.QuicSetLossTimerRFCARM64Fetch
import Expected.QuicSpaceARM64
import Expected.QuicPTOPeriodUncappedARM64Equal
import Requirements.QuicSetLossTimer

namespace Quic.SetLossTimer.RFC9002.ARM64

open Arm64
open Quic.SetLossTimer.ARM64 (Event observe SpaceCoreExpected)
open Quic.PTOPeriod (apart)
open Quic.PTOPeriod.ARM64 (addr ptr)

def spaceBase (base : Word) : Word := base + Artifact.calleeOffset .linuxArm .space

def ptoBase (base : Word) : Word := base + Artifact.calleeOffset .linuxArm .pto

def SpaceRun (base : Word) (s : State) (trace : List Quic.Space.Registered.TraceEvent) (t : State) :=
  Quic.Rd8.ARM64.Fetched (Quic.Space.ARM64.program (spaceBase base)) s trace t ∧ passive t = passive s

def PeriodRun (base : Word) (s : State) (trace : List Quic.PTOPeriod.Event) (t : State) :=
  Quic.PTOPeriodUncapped.ARM64.Fetched (Quic.PTOPeriodUncapped.ARM64.program (ptoBase base)) s trace t ∧
    passive t = passive s

def frame (state : State) : Word := state.sp - 80

structure PrefixEntry (base : Word) (s : State) : Prop where
  image : HasImage base s.mem
  pc : s.pc = base
  running : s.status = .Running
  stackAlignment : s.sp.toNat % 16 = 0
  frameWritable : ∀ i : Fin 9, s.mem.canWrite (frame s + BitVec.ofNat 64 (8 * i)) 8 = true
  codeSeparation : apart base (4 * words.length) (frame s) 80

def prefixStores (s : State) : List (Word × Word) :=
  let f := frame s
  [(f, ptr s 29), (f + 8, ptr s 30), (f + 16, ptr s 19), (f + 24, ptr s 20),
    (f + 32, ptr s 21), (f + 40, ptr s 22), (f + 64, ptr s 1), (f + 48, 0)]

def prefixTrace (base : Word) (s : State) : List Event :=
  let f := frame s
  [(addr base 0, [], [(f, 16)]), (addr base 1, [], []), (addr base 2, [], [(f + 16, 16)]),
   (addr base 3, [], [(f + 32, 16)]), (addr base 4, [], []), (addr base 5, [], [(f + 64, 8)]),
   (addr base 6, [], []), (addr base 7, [], []), (addr base 8, [], []),
   (addr base 9, [], [(f + 48, 8)]), (addr base 10, [], []), (addr base 11, [], []),
   (addr base 12, [], [])]

def PrefixExpected : Prop :=
  ∀ base s, PrefixEntry base s →
    ∃ t, Retired (program base) s (prefixTrace base s) t ∧
      t.pc = spaceBase base ∧ t.status = .Running ∧ t.sp = frame s ∧
      ptr t 30 = addr base 13 ∧ ptr t 19 = ptr s 0 ∧
      ptr t 0 = frame s + 48 ∧ ptr t 1 = frame s + 56 ∧
      ptr t 20 = 0 ∧ ptr t 21 = unset ∧
      t.mem = (prefixStores s).foldl (fun m (a, v) => m.write64 a v) s.mem

def spaceTrace (base : Word) (s : State) : List Quic.Space.Registered.TraceEvent :=
  [(base, some (ptr s 0,8), none), (base + 4, none, none), (base + 8, none, none),
   (base + 12, none, none), (base + 16, none, some (ptr s 1,8)),
   (base + 20, none, none), (base + 24, none, none)]

structure FirstSpaceEntry (base : Word) (s : State) extends PrefixEntry base s where
  calleeImage : Quic.Space.ARM64.HasImage (spaceBase base) s.mem
  calleeSeparate : apart (spaceBase base) 28 (frame s) 80
  slotRead : s.mem.canRead (frame s + 48) 8 = true

def FirstSpaceExpected : Prop :=
  ∀ base s, FirstSpaceEntry base s →
    ∃ start ret,
      Retired (program base) s (prefixTrace base s) start ∧
      SpaceRun base start
        (spaceTrace (spaceBase base) start) ret ∧
      ret.pc = addr base 13 ∧ ret.status = .Running ∧ ret.sp = frame s ∧
      ptr ret 0 = 0 ∧ ptr ret 19 = ptr s 0 ∧ ptr ret 20 = 0 ∧ ptr ret 21 = unset ∧
      ret.mem = ((prefixStores s).foldl (fun m (a, v) => m.write64 a v) s.mem).write64
        (frame s + 56) 344


def lossReadAddress (s : State) : Word :=
  ptr s 19 + s.mem.read64 (s.sp + 56) + spaceLossOffset

def lossStepTrace (base : Word) (s : State) : List Event :=
  [(addr base 13, [(s.sp + 56, 8)], []), (addr base 14, [], []),
   (addr base 15, [(lossReadAddress s, 8)], []), (addr base 16, [], []),
   (addr base 17, [], []), (addr base 18, [], []),
   (addr base 19, [], []), (addr base 20, [], [])]

structure LossStepEntry (base : Word) (s : State) : Prop where
  image : HasImage base s.mem
  pc : s.pc = addr base 13
  running : s.status = .Running
  stackAligned : s.sp.toNat % 16 = 0
  spaceIndex : (ptr s 20).toNat < 3
  slotReadable : s.mem.canRead (s.sp + 56) 8 = true
  lossReadable : s.mem.canRead (lossReadAddress s) 8 = true

def LossStepExpected : Prop :=
  ∀ base s, LossStepEntry base s →
    ∃ t, Retired (program base) s (lossStepTrace base s) t ∧
      t.pc = addr base (if (ptr s 20).toNat < 2 then 8 else 21) ∧
      t.status = .Running ∧ t.sp = s.sp ∧ t.mem = s.mem ∧
      ptr t 19 = ptr s 19 ∧ ptr t 20 = ptr s 20 + 1 ∧
      ptr t 21 = earlier (s.mem.read64 (lossReadAddress s)) (ptr s 21)


inductive Scan where | loss | probe

def Scan.start : Scan → Nat
  | .loss => 8
  | .probe => 41

def Scan.resume (scan : Scan) : Nat := scan.start + 5

structure LookupEntry (scan : Scan) (base : Word) (s : State) : Prop where
  timerImage : HasImage base s.mem
  calleeImage : Quic.Space.ARM64.HasImage (spaceBase base) s.mem
  pc : s.pc = addr base scan.start
  running : s.status = .Running
  validIndex : Quic.Space.Registered.validIndex (ptr s 20)
  stackAligned : s.sp.toNat % 16 = 0
  indexReadable : s.mem.canRead (s.sp + 48) 8 = true
  indexWritable : s.mem.canWrite (s.sp + 48) 8 = true
  outputWritable : s.mem.canWrite (s.sp + 56) 8 = true
  indexTimerCode : apart base (4 * words.length) (s.sp + 48) 8
  indexSpaceCode : apart (spaceBase base) 28 (s.sp + 48) 8
  outputSpaceCode : apart (spaceBase base) 28 (s.sp + 56) 8

def lookupTrace (scan : Scan) (base : Word) (s : State) : List Event :=
  [(addr base scan.start, [], []), (addr base (scan.start + 1), [], [(s.sp + 48, 8)]),
   (addr base (scan.start + 2), [], []), (addr base (scan.start + 3), [], []),
   (addr base (scan.start + 4), [], [])]

def lookupMemory (s : State) : Memory :=
  (s.mem.write64 (s.sp + 48) (ptr s 20)).write64 (s.sp + 56)
    (Quic.Space.Registered.result (ptr s 20))

def LookupExpected : Prop :=
  ∀ scan base s, LookupEntry scan base s →
    ∃ start ret,
      Retired (program base) s (lookupTrace scan base s) start ∧
      SpaceRun base start
        (spaceTrace (spaceBase base) start) ret ∧
      ret.pc = addr base scan.resume ∧ ret.status = .Running ∧ ret.sp = s.sp ∧
      ret.mem = lookupMemory s ∧ ptr ret 0 = 0 ∧
      ptr ret 19 = ptr s 19 ∧ ptr ret 20 = ptr s 20 ∧ ptr ret 21 = ptr s 21 ∧
      ptr ret 22 = ptr s 22

end Quic.SetLossTimer.RFC9002.ARM64
