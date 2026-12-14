import Expected.QuicSetLossTimerRFCARM64

namespace Quic.SetLossTimer.RFC9002.ARM64

open Arm64
open Quic.SetLossTimer.ARM64 (Event observe)
open Quic.PTOPeriod (apart)
open Quic.PTOPeriod.ARM64 (addr ptr)

def timerWordAddress (s : State) : Word := ptr s 19 + lossTimerOffset

def finishTrace (base : Word) (s : State) : List Event :=
  [(addr base 107, [], [(timerWordAddress s, 8)]), (addr base 108, [], []),
   (addr base 109, [(s.sp + 32, 16)], []), (addr base 110, [(s.sp + 16, 16)], []),
   (addr base 111, [(s.sp, 16)], []), (addr base 112, [], [])]

structure FinishEntry (base : Word) (s : State) : Prop where
  image : HasImage base s.mem
  pc : s.pc = addr base 107
  running : s.status = .Running
  stackAligned : s.sp.toNat % 16 = 0
  writable : s.mem.canWrite (timerWordAddress s) 8 = true
  codeSeparate : apart base (4 * words.length) (timerWordAddress s) 8
  frameSeparate : apart s.sp 80 (timerWordAddress s) 8
  slotsReadable : ∀ i : Fin 6, s.mem.canRead (s.sp + BitVec.ofNat 64 (8 * i)) 8 = true

def FinishExpected : Prop :=
  ∀ base s, FinishEntry base s →
    ∃ t, Retired (program base) s (finishTrace base s) t ∧
      t.mem = s.mem.write64 (timerWordAddress s) (ptr s 21) ∧
      t.pc = s.mem.read64 (s.sp + 8) ∧ t.status = .Running ∧ t.sp = s.sp + 80 ∧ ptr t 0 = 0 ∧
      ptr t 29 = s.mem.read64 s.sp ∧ ptr t 30 = s.mem.read64 (s.sp + 8) ∧
      ptr t 19 = s.mem.read64 (s.sp + 16) ∧ ptr t 20 = s.mem.read64 (s.sp + 24) ∧
      ptr t 21 = s.mem.read64 (s.sp + 32) ∧ ptr t 22 = s.mem.read64 (s.sp + 40) ∧
      (∀ i : BitVec 5, 23 ≤ i.toNat → i.toNat < 29 → ptr t i = ptr s i) ∧
      (Quic.PTOPeriod.ARM64.ambient t).writeReg64 .sp s.sp = Quic.PTOPeriod.ARM64.ambient s

end Quic.SetLossTimer.RFC9002.ARM64
