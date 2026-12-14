import Expected.QuicSetLossTimerRFCARM64LossIteration

namespace Quic.SetLossTimer.RFC9002.ARM64

open Arm64
open Quic.SetLossTimer.ARM64 (Event observe)
open Quic.PTOPeriod (apart connectionSize)
open Quic.PTOPeriod.ARM64 (addr ptr)

def stackWords (s : State) (i : Word) : List (Word × Word) :=
  [(frame s + 48, i), (frame s + 56, Quic.Space.Registered.result i)]

def packetLossAddress (conn index : Word) : Word :=
  conn + Quic.Space.Registered.result index + spaceLossOffset

def initialSpaceWords (s : State) : List (Word × Word) :=
  prefixStores s ++ [(frame s + 56, 344)]

def applyStackWords (s : State) (writes : List (Word × Word)) : Memory :=
  writes.foldl (fun m (p, v) => m.write64 p v) s.mem

structure LossScanEntry (base : Word) (s : State) extends FirstSpaceEntry base s where
  connectionSeparate : apart (ptr s 0) connectionSize (frame s) 80
  slotOutputRead : s.mem.canRead (frame s + 56) 8 = true
  lossRead : ∀ i : Fin 3, s.mem.canRead (packetLossAddress (ptr s 0) (BitVec.ofNat 64 i)) 8 = true

def LossScanExpected : Prop :=
  ∀ base s, LossScanEntry base s →
    let fields := (recovery s.mem.read64 (ptr s 0) (ptr s 1)).space
    let minimum := earlier (fields .application).lossTime
      (earlier (fields .handshake).lossTime (fields .initial).lossTime)
    ∃ trace t, LinkedFetched base s trace t ∧ trace.length = 68 ∧
      t.pc = addr base 21 ∧ t.status = .Running ∧ t.sp = frame s ∧
      ptr t 19 = ptr s 0 ∧ ptr t 20 = 3 ∧ ptr t 21 = minimum ∧
      t.mem = applyStackWords s (initialSpaceWords s ++ stackWords s 1 ++ stackWords s 2)

end Quic.SetLossTimer.RFC9002.ARM64
