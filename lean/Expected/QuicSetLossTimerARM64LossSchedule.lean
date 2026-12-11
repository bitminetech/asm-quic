import Expected.QuicSetLossTimerARM64LossScan

namespace Quic.SetLossTimer.ARM64
open Arm64
open Quic.PTOPeriod.ARM64 (addr ptr)

def stackSpaceTrace (base sp : Word) : List Event :=
  [(spaceBase base, [(sp + 48, 8)], []), (spaceBase base + 4, [], []),
   (spaceBase base + 8, [], []), (spaceBase base + 12, [], []),
   (spaceBase base + 16, [], [(sp + 56, 8)]), (spaceBase base + 20, [], []),
   (spaceBase base + 24, [], [])]

def publicLossRead (base sp address : Word) : List Event :=
  [(addr base 13, [(sp + 56, 8)], []), (addr base 14, [], []),
   (addr base 15, [(address, 8)], []), (addr base 16, [], []),
   (addr base 17, [], []), (addr base 18, [], []),
   (addr base 19, [], []), (addr base 20, [], [])]

def publicLookup (scan : Scan) (base sp : Word) : List Event :=
  [(addr base scan.start, [], []), (addr base (scan.start+1), [], [(sp + 48, 8)]),
   (addr base (scan.start+2), [], []), (addr base (scan.start+3), [], []),
   (addr base (scan.start+4), [], [])]

def laterLossTrace (base sp conn index : Word) : List Event :=
  publicLookup .loss base sp ++ stackSpaceTrace base sp ++
    publicLossRead base sp (packetLossAddress conn index)

def lossScanTrace (base : Word) (s : State) : List Event :=
  prefixTrace base s ++ stackSpaceTrace base (frame s) ++
    publicLossRead base (frame s) (packetLossAddress (ptr s 0) 0) ++
    laterLossTrace base (frame s) (ptr s 0) 1 ++
    laterLossTrace base (frame s) (ptr s 0) 2

def LookupPointersExpected : Prop :=
  ∀ scan base s, LookupEntry scan base s →
    ∃ start ret,
      Fetched (program base) s (lookupTrace scan base s) start ∧
      Quic.Rd8.ARM64.Fetched (Quic.Space.ARM64.program (spaceBase base)) start
        (spaceTrace (spaceBase base) start) ret ∧
      ret.pc = addr base scan.resume ∧ ret.status = .Running ∧ ret.sp = s.sp ∧
      ret.mem = lookupMemory s ∧ ptr ret 0 = 0 ∧
      ptr ret 19 = ptr s 19 ∧ ptr ret 20 = ptr s 20 ∧ ptr ret 21 = ptr s 21 ∧
      ptr ret 22 = ptr s 22 ∧
      ptr start 0 = s.sp + 48 ∧ ptr start 1 = s.sp + 56

def FirstSpacePointersExpected : Prop :=
  ∀ base s, FirstSpaceEntry base s →
    ∃ start ret,
      Fetched (program base) s (prefixTrace base s) start ∧
      Quic.Rd8.ARM64.Fetched (Quic.Space.ARM64.program (spaceBase base)) start
        (spaceTrace (spaceBase base) start) ret ∧
      ret.pc = addr base 13 ∧ ret.status = .Running ∧ ret.sp = frame s ∧
      ptr ret 0 = 0 ∧ ptr ret 19 = ptr s 0 ∧ ptr ret 20 = 0 ∧ ptr ret 21 = unset ∧
      ret.mem = ((prefixStores s).foldl (fun m (a, v) => m.write64 a v) s.mem).write64
        (frame s + 56) 344 ∧
      ptr start 0 = frame s + 48 ∧ ptr start 1 = frame s + 56

def LossIterationScheduleExpected : Prop :=
  ∀ base s, LossIterationEntry base s →
    ∃ t, LinkedFetched base s (laterLossTrace base s.sp (ptr s 19) (ptr s 20)) t ∧
      t.pc = addr base (if (ptr s 20).toNat < 2 then 8 else 21) ∧
      t.status = .Running ∧ t.sp = s.sp ∧ t.mem = lookupMemory s ∧
      ptr t 19 = ptr s 19 ∧ ptr t 20 = ptr s 20 + 1 ∧
      ptr t 21 = earlier (s.mem.read64 (lossAt s)) (ptr s 21)

def LossScanScheduleExpected : Prop :=
  ∀ base s, LossScanEntry base s →
    let fields := (recovery s.mem.read64 (ptr s 0) (ptr s 1)).space
    let minimum := earlier (fields .application).lossTime
      (earlier (fields .handshake).lossTime (fields .initial).lossTime)
    ∃ t, LinkedFetched base s (lossScanTrace base s) t ∧
      t.pc = addr base 21 ∧ t.status = .Running ∧ t.sp = frame s ∧
      ptr t 19 = ptr s 0 ∧ ptr t 20 = 3 ∧ ptr t 21 = minimum ∧
      t.mem = applyStackWords s (initialSpaceWords s ++ stackWords s 1 ++ stackWords s 2)

end Quic.SetLossTimer.ARM64
