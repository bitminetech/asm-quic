import Expected.QuicSetLossTimerRFCARM64ProbeIteration
import Expected.QuicSetLossTimerRFCARM64ProbeAccess
import Expected.QuicSetLossTimerRFCARM64LossSchedule

namespace Quic.SetLossTimer.RFC9002.ARM64

open Arm64
open Quic.SetLossTimer.ARM64 (Event observe)
open Quic.PTOPeriodUncapped (smoothOffset varianceOffset delayOffset countOffset result basePeriod backoff)
open Quic.PTOPeriod.ARM64 (addr ptr eventAt)

def publicRouteTrace (base conn : Word) (w : Quic.PTOPeriodUncapped.PublicWords) : List Quic.PTOPeriod.Event :=
  [eventAt base 11, eventAt base 12, eventAt base 13, eventAt base 14] ++
    if w.space = 2 then
      [(addr base 15, some (conn + delayOffset, 8), none), eventAt base 16, eventAt base 17]
    else []

def publicSuccessTrace (base conn input output : Word) (w : Quic.PTOPeriodUncapped.PublicWords) : List Quic.PTOPeriod.Event :=
  [(addr base 0, some (input, 8), none), eventAt base 1, eventAt base 2,
   (addr base 3, some (conn + varianceOffset, 8), none),
   eventAt base 4, eventAt base 5, eventAt base 6, eventAt base 7, eventAt base 8,
   eventAt base 9, (addr base 10, some (conn + smoothOffset, 8), none)] ++
  publicRouteTrace base conn w ++
  ((addr base 18, some (conn + countOffset, 8), none) ::
    ([19, 20, 21, 22, 23, 24, 25].map (eventAt base)) ++
    [(addr base 26, none, some (output, 8)), eventAt base 27, eventAt base 28])

def publicOverflowTrace (base conn input : Word) (w : Quic.PTOPeriodUncapped.PublicWords) : List Quic.PTOPeriod.Event :=
  let spread := basePeriod w.variance
  let smooth := spread + w.smooth
  let total := smooth + if w.space = 2 then w.delay else 0
  let headEvents := [(addr base 0, some (input, 8), none), eventAt base 1, eventAt base 2,
    (addr base 3, some (conn + varianceOffset, 8), none), eventAt base 4, eventAt base 5]
  let longer := headEvents ++ [eventAt base 6, eventAt base 7, eventAt base 8, eventAt base 9,
    (addr base 10, some (conn + smoothOffset, 8), none)]
  let exit := [eventAt base 29, eventAt base 30]
  if w.variance >>> (62 : Nat) ≠ 0 then headEvents ++ exit
  else if smooth.toNat < spread.toNat then longer ++ [eventAt base 11, eventAt base 12] ++ exit
  else if total.toNat < smooth.toNat then longer ++ publicRouteTrace base conn w ++ exit
  else longer ++ publicRouteTrace base conn w ++
    ((addr base 18, some (conn + countOffset, 8), none) ::
     ((if 64 ≤ backoff w.count then [19, 20, 21] else [19, 20, 21, 22, 23, 24, 25]).map
       (eventAt base)) ++ exit)

def publicInvalidTrace (base input : Word) : List Quic.PTOPeriod.Event :=
  [(addr base 0, some (input, 8), none), eventAt base 1, eventAt base 2, eventAt base 29, eventAt base 30]

def publicFullTrace (base conn input output : Word) (w : Quic.PTOPeriodUncapped.PublicWords) : List Quic.PTOPeriod.Event :=
  if 2 < w.space.toNat then publicInvalidTrace base input
  else if (result w).1 = 0 then publicSuccessTrace base conn input output w
  else publicOverflowTrace base conn input w

def publicEligibility (base sp conn packet flight index flags : Word) : List Event :=
  [(addr base 46, [(sp + 56, 8)], []), (addr base 47, [], []),
   (addr base 48, [], []), (addr base 49, [(packet + spaceFlightOffset, 8)], []),
   (addr base 50, [], [])] ++
  (if flight = 0#64 then [] else
    [(addr base 51, [], []), (addr base 52, [], [])] ++
    (if index = 2#64 then
      [(addr base 53, [(conn + flagsOffset, 8)], []), (addr base 54, [], []),
       (addr base 55, [], [])]
    else []) ++
    (if flight ≠ 0#64 ∧ (index = 2#64 → flags &&& 8#64 ≠ 0#64) then
      [(addr base 56, [], []), (addr base 57, [], [])] else []))

def publicPeriodCall (path : ProbeCall) (base sp : Word) : List Event :=
  [(addr base path.first, [], [(sp + 48, 8)]),
   (addr base (path.first + 1), [], []), (addr base (path.first + 2), [], []),
   (addr base (path.first + 3), [], [])]

def publicPeriodReturn (path : ProbeCall) (base sp status : Word) : List Event :=
  let k := path.resume
  (addr base k, [], []) ::
    if status = 0 then
      [(addr base (k + 1), [(sp + 56, 8)], []), (addr base (k + 2), [], [])]
    else [(addr base (k + 3), [], [])]

def publicOrigin (path : ProbeCall) (base sp origin : Word) : List Event :=
  match path with
  | .inFlight => [(addr base 66, [(origin, 8)], [])]
  | .antiDeadlock => [(addr base 99, [(sp + 64, 8)], []), (addr base 100, [(origin, 8)], [])]

def publicProbeCompute (path : ProbeCall) (base sp conn origin originValue : Word)
    (input : Quic.PTOPeriodUncapped.PublicWords) : List Event :=
  publicPeriodCall path base sp ++
    (publicFullTrace (ptoBase base) conn (sp + 48) (sp + 56) input).map asEvent ++
    publicPeriodReturn path base sp (result input).1 ++
    publicOrigin path base sp origin ++
    computedDeadlineTrace path base originValue ((result input).2.getD unset)

def publicProbeIteration (base : Word) (s : State) : List Event :=
  let packet := probeSpace s
  let flags := s.mem.read64 (ptr s 19 + flagsOffset)
  let flight := s.mem.read64 (packet + spaceFlightOffset)
  let sent := packet + spaceSentOffset
  publicLookup .probe base s.sp ++ stackSpaceTrace base s.sp ++
    publicEligibility base s.sp (ptr s 19) packet flight (ptr s 20) flags ++
  if probeCanRun s then
    publicProbeCompute .inFlight base s.sp (ptr s 19) sent (s.mem.read64 sent) (probeWord s) ++
      ([72,73,74,75,76].map fun n => (addr base n, [], []))
  else [74,75,76].map fun n => (addr base n, [], [])

def ProbeIterationScheduleExpected : Prop :=
  ∀ base s, ProbeIterationEntry base s →
    ∃ t, LinkedFetched base s (publicProbeIteration base s) t ∧
      (publicProbeIteration base s).length ≤ 71 ∧
      t.pc = addr base (if (ptr s 20).toNat < 2 then 41 else 77) ∧
      t.status = .Running ∧ t.sp = s.sp ∧
      ptr t 19 = ptr s 19 ∧ ptr t 20 = ptr s 20 + 1 ∧
      ptr t 21 = probeIterationCandidate s ∧ t.mem = probeIterationMemory s ∧ ptr t 22 = probeSpace s

end Quic.SetLossTimer.RFC9002.ARM64
