import Expected.QuicDetectLossEffect

namespace Quic.DetectLoss

abbrev Word := BitVec 64

def unset : Word := -1

def wordMaximum (a b : Word) : Word :=
  if b.toNat < a.toNat then a else b

def wordDelay (latest smooth : Word) : Word :=
  let rtt := wordMaximum latest smooth
  let scaled := rtt + (rtt >>> 3)
  if scaled.toNat < rtt.toNat then unset
  else wordMaximum scaled 1000

/-- Produces the sentinel whenever no finite send time can satisfy the age test. -/
def wordCutoff (now delay : Word) : Word :=
  if delay.toNat ≤ now.toNat then now - delay else unset

structure SpanSweep where
  earliest : Nat
  last : Nat
  best : Nat

def scanNewestAck (batch : List HistoryEntry) (seed : Nat) : Nat :=
  batch.foldl (fun last p => if p.acknowledged then p.timeSent else last) seed

def beforeTime (time : Nat) (p : HistoryEntry) : Bool :=
  decide (p.timeSent < time)

/-- The detector carries only the unread suffix, prior span endpoints, and
maximum span. Each iteration spends the eligible prefix of the unread history. -/
def cursorStep (state : List HistoryEntry × Option SpanSweep) (current : Nat) :
    List HistoryEntry × Option SpanSweep :=
  let batch := state.1.takeWhile (beforeTime current)
  let pending := state.1.dropWhile (beforeTime current)
  let crossed := scanNewestAck batch 0
  let span := match state.2 with
    | none => ⟨current, current, 0⟩
    | some prior =>
        let earliest := if crossed = 0 then prior.earliest
          else if prior.last = crossed then prior.last else current
        ⟨earliest, current, max prior.best (current - earliest)⟩
  (pending, some span)

def prefixCursor (input : Expected.Input) (index : Nat) : List HistoryEntry × Option SpanSweep :=
  let lost := (prefixResult input index).lost
  match input.firstRTT with
  | none => (input.history, none)
  | some first =>
    let endpoints := lost.filter (fun p => p.ackEliciting && decide (first < p.timeSent))
    (endpoints.map Packet.timeSent).foldl cursorStep (input.history, none)

def bestSpan (s : Option SpanSweep) : Nat :=
  match s with
  | none => 0
  | some sweep => sweep.best

namespace Registered

def latestW (x : Expected.Input) := BitVec.ofNat 64 x.latestRTT
def smoothW (x : Expected.Input) := BitVec.ofNat 64 x.smoothedRTT
def clockW (x : Expected.Input) := BitVec.ofNat 64 x.now
def maxW (x : Expected.Input) := wordMaximum (latestW x) (smoothW x)
def scaledW (x : Expected.Input) := maxW x + (maxW x >>> 3)
def delayW (x : Expected.Input) := wordDelay (latestW x) (smoothW x)
def cutoffW (x : Expected.Input) := wordCutoff (clockW x) (delayW x)

def latestLossW (x : Expected.Input) (i : Nat) :=
  BitVec.ofNat 64 (latestInFlightLoss (prefixResult x i).lost)

def earliestW (s : Option SpanSweep) := BitVec.ofNat 64 ((s.map SpanSweep.earliest).getD 0)
def lastW (s : Option SpanSweep) := BitVec.ofNat 64 ((s.map SpanSweep.last).getD 0)
def bestW (s : Option SpanSweep) := BitVec.ofNat 64 (bestSpan s)

def deadlineW (x : Expected.Input) (i : Nat) := BitVec.ofNat 64 (deadline x i)

def crossed (rows : List HistoryEntry) (now : Nat) :=
  scanNewestAck (rows.takeWhile (fun row => decide (row.timeSent < now))) 0

def startTime (s : Option SpanSweep) (bar now : Nat) :=
  match s with
  | none => now
  | some old => if bar = 0 then old.earliest else if old.last = bar then old.last else now

def stagedSpan (s : Option SpanSweep) (bar now : Nat) : SpanSweep :=
  ⟨startTime s bar now,now,bestSpan s⟩

end Registered
end Quic.DetectLoss
