import Expected.QuicRecordGoneResident
import Expected.QuicRecordGoneARM64SpaceRaw
import Expected.QuicRecordGoneARM64ChildEnv

namespace Quic.RecordGone.ARM64

open Arm64
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)
open Quic.RecordGone.Registered

variable {os : OS} {l : Load os.profile}

structure Deployment (l : Load os.profile) (a : Invocation os) where
  calls : Children l
  handlers : HandlerEnv a calls

structure Ready (l : Load os.profile) (a : Invocation os) (z : Deployment l a) : Prop where
  loaded : Loaded l a
  ring : Resident a.input
  space : SpaceEnv a z.calls
  ack : AckImage a z.calls
  loss : LossImage a z.calls

def pcOf (s : State) := RefAcked.ARM64.pcOf s
def linkOf (s : State) := RefAcked.ARM64.linkOf s

inductive PrefixLog where
  | direct (xs : List Event)
  | counted (xs : List Event) (ps : List Space.Registered.TraceEvent) (ys : List Event)

def PrefixLog.count : PrefixLog → Nat
  | .direct xs => xs.length
  | .counted xs ps ys => xs.length + ps.length + ys.length

inductive FrameLog where
  | ack (xs : List Event) (child : RefAcked.ARM64.History) (ys : List Event)
  | loss (xs : List Event) (child : RefLost.ARM64.History) (ys : List Event)

def FrameLog.count : FrameLog → Nat
  | .ack xs child ys => xs.length + child.count + ys.length
  | .loss xs child ys => xs.length + child.count + ys.length

structure History where
  start : PrefixLog
  rounds : List FrameLog
  exit : List Event

def History.count (h : History) :=
  h.start.count + (h.rounds.map FrameLog.count).sum + h.exit.length

variable (a : Invocation os) (z : Deployment l a)

def executeAt (k : Option Site) (s t : State) : Prop :=
  match k with
  | none => ∃ ev, Steps (buffers a).entry [ev] s t
  | some .space => spaceRaw (z.calls.load .space) s t
  | some .ack => ackRaw z.handlers s t
  | some .loss => lossRaw z.handlers s t

def place (k : Option Site) (s : State) :=
  Location (buffers a) z.calls (pcOf s) (linkOf s) k

def stepAt (s t : State) := ∃ k, place a z k s ∧ executeAt a z k s t

def rawReturn (t : State) :=
  StreamAcked.Registered.Path (stepAt a z) a.initial t ∧ pcOf t = some (buffers a).ret

structure Segment (es : List Event) (s t : State) : Prop where
  steps : Steps (buffers a).entry es s t
  safe : ∀ ev ∈ es, allowed os.profile (buffers a) ev

inductive PrefixRun : PrefixLog → State → Prop where
  | direct {xs t} (lead : Segment a xs a.initial t) : PrefixRun (.direct xs) t
  | counted {xs ps ys s u t} (lead : Segment a xs a.initial s)
      (site : place a z (some .space) s)
      (run : SpaceRun (z.calls.load .space) s ps u)
      (tail : Segment a ys u t) : PrefixRun (.counted xs ps ys) t

inductive FrameRun : State → FrameLog → State → Prop where
  | ack {xs log ys s u v t} (lead : Segment a xs s u)
      (site : place a z (some .ack) u) (run : AckRun z.handlers u log v)
      (tail : Segment a ys v t) : FrameRun s (.ack xs log ys) t
  | loss {xs log ys s u v t} (lead : Segment a xs s u)
      (site : place a z (some .loss) u) (run : LossRun z.handlers u log v)
      (tail : Segment a ys v t) : FrameRun s (.loss xs log ys) t

inductive Loop : State → List FrameLog → State → Prop where
  | stop (s) : Loop s [] s
  | step {s u t log logs} (run : FrameRun a z s log u) (tail : Loop u logs t) :
      Loop s (log :: logs) t

def Checked (log : History) (t : State) :=
  ∃ s u, PrefixRun a z log.start s ∧ Loop a z s log.rounds u ∧ Segment a log.exit u t

end Quic.RecordGone.ARM64