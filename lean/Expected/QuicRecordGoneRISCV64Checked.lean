import Expected.QuicRecordGoneResident
import Expected.QuicRecordGoneRISCV64SpaceRaw
import Expected.QuicRecordGoneRISCV64ChildEnv

noncomputable section

namespace Quic.RecordGone.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant)
open Quic.Put24.Contract (Load)
open Quic.RecordGone.Registered

variable {l : Load .linuxRV}

structure Deployment (l : Load .linuxRV) (a : Invocation) where
  calls : Children l
  handlers : HandlerEnv a calls
  space : SpaceEnv a calls

structure Ready (l : Load .linuxRV) (a : Invocation) (z : Deployment l a) : Prop where
  loaded : Loaded l a
  ring : Resident a.input
  scratch : ∀ r ∈ [.x12,.x13,.x14,.x15,.x16,.x17,.x18,.x21,.x22,.x23,.x24,.x8,.x9,.x19,.x20,.x26,.x27],
    (a.initial.regs.get? r).isSome
  ack : AckImage a z.calls
  loss : LossImage a z.calls

def pcOf (s : RAMMachine) := RefAcked.RISCV64.pcOf s
def linkOf (s : RAMMachine) := RefAcked.RISCV64.linkOf s

inductive PrefixLog where
  | direct (xs : List Event)
  | counted (xs : List Event) (ps : List Space.Registered.TraceEvent) (ys : List Event)

def PrefixLog.count : PrefixLog → Nat
  | .direct xs => xs.length
  | .counted xs ps ys => xs.length + ps.length + ys.length

inductive FrameLog where
  | ack (xs : List Event) (child : RefAcked.RISCV64.History) (ys : List Event)
  | loss (xs : List Event) (child : RefLost.RISCV64.History) (ys : List Event)

def FrameLog.count : FrameLog → Nat
  | .ack xs child ys => xs.length + child.count + ys.length
  | .loss xs child ys => xs.length + child.count + ys.length

structure History where
  start : PrefixLog
  rounds : List FrameLog
  exit : List Event

def History.count (h : History) :=
  h.start.count + (h.rounds.map FrameLog.count).sum + h.exit.length

variable (a : Invocation) (z : Deployment l a)

def executeAt (k : Option Site) (s t : RAMMachine) : Prop :=
  match k with
  | none => ∃ ev, Steps (buffers a).entry [ev] s t
  | some .space => spaceRaw s t
  | some .ack => ackRaw z.handlers s t
  | some .loss => lossRaw z.handlers s t

def place (k : Option Site) (s : RAMMachine) :=
  Location (buffers a) z.calls (pcOf s) (linkOf s) k

def stepAt (s t : RAMMachine) := ∃ k, place a z k s ∧ executeAt a z k s t

def rawReturn (t : RAMMachine) :=
  StreamAcked.Registered.Path (stepAt a z) a.initial t ∧ pcOf t = some (buffers a).ret

structure Segment (es : List Event) (s t : RAMMachine) : Prop where
  steps : Steps (buffers a).entry es s t
  safe : ∀ ev ∈ es, allowed .linuxRV (buffers a) ev

inductive PrefixRun : PrefixLog → RAMMachine → Prop where
  | direct {xs t} (lead : Segment a xs a.initial t) : PrefixRun (.direct xs) t
  | counted {xs ps ys s u t} (lead : Segment a xs a.initial s)
      (site : place a z (some .space) s)
      (run : SpaceRun a (z.calls.load .space) s ps u)
      (tail : Segment a ys u t) : PrefixRun (.counted xs ps ys) t

inductive FrameRun : RAMMachine → FrameLog → RAMMachine → Prop where
  | ack {xs log ys s u v t} (lead : Segment a xs s u)
      (site : place a z (some .ack) u) (run : AckRun z.handlers u log v)
      (tail : Segment a ys v t) : FrameRun s (.ack xs log ys) t
  | loss {xs log ys s u v t} (lead : Segment a xs s u)
      (site : place a z (some .loss) u) (run : LossRun z.handlers u log v)
      (tail : Segment a ys v t) : FrameRun s (.loss xs log ys) t

inductive Loop : RAMMachine → List FrameLog → RAMMachine → Prop where
  | stop (s) : Loop s [] s
  | step {s u t log logs} (run : FrameRun a z s log u) (tail : Loop u logs t) :
      Loop s (log :: logs) t

def Checked (log : History) (t : RAMMachine) :=
  ∃ s u, PrefixRun a z log.start s ∧ Loop a z s log.rounds u ∧ Segment a log.exit u t

end Quic.RecordGone.RISCV64