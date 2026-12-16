import Expected.QuicStreamAckedARM64MoveRun
import Expected.QuicStreamAckedARM64LossRun
import Expected.QuicStreamAckedARM64Route
import Expected.QuicStreamAckedOutcome

namespace Quic.StreamAcked.ARM64

open Arm64
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)
open Quic.StreamAcked.Registered

variable {os : OS} {l : Load os.profile} {d : Children l}

structure Deployment (l : Load os.profile) (a : Invocation os) where
  children : Children l
  engines : Engines children (buffers a)
  recovery : Recovery children (buffers a) (lossOffset a)

structure Ready (l : Load os.profile) (a : Invocation os) (z : Deployment l a) : Prop where
  loaded : Loaded l a
  insert : InsertEnv a z.children
  advance : MoveEnv a z.engines
  loss : LossEnv a z.children

structure History where
  lead : List Part
  advance : List Event
  setup : List Part
  retry : List RetryEvent
  exit : List Part

def History.count (h : History) :=
  h.lead.length + h.advance.length + h.setup.length + h.retry.length + h.exit.length

inductive Checked (a : Invocation os) (z : Deployment l a) : History → State → Prop where
  | skipped {xs t} (prefixRun : Route a z.children xs a.initial t) :
      Checked a z ⟨xs,[],[],[],[]⟩ t
  | plain {xs ys es s u t}
      (i : StreamAdvance.Registered.Input (bytes s.mem) (moveArgs a z.engines false s))
      (prefixRun : Route a z.children xs a.initial s)
      (move : MoveRun a z.engines false s i es u)
      (suffixRun : Route a z.children ys u t) :
      Checked a z ⟨xs,es,[],[],ys⟩ t
  | omitted {xs ys ms es fs s u v w t}
      (i : StreamAdvance.Registered.Input (bytes s.mem) (moveArgs a z.engines true s))
      (c : StreamLoss.ARM64.Call (platform os))
      (prefixRun : Route a z.children xs a.initial s)
      (move : MoveRun a z.engines true s i es u)
      (middle : Route a z.children ms u v)
      (loss : LossRun a z.recovery v c fs w)
      (suffixRun : Route a z.children ys w t) :
      Checked a z ⟨xs,es,ms,fs,ys⟩ t

end Quic.StreamAcked.ARM64
