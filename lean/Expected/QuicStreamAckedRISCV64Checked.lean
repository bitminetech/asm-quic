import Expected.QuicStreamAckedRISCV64MoveRun
import Expected.QuicStreamAckedRISCV64LossRun
import Expected.QuicStreamAckedRISCV64Route
import Expected.QuicStreamAckedOutcome

noncomputable section

namespace Quic.StreamAcked.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant)
open Quic.Put24.Contract (Load)
open Quic.StreamAcked.Registered

variable {l : Load .linuxRV} {d : Children l}

structure Deployment (l : Load .linuxRV) (a : Invocation) where
  children : Children l
  engines : Engines children (buffers a)
  recovery : Recovery children (buffers a) (lossOffset a)

structure Ready (l : Load .linuxRV) (a : Invocation) (z : Deployment l a) : Prop where
  loaded : Loaded l a
  insert : InsertEnv a z.children
  advance : MoveEnv a z.engines
  loss : LossEnv a z.children
  temporaries : ∀ r ∈ [.x12,.x13,.x14,.x15,.x16,.x17,.x18,.x21,.x22,.x23,.x24],
    (a.initial.regs.get? r).isSome

structure History where
  lead : List Part
  advance : List Event
  setup : List Part
  retry : List RetryEvent
  exit : List Part

def History.count (h : History) :=
  h.lead.length + h.advance.length + h.setup.length + h.retry.length + h.exit.length

inductive Checked (a : Invocation) (z : Deployment l a) : History → RAMMachine → Prop where
  | skipped {xs t} (prefixRun : Route a z.children xs a.initial t) :
      Checked a z ⟨xs,[],[],[],[]⟩ t
  | plain {xs ys es s u t}
      (i : StreamAdvance.Registered.Input (mappedBytesView a.physical s) (moveArgs a z.engines false s))
      (prefixRun : Route a z.children xs a.initial s)
      (move : MoveRun a z.engines false s i es u)
      (suffixRun : Route a z.children ys u t) :
      Checked a z ⟨xs,es,[],[],ys⟩ t
  | omitted {xs ys ms es fs s u v w t}
      (i : StreamAdvance.Registered.Input (mappedBytesView a.physical s) (moveArgs a z.engines true s))
      (c : StreamLoss.RVBody.Call)
      (prefixRun : Route a z.children xs a.initial s)
      (move : MoveRun a z.engines true s i es u)
      (middle : Route a z.children ms u v)
      (loss : LossRun a z.recovery v c fs w)
      (suffixRun : Route a z.children ys w t) :
      Checked a z ⟨xs,es,ms,fs,ys⟩ t

end Quic.StreamAcked.RISCV64
