import Expected.QuicDetectLossStorage
import Expected.QuicDetectLossRISCV64SpaceRaw
import Expected.QuicDetectLossRISCV64SpaceEnv
import Expected.QuicDetectLossRISCV64RecordRaw
import Expected.QuicDetectLossRISCV64RecordEnv
import Expected.QuicDetectLossRISCV64RetireEnv
import Expected.QuicDetectLossRISCV64CCEnv
import Expected.QuicDetectLossRISCV64PCEnv


noncomputable section

namespace Quic.DetectLoss.Machine.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant)
open Quic.Put24.Contract (Load)
open Quic.DetectLoss.Registered

variable {l : Load .linuxRV}

structure Deployment (l : Load .linuxRV) (a : Invocation) where
  calls : Children l
  retirement : RetireEnv a calls
  space : SpaceEnv a calls
  lookup : RecordEnv a calls
  pc : PCEnv a calls

structure Ready (l : Load .linuxRV) (a : Invocation) (z : Deployment l a) : Prop where
  loaded : Loaded l a
  storage : Storage a.input
  scratch : ∀ r ∈ [.x12,.x13,.x14,.x15,.x16,.x17,.x18,.x21,.x22,.x23,.x24,.x8,.x9,.x19,.x20,.x26,.x27],
    (a.initial.regs.get? r).isSome
  image : RetireImage a z.calls
  cc : CCEnv a z.calls

def pcOf (s : RAMMachine) := RecordGone.RISCV64.pcOf s
def linkOf (s : RAMMachine) := RecordGone.RISCV64.linkOf s

inductive Piece where
  | block (es : List Event)
  | space (es : List Space.Registered.TraceEvent)
  | record (es : List RecordAt.Registered.TraceEvent)
  | retire (log : RecordGone.RISCV64.History)
  | congestion (es : List CCLost.TraceEvent)
  | persistent (es : List CCLost.TraceEvent)

def Piece.count : Piece → Nat
  | .block es => es.length
  | .space es => es.length
  | .record es => es.length
  | .retire log => log.count
  | .congestion es => es.length
  | .persistent es => es.length

abbrev History := List Piece
def count (log : History) := (log.map Piece.count).sum

variable (a : Invocation) (z : Deployment l a)

def executeAt (k : Option Site) (s t : RAMMachine) : Prop :=
  match k with
  | none => ∃ ev, Steps (buffers a).entry [ev] s t
  | some .space => spaceRaw s t
  | some .record => recordRaw s t
  | some .retire => retireRaw z.retirement s t
  | some .congestion => ccRaw (z.calls.load .congestion) s t
  | some .persistent => pcRaw (z.calls.load .persistent) s t

def place (k : Option Site) (s : RAMMachine) :=
  Location (buffers a) z.calls (pcOf s) (linkOf s) k

def stepAt (s t : RAMMachine) := ∃ k, place a z k s ∧ executeAt a z k s t

def rawReturn (t : RAMMachine) :=
  StreamAcked.Registered.Path (stepAt a z) a.initial t ∧ pcOf t = some (buffers a).ret

structure Segment (es : List Event) (s t : RAMMachine) : Prop where
  steps : Steps (buffers a).entry es s t
  safe : ∀ ev ∈ es, allowed .linuxRV (buffers a) ev

inductive Walk : RAMMachine → History → RAMMachine → Prop where
  | stop (s) : Walk s [] s
  | join {s u t xs ys} (first : Walk s xs u) (rest : Walk u ys t) : Walk s (xs ++ ys) t
  | block {s t es} (segment : Segment a es s t) : Walk s [.block es] t
  | space {s t es} (site : place a z (some .space) s)
      (run : SpaceRun a (z.calls.load .space) s es t) : Walk s [.space es] t
  | record {s t es} (site : place a z (some .record) s)
      (run : RecordRun a (z.calls.load .record) s es t) : Walk s [.record es] t
  | retire {s t es} (site : place a z (some .retire) s)
      (run : RetireRun z.retirement s es t) : Walk s [.retire es] t
  | congestion {s t es} (site : place a z (some .congestion) s)
      (run : CCRun a (z.calls.load .congestion) s es t) : Walk s [.congestion es] t
  | persistent {s t es} (site : place a z (some .persistent) s)
      (run : PCRun a (z.calls.load .persistent) s es t) : Walk s [.persistent es] t

def Checked (log : History) (t : RAMMachine) := Walk a z a.initial log t

end Quic.DetectLoss.Machine.RISCV64
