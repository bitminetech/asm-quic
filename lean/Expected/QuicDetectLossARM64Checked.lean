import Expected.QuicDetectLossStorage
import Expected.QuicDetectLossARM64SpaceRaw
import Expected.QuicDetectLossARM64SpaceEnv
import Expected.QuicDetectLossARM64RecordRaw
import Expected.QuicDetectLossARM64RecordEnv
import Expected.QuicDetectLossARM64RetireEnv
import Expected.QuicDetectLossARM64CCEnv
import Expected.QuicDetectLossARM64PCEnv


namespace Quic.DetectLoss.Machine.ARM64

open Arm64
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)
open Quic.DetectLoss.Registered

variable {os : OS} {l : Load os.profile}

structure Deployment (l : Load os.profile) (a : Invocation os) where
  calls : Children l
  retirement : RetireEnv a calls

structure Ready (l : Load os.profile) (a : Invocation os) (z : Deployment l a) : Prop where
  loaded : Loaded l a
  storage : Storage a.input
  space : SpaceEnv a z.calls
  lookup : RecordEnv a z.calls
  pc : PCEnv a z.calls
  image : RetireImage a z.calls
  cc : CCEnv a z.calls

def pcOf (s : State) := RecordGone.ARM64.pcOf s
def linkOf (s : State) := RecordGone.ARM64.linkOf s

inductive Piece where
  | block (es : List Event)
  | space (es : List Space.Registered.TraceEvent)
  | record (es : List RecordAt.Registered.TraceEvent)
  | retire (log : RecordGone.ARM64.History)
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

variable (a : Invocation os) (z : Deployment l a)

def executeAt (k : Option Site) (s t : State) : Prop :=
  match k with
  | none => ∃ ev, Steps (buffers a).entry [ev] s t
  | some .space => spaceRaw (z.calls.load .space) s t
  | some .record => recordRaw (z.calls.load .record) s t
  | some .retire => retireRaw z.retirement s t
  | some .congestion => ccRaw (z.calls.load .congestion) s t
  | some .persistent => pcRaw (z.calls.load .persistent) s t

def place (k : Option Site) (s : State) :=
  Location (buffers a) z.calls (pcOf s) (linkOf s) k

def stepAt (s t : State) := ∃ k, place a z k s ∧ executeAt a z k s t

def rawReturn (t : State) :=
  StreamAcked.Registered.Path (stepAt a z) a.initial t ∧ pcOf t = some (buffers a).ret

structure Segment (es : List Event) (s t : State) : Prop where
  steps : Steps (buffers a).entry es s t
  safe : ∀ ev ∈ es, allowed os.profile (buffers a) ev

inductive Walk : State → History → State → Prop where
  | stop (s) : Walk s [] s
  | join {s u t xs ys} (first : Walk s xs u) (rest : Walk u ys t) : Walk s (xs ++ ys) t
  | block {s t es} (segment : Segment a es s t) : Walk s [.block es] t
  | space {s t es} (site : place a z (some .space) s)
      (run : SpaceRun (z.calls.load .space) s es t) : Walk s [.space es] t
  | record {s t es} (site : place a z (some .record) s)
      (run : RecordRun (z.calls.load .record) s es t) : Walk s [.record es] t
  | retire {s t es} (site : place a z (some .retire) s)
      (run : RetireRun z.retirement s es t) : Walk s [.retire es] t
  | congestion {s t es} (site : place a z (some .congestion) s)
      (run : CCRun (z.calls.load .congestion) s es t) : Walk s [.congestion es] t
  | persistent {s t es} (site : place a z (some .persistent) s)
      (run : PCRun a (z.calls.load .persistent) s es t) : Walk s [.persistent es] t

def Checked (log : History) (t : State) := Walk a z a.initial log t

end Quic.DetectLoss.Machine.ARM64
