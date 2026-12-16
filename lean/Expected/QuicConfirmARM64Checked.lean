import Expected.QuicConfirmARM64FreeRun
import Expected.QuicConfirmARM64FreeEnv
import Expected.QuicConfirmARM64DiscardEnv
import Expected.QuicStreamAckedRaw

namespace Quic.Confirm.Machine.ARM64

open Arm64
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)
open Quic.Confirm.Registered

variable {os : OS} {l : Load os.profile}

structure Deployment (l : Load os.profile) (a : Invocation os) where
  calls : Children l
  discard : DiscardPlacement calls

structure Ready (l : Load os.profile) (a : Invocation os) (z : Deployment l a) : Prop where
  loaded : Loaded l a
  discard : DiscardEnv a z.discard
  release : FreeEnv a z.calls

def pcOf (s : State) : Option Address := some s.pc
def linkOf (s : State) : Option Address := some (reg s 30)

inductive Piece where
  | block (es : List Event)
  | release (es : List Event)
  | discard (es : DiscardSpace.Machine.ARM64.History)

def Piece.count : Piece → Nat
  | .block es | .release es => es.length
  | .discard es => DiscardSpace.Machine.ARM64.count es

abbrev History := List Piece
def count (log : History) := (log.map Piece.count).sum

variable (a : Invocation os) (z : Deployment l a)

def executeAt (k : Option Site) (s t : State) : Prop :=
  match k with
  | none => ∃ ev, Steps (buffers a).entry [ev] s t
  | some .tls => freeRaw z.calls s t
  | some .discard => discardRaw a z.discard s t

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
  | discard {s t es} (site : place a z (some .discard) s)
      (run : DiscardRun a z.discard s es t)
      (unique : ∀ v, discardRaw a z.discard s v → t = v) : Walk s [.discard es] t

  | release {s t es} (site : place a z (some .tls) s)
      (run : FreeRun z.calls s es t)
      (unique : ∀ v, freeRaw z.calls s v → t = v) : Walk s [.release es] t

def Checked (log : History) (t : State) := Walk a z a.initial log t

end Quic.Confirm.Machine.ARM64
