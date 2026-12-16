import Expected.QuicConfirmX86FreeRun
import Expected.QuicConfirmX86FreeEnv
import Expected.QuicConfirmX86DiscardEnv
import Expected.QuicStreamAckedRaw

namespace Quic.Confirm.Machine.X86_64

open X86
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event)
open Quic.Put24.Contract (Load Profile)
open Quic.Confirm.Registered

open Quic.HeapFree.Registered (inside)

variable {os : OS} {l : Load os.profile}

structure Deployment (l : Load os.profile) (a : Invocation os) where
  calls : Children l
  discard : DiscardPlacement calls

structure Ready (l : Load os.profile) (a : Invocation os) (z : Deployment l a) : Prop where
  loaded : Loaded l a
  discard : DiscardEnv a z.discard
  release : FreeEnv a z.calls
  targets : ∀ k : Site, canonical ((buffers a).entry + BitVec.ofNat 64 (k.target .linuxX86)) = true

def pcOf (s : Cpu) : Option Address := some s.rip
def linkOf (s : Cpu) : Option Address := some (s.mem.readSize .q s.regs.rsp)

inductive Piece where
  | block (es : List Event)
  | release (es : List Event)
  | discard (es : DiscardSpace.Machine.X86_64.History)

def Piece.count : Piece → Nat
  | .block es | .release es => es.length
  | .discard es => DiscardSpace.Machine.X86_64.count es

abbrev History := List Piece
def count (log : History) := (log.map Piece.count).sum

variable (a : Invocation os) (z : Deployment l a)

def executeAt (k : Option Site) (s t : Cpu) : Prop :=
  match k with
  | none => ∃ ev, Steps (buffers a).entry [ev] s t
  | some .tls => freeRaw z.calls s t
  | some .discard => discardRaw a z.discard s t

def place (k : Option Site) (s : Cpu) :=
  Location (buffers a) z.calls (pcOf s) (linkOf s) k

def stepAt (s t : Cpu) := ∃ k, place a z k s ∧ executeAt a z k s t

def rawReturn (t : Cpu) :=
  StreamAcked.Registered.Path (stepAt a z) a.initial t ∧ pcOf t = some (buffers a).ret

structure Segment (es : List Event) (s t : Cpu) : Prop where
  steps : Steps (buffers a).entry es s t
  safe : ∀ ev ∈ es, allowed os.profile (buffers a) ev

inductive Walk : Cpu → History → Cpu → Prop where
  | stop (s) : Walk s [] s
  | join {s u t xs ys} (first : Walk s xs u) (rest : Walk u ys t) : Walk s (xs ++ ys) t
  | block {s t es} (segment : Segment a es s t) : Walk s [.block es] t
  | discard {s t es} (site : place a z (some .discard) s)
      (run : DiscardRun a z.discard s es t)
      (unique : ∀ v, discardRaw a z.discard s v → t = v) : Walk s [.discard es] t

  | release {s t es} (site : place a z (some .tls) s)
      (run : FreeRun z.calls s es t)
      (unique : ∀ v, freeRaw z.calls s v → t = v) : Walk s [.release es] t

def Checked (log : History) (t : Cpu) := Walk a z a.initial log t

end Quic.Confirm.Machine.X86_64
