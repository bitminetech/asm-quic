import Expected.QuicDiscardSpaceX86SpaceRaw
import Expected.QuicDiscardSpaceX86SpaceRun
import Expected.QuicDiscardSpaceX86SpaceEnv
import Expected.QuicDiscardSpaceX86RecordRun
import Expected.QuicDiscardSpaceX86RecordEnv
import Expected.QuicDiscardSpaceX86FreeRun
import Expected.QuicDiscardSpaceX86FreeEnv
import Expected.QuicDiscardSpaceX86TimerRun
import Expected.QuicDiscardSpaceX86TimerEnv
import Expected.QuicStreamAckedRaw
namespace Quic.DiscardSpace.Machine.X86_64

open X86
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event)
open Quic.Put24.Contract (Load Profile)
open Quic.DiscardSpace.Registered

variable {os : OS} {l : Load os.profile}

structure Deployment (l : Load os.profile) (a : Invocation os) where
  calls : Children l
  timer : TimerPlacement calls

structure Ready (l : Load os.profile) (a : Invocation os) (z : Deployment l a) : Prop where
  loaded : Loaded l a
  space : SpaceEnv a z.calls
  records : RecordEnv a z.calls
  free : FreeEnv a z.calls
  timer : TimerEnv a z.timer
  targets : ∀ k : Site, canonical ((buffers a).entry + BitVec.ofNat 64 (k.target .linuxX86)) = true

def pcOf (s : Cpu) : Option Address := some s.rip
def linkOf (s : Cpu) : Option Address := some (s.mem.readSize .q s.regs.rsp)

inductive Piece where
  | block (es : List Event)
  | space (es : List Space.Registered.TraceEvent)
  | records (es : List RecordEvent)
  | release (k : BufferKind) (es : List Event)
  | timer (es : List TimerEvent)

def Piece.count : Piece → Nat
  | .block es => es.length
  | .space es => es.length
  | .records es => es.length
  | .release _ es => es.length
  | .timer es => es.length

abbrev History := List Piece
def count (log : History) := (log.map Piece.count).sum

variable (a : Invocation os) (z : Deployment l a)

def executeAt (k : Option Site) (s t : Cpu) : Prop :=
  match k with
  | none => ∃ ev, Steps (buffers a).entry [ev] s t
  | some .space => spaceRaw (z.calls.load .space) s t
  | some .records => recordRaw a z.calls s t
  | some .tx => freeRaw z.calls .send s t
  | some .rx => freeRaw z.calls .receive s t
  | some .timer => timerRaw z.calls s t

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
  | space {s t es} (site : place a z (some .space) s)
      (run : SpaceRun (z.calls.load .space) s es t) : Walk s [.space es] t
  | records {s t es} (site : place a z (some .records) s)
      (run : RecordRun a z.calls s es t) : Walk s [.records es] t
  | release {s t es} {k : BufferKind} (site : place a z (some k.site) s)
      (run : FreeRun z.calls k s es t)
      (unique : ∀ v, freeRaw z.calls k s v → t = v) : Walk s [.release k es] t
  | timer {s t es} (site : place a z (some .timer) s)
      (run : TimerRun z.calls s es t) : Walk s [.timer es] t

def Checked (log : History) (t : Cpu) := Walk a z a.initial log t

end Quic.DiscardSpace.Machine.X86_64
