import Expected.QuicDiscardSpaceRISCV64SpaceRaw
import Expected.QuicDiscardSpaceRISCV64SpaceRun
import Expected.QuicDiscardSpaceRISCV64SpaceEnv
import Expected.QuicDiscardSpaceRISCV64RecordRun
import Expected.QuicDiscardSpaceRISCV64RecordEnv
import Expected.QuicDiscardSpaceRISCV64FreeRun
import Expected.QuicDiscardSpaceRISCV64FreeEnv
import Expected.QuicDiscardSpaceRISCV64TimerRun
import Expected.QuicDiscardSpaceRISCV64TimerEnv
import Expected.QuicStreamAckedRaw
noncomputable section

namespace Quic.DiscardSpace.Machine.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant)
open Quic.Put24.Contract (Load)
open Quic.DiscardSpace.Registered

variable {l : Load .linuxRV}

structure Deployment (l : Load .linuxRV) (a : Invocation) where
  calls : Children l
  timer : TimerPlacement calls
  space : SpaceEnv a calls

structure Ready (l : Load .linuxRV) (a : Invocation) (z : Deployment l a) : Prop where
  loaded : Loaded l a

  records : RecordEnv a z.calls
  free : FreeEnv a z.calls
  timer : TimerEnv a z.timer
  present : ∀ r ∈ [.x12, .x13, .x14, .x15, .x16, .x17, .x18, .x21, .x22, .x23, .x24, .x8, .x9, .x19, .x20, .x26, .x27], (a.initial.regs.get? r).isSome

def pcOf (s : RAMMachine) : Option Address := s.regs.get? .PC
def linkOf (s : RAMMachine) : Option Address := s.regs.get? .x1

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

variable (a : Invocation) (z : Deployment l a)

def executeAt (k : Option Site) (s t : RAMMachine) : Prop :=
  match k with
  | none => ∃ ev, Steps (buffers a).entry [ev] s t
  | some .space => spaceRaw s t
  | some .records => recordRaw a z.calls s t
  | some .tx => freeRaw z.calls .send s t
  | some .rx => freeRaw z.calls .receive s t
  | some .timer => timerRaw z.calls s t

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
  | records {s t es} (site : place a z (some .records) s)
      (run : RecordRun a z.calls s es t) : Walk s [.records es] t
  | release {s t es} {k : BufferKind} (site : place a z (some k.site) s)
      (run : FreeRun z.calls k s es t)
      (unique : ∀ v, freeRaw z.calls k s v → t = v) : Walk s [.release k es] t
  | timer {s t es} (site : place a z (some .timer) s)
      (run : TimerRun z.calls s es t) : Walk s [.timer es] t

def Checked (log : History) (t : RAMMachine) := Walk a z a.initial log t

end Quic.DiscardSpace.Machine.RISCV64
