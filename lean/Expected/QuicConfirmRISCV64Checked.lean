import Expected.QuicConfirmRISCV64FreeRun
import Expected.QuicConfirmRISCV64FreeEnv
import Expected.QuicConfirmRISCV64DiscardEnv
import Expected.QuicStreamAckedRaw

noncomputable section
namespace Quic.Confirm.Machine.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant)
open Quic.Put24.Contract (Load)
open Quic.Confirm.Registered

variable {l : Load .linuxRV}

structure Deployment (l : Load .linuxRV) (a : Invocation) where
  calls : Children l
  discard : DiscardPlacement calls

structure Ready (l : Load .linuxRV) (a : Invocation) (z : Deployment l a) : Prop where
  loaded : Loaded l a
  discard : DiscardEnv a z.discard
  release : FreeEnv a z.calls
  present : ∀ r ∈ [.x12, .x13, .x14, .x15, .x16, .x17, .x18, .x21, .x22, .x23, .x24, .x8, .x9, .x19, .x20, .x26, .x27], (a.initial.regs.get? r).isSome

def pcOf (s : RAMMachine) : Option Address := s.regs.get? .PC
def linkOf (s : RAMMachine) : Option Address := s.regs.get? .x1

inductive Piece where
  | block (es : List Event)
  | release (es : List Event)
  | discard (es : DiscardSpace.Machine.RISCV64.History)

def Piece.count : Piece → Nat
  | .block es | .release es => es.length
  | .discard es => DiscardSpace.Machine.RISCV64.count es

abbrev History := List Piece
def count (log : History) := (log.map Piece.count).sum

variable (a : Invocation) (z : Deployment l a)

def executeAt (k : Option Site) (s t : RAMMachine) : Prop :=
  match k with
  | none => ∃ ev, Steps (buffers a).entry [ev] s t
  | some .tls => freeRaw z.calls s t
  | some .discard => discardRaw a z.discard s t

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
  | discard {s t es} (site : place a z (some .discard) s)
      (run : DiscardRun a z.discard s es t)
      (unique : ∀ v, discardRaw a z.discard s v → t = v) : Walk s [.discard es] t

  | release {s t es} (site : place a z (some .tls) s)
      (run : FreeRun z.calls s es t)
      (unique : ∀ v, freeRaw z.calls s v → t = v) : Walk s [.release es] t

def Checked (log : History) (t : RAMMachine) := Walk a z a.initial log t

end Quic.Confirm.Machine.RISCV64
