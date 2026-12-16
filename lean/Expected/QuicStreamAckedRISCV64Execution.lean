import Expected.QuicStreamAckedRISCV64Checked
import Expected.QuicStreamAckedRaw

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

def pcOf (s : RAMMachine) : Option Address := s.regs.get? .PC
def linkOf (s : RAMMachine) : Option Address := s.regs.get? .x1

variable (a : Invocation) (d : Children l)

def rawAdd (k : Site) (s t : RAMMachine) :=
  ∃ es, RangesAdd.Registered.Runs insertModel (d.load k) (insertCall a s) es t ∧
    insertModel.complete (d.load k) (insertCall a s) t

def rawMove (b : Bool) (s t : RAMMachine) :=
  let p := moveLayout (buffers a) .linuxRV b
  ∃ es, StreamAdvance.RISCV64.FullSteps p.entry (p.rangesPC .linuxRV) p.heapEntry es s t ∧
    pcOf t = some p.ret

def rawLoss (s t : RAMMachine) :=
  let p := lossBuffers a
  SetLossTimer.RFC9002.First (StreamLoss.RVBody.advance p) (fun u => pcOf u = some p.ret) s t

def execute (k : Option Site) (s t : RAMMachine) : Prop :=
  match k with
  | none => ∃ ev, Steps (buffers a).entry [ev] s t
  | some .insert => rawAdd a d .insert s t
  | some .replace => rawAdd a d .replace s t
  | some .drain => rawMove a true s t
  | some .advance => rawMove a false s t
  | some .retry => rawLoss a s t

def stepAt (s t : RAMMachine) :=
  ∃ k, Location (buffers a) d (pcOf s) (linkOf s) k ∧ execute a d k s t

def rawReturn (t : RAMMachine) :=
  Path (stepAt a d) a.initial t ∧ pcOf t = some (buffers a).ret

end Quic.StreamAcked.RISCV64
