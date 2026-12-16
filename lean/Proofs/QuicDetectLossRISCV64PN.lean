import Proofs.QuicDetectLossRISCV64Start
import Proofs.QuicDetectLossGeometry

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

open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.HeapFree.RISCV64 (patch)
set_option maxRecDepth 30000
set_option maxHeartbeats 4200000
set_option linter.unusedSimpArgs false

variable {a : Invocation} {l : Load .linuxRV} {s t : RAMMachine} {p : Buffers}


theorem Control.localStore (e : Loaded l a) (h : Control a s) {m : Bytes}
    (prior : View (buffers a) (arena a s) m) (i : Nat) (fit : i+8 ≤ 64) (v : Address)
    (mem : (bytes a t) = putLocal (buffers a) (bytes a s) i v)
    (sp : HasWord t 2 (frame (buffers a))) (fixed : Fixed a t) :
    Control a t ∧ View (buffers a) (arena a t) m ∧
    getLocal (buffers a) (bytes a t) i = v := by
  have stack := local_frame e.geometry (bytes a s) i fit v
  have saves := h.saved.put e.geometry i fit v
  have read := local_written e.geometry (bytes a s) i fit v
  rw [← mem] at stack saves read
  refine ⟨⟨sp,fixed,saves,h.writes.trans (stack.weaken fun _ => Or.inr)⟩,?_,read⟩
  exact View.trans (stack.state e.geometry) prior

structure SpaceStart (a : Invocation) (s : RAMMachine) : Prop extends Launched a .space s where
  base : HasWord s 25 ((buffers a).state)
  selector : HasWord s 18 (space a)
  connPtr : HasWord s 9 (connection a)
  arg : HasWord s 10 ((buffers a).arg .linuxRV)
  out : HasWord s 11 ((buffers a).output .linuxRV)
  valid : (space a).toNat < 3
  indexWord : getLocal (buffers a) (bytes a s) 0 = space a
  view : View (buffers a) (arena a s) (arena a a.initial)

end Quic.DetectLoss.Machine.RISCV64
