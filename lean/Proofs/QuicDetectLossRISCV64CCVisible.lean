import Expected.QuicDetectLossPublic
import Expected.QuicDetectLossRISCV64Checked
import Proofs.QuicPersistentCongestionRISCV64Equal
import Expected.QuicDetectLossRISCV64PCEnv
import Proofs.QuicDetectLossFinalPost
import Proofs.QuicDetectLossFinalEffect
import Proofs.QuicCCLostRISCV64Baseline
import Expected.QuicDetectLossRISCV64CCEnv
import Proofs.QuicDetectLossFinalWords
import Proofs.QuicDetectLossTrailerData
import Proofs.QuicDetectLossRISCV64RoundsVisible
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
set_option maxHeartbeats 650000
set_option linter.unusedSimpArgs false

variable {a : Invocation} {l : Load .linuxRV} {s t : RAMMachine} {p : Buffers}


variable {d : Children l} {off : Nat}

variable {z : Deployment l a}

open Quic.HeapFree.Registered (Access)
variable {i : Nat} {item : Expected.Slot} {rows : List HistoryEntry} {row : HistoryEntry}


variable {b : Invocation} {l' : Load .linuxRV} {y : Deployment l' b}

variable {u v : RAMMachine}

theorem matching.congestionTrace (eq : matching a b) (e : Loaded l a) (f : Loaded l' b)
    {xs ys} (left : CCPhase a z.calls s xs t) (right : CCPhase b y.calls u ys v) : xs = ys := by
  have skip := Agrees.skipCC eq
  cases left with
  | skip zero =>
    cases right with
    | skip => rfl
    | call nz => exact absurd (skip.mp zero) nz
  | @call _ w _ _ nz _ _ h child =>
    cases right with
    | skip zero => exact absurd (skip.mpr zero) nz
    | @call _ w' _ _ nz' _ _ h' child' =>
      have decisions := Agrees.cc eq (s := arena a w) (t := arena b w') h.progress h'.progress
      have agree : CCLost.RISCV64.PublicTrace := CCLost.RISCV64.linux_equal.publicControlAndAddresses
      obtain ⟨c,call,map,_,_,trace,_⟩ := child
      obtain ⟨c',call',map',_,_,trace',_⟩ := child'
      have loc := call.trans (h.call_eq e z.calls).symm
      have loc' := call'.trans (h'.call_eq f y.calls).symm
      obtain ⟨old,sent⟩ := h.values e loc map
      obtain ⟨old',sent'⟩ := h'.values f loc' map'
      rw [trace,trace']
      apply congrArg some
      apply agree
      unfold CCLost.RISCV64.PublicAgreement
      rw [old,old',sent,sent',loc,loc']
      dsimp only [ccValues]
      rw [eq.layout,eq.conn]
      exact ⟨rfl,rfl,rfl,rfl,decisions⟩


end Quic.DetectLoss.Machine.RISCV64
