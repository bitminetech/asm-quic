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
import Proofs.QuicDetectLossRISCV64PCVisible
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

theorem Shown.sameTrace (eq : matching a b) (e : Loaded l a) (f : Loaded l' b)
    {xs ys : History} (left : Shown a z xs) (right : Shown b y ys) : xs = ys := by
  have sp := Agrees.space eq
  have ack := Agrees.absent eq
  have empty : a.input.x.occupied = [] ↔ b.input.x.occupied = [] := by
    rw [← List.length_eq_zero_iff,← List.length_eq_zero_iff,Agrees.count eq]
  cases left with
  | invalid bad =>
    cases right with
    | invalid => rw [eq.layout]
    | missing valid | empty valid | scan valid => omega
  | missing valid absent =>
    cases right with
    | invalid bad => omega
    | missing => rw [eq.start,eq.timer,eq.layout]
    | empty _ present => exact absurd (ack.mp absent) present
    | scan _ high => simp [ack.mp absent] at high
  | empty valid present zero =>
    cases right with
    | invalid bad => omega
    | missing _ absent => exact absurd (ack.mpr absent) present
    | empty => rw [eq.start,eq.ring,eq.layout]
    | scan _ _ ne => exact absurd (empty.mp zero) ne
  | scan va ha ne loop size reno persist =>
    cases right with
    | invalid bad => omega
    | missing _ absent => simp [ack.mpr absent] at ha
    | empty _ _ zero => exact absurd (empty.mpr zero) ne
    | scan vb hb _ loop' size' reno' persist' =>
      have len := size.trans ((Agrees.count eq).trans size'.symm)
      have rounds := eq.rounds e f va vb ha hb loop loop' len
      have cc := eq.congestionTrace e f reno reno'
      have pc := eq.persistentTrace e f persist persist'
      simp only [fullLog,eq.start,eq.stage,rounds,eq.conn,eq.layout,cc,pc]

theorem Completed.sameTrace (eq : matching a b) (e : Loaded l a) (f : Loaded l' b)
    {xs ys : History} (left : Completed a z xs s) (right : Completed b y ys t) : xs = ys :=
  Shown.sameTrace eq e f left.shown right.shown


end Quic.DetectLoss.Machine.RISCV64
