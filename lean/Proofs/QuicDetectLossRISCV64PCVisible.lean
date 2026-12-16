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
import Proofs.QuicDetectLossRISCV64CCVisible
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

theorem matching.persistentTrace (eq : matching a b) (e : Loaded l a) (f : Loaded l' b)
    {xs ys} (left : PCPhase a z.calls s xs t) (right : PCPhase b y.calls u ys v) : xs = ys := by
  have skip := Agrees.skipPC eq
  cases left with
  | skip zero =>
    cases right with
    | skip => rfl
    | call nz => exact absurd (skip.mp zero) nz
  | @call _ w _ _ nz _ _ h child =>
    cases right with
    | skip zero => exact absurd (skip.mpr zero) nz
    | @call _ w' _ _ nz' _ _ h' child' =>
      have decisions := Agrees.pc eq (s := arena a w) (t := arena b w') h.reduced h'.reduced
      obtain ⟨c,start,base,conn,arg,map,phys,_,ret,_,trace,_⟩ := child
      obtain ⟨c',start',base',conn',arg',map',phys',_,ret',_,trace',_⟩ := child'
      have ctx : PCBinding a (z.calls.load .persistent) w c :=
        ⟨start,base,conn,arg,map,phys,ret.trans (pc_return _)⟩
      have ctx' : PCBinding b (y.calls.load .persistent) w' c' :=
        ⟨start',base',conn',arg',map',phys',ret'.trans (pc_return _)⟩
      obtain ⟨old,sent⟩ := h.values e ctx
      obtain ⟨old',sent'⟩ := h'.values f ctx'
      rw [trace,trace',PersistentCongestion.RISCV64.observations,PersistentCongestion.RISCV64.observations,old,old',sent,sent']
      unfold PersistentCongestion.RISCV64.addresses spanWord
      unfold pcSpan at arg arg'
      rw [decisions,base,base',ctx.conn,ctx'.conn,arg,arg',(bound_calls e z.calls).dest,
        (bound_calls f y.calls).dest,eq.conn,eq.layout]


end Quic.DetectLoss.Machine.RISCV64
