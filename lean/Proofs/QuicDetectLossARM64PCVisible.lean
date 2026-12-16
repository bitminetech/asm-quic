import Expected.QuicDetectLossPublic
import Expected.QuicDetectLossARM64Checked
import Proofs.QuicPersistentCongestionARM64Equal
import Expected.QuicDetectLossARM64PCEnv
import Proofs.QuicDetectLossFinalPost
import Proofs.QuicDetectLossFinalEffect
import Proofs.QuicCCLostARM64Baseline
import Expected.QuicDetectLossARM64CCEnv
import Proofs.QuicDetectLossFinalWords
import Proofs.QuicDetectLossTrailerData
import Proofs.QuicDetectLossARM64CCVisible
import Proofs.QuicDetectLossGeometry

namespace Quic.DetectLoss.Machine.ARM64


open Arm64
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)
open Quic.DetectLoss.Registered

open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.StreamAdvance.ARM64 (MemoryFrame spAligned_of_mod address_inside)
set_option maxRecDepth 30000
set_option maxHeartbeats 650000
set_option linter.unusedSimpArgs false

variable {os : OS} {a : Invocation os} {l : Load os.profile} {s t : State} {p : Buffers}


variable {d : Children l} {off : Nat}

variable {z : Deployment l a}

open Quic.HeapFree.Registered (Access)
variable {i : Nat} {item : Expected.Slot} {rows : List HistoryEntry} {row : HistoryEntry}


variable {b : Invocation os} {l' : Load os.profile} {y : Deployment l' b}

variable {u v : State}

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
      obtain ⟨old,sent⟩ := h.values e
      obtain ⟨old',sent'⟩ := h'.values f
      have conn : PersistentCongestion.ARM64.conn w = PersistentCongestion.ARM64.conn w' := h.conn.trans (eq.conn.trans h'.conn.symm)
      have arg : PersistentCongestion.ARM64.spanPtr w = PersistentCongestion.ARM64.spanPtr w' := h.arg.trans (Eq.trans (by rw [eq.layout]) h'.arg.symm)
      rw [child.2.2.2.2.1,child'.2.2.2.2.1,PersistentCongestion.ARM64.observations,PersistentCongestion.ARM64.observations,old,old',sent,sent']
      unfold PersistentCongestion.ARM64.addresses spanWord
      rw [decisions,(bound_calls e z.calls).dest,(bound_calls f y.calls).dest,
        conn,arg,eq.layout]


end Quic.DetectLoss.Machine.ARM64
