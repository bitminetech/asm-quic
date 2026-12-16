import Expected.QuicDetectLossPublic
import Expected.QuicDetectLossX86Checked
import Proofs.QuicPersistentCongestionX86_64Equal
import Expected.QuicDetectLossX86PCEnv
import Proofs.QuicDetectLossFinalPost
import Proofs.QuicDetectLossFinalEffect
import Proofs.QuicCCLostX86_64Baseline
import Expected.QuicDetectLossX86CCEnv
import Proofs.QuicDetectLossFinalWords
import Proofs.QuicDetectLossTrailerData
import Proofs.QuicDetectLossX86RoundsVisible
import Proofs.QuicDetectLossGeometry

namespace Quic.DetectLoss.Machine.X86_64


open X86
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event)
open Quic.Put24.Contract (Load Profile)
open Quic.DetectLoss.Registered

open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.StreamAdvance.X86_64 (MemoryFrame)
set_option maxRecDepth 30000
set_option maxHeartbeats 650000
set_option linter.unusedSimpArgs false

variable {os : OS} {a : Invocation os} {l : Load os.profile} {s t : Cpu} {p : Buffers}


open Quic.HeapFree.X86_64 (ambient)


variable {d : Children l} {off : Nat}

variable {z : Deployment l a}

open Quic.HeapFree.Registered (Access)
variable {i : Nat} {item : Expected.Slot} {rows : List HistoryEntry} {row : HistoryEntry}


variable {b : Invocation os} {l' : Load os.profile} {y : Deployment l' b}

variable {u v : Cpu}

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
      have agree : CCLost.X86_64.PublicTrace := CCLost.X86_64.linux_equal.publicControlAndAddresses
      obtain ⟨old,sent⟩ := h.values e
      obtain ⟨old',sent'⟩ := h'.values f
      rw [child.2.1,child'.2.1]
      apply congrArg some
      apply agree
      unfold CCLost.X86_64.PublicAgreement
      rw [old,old',sent,sent',(bound_calls e z.calls).dest,(bound_calls f y.calls).dest]
      refine ⟨by rw [eq.layout],?_,?_,?_,?_,decisions⟩
      · exact h.conn.trans (eq.conn.trans h'.conn.symm)
      · exact h.arg.trans (Eq.trans (by rw [eq.layout]) h'.arg.symm)
      · exact h.now.trans (Eq.trans (by rw [eq.layout]) h'.now.symm)
      · exact h.sp.trans (Eq.trans (by rw [eq.layout]) h'.sp.symm)


end Quic.DetectLoss.Machine.X86_64
