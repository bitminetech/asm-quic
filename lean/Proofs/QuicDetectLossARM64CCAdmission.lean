import Proofs.QuicCCLostARM64Baseline
import Expected.QuicDetectLossARM64CCEnv
import Proofs.QuicDetectLossFinalWords
import Proofs.QuicDetectLossTrailerData
import Proofs.QuicDetectLossARM64CCCert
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

theorem CCStart.execute (h : CCStart a s) (e : Loaded l a) (z : CCEnv a d) :
    ∃ es t, CCRun (d.load .congestion) s es t ∧ CCLost.ARM64.NormalReturn s t ∧
      t.mem = CCLost.ARM64.referenceMemory s ∧ es.length ≤ 16 := by
  have entry := h.admit e z
  obtain ⟨t,run,mem,ret,bound⟩ := CCLost.ARM64.contract _ _ (h.core e z)
  have path := cc_fetched_path (l := d.load .congestion) run (cc_away e z)
  exact ⟨_,t,⟨entry,rfl,run,path,ret.1.trans (h.ret e d)⟩,ret,mem,Nat.le_trans bound (by decide)⟩

theorem CCRun.raw {es} (run : CCRun l s es t) : ccRaw l s t := run.2.2.2

end Quic.DetectLoss.Machine.ARM64
