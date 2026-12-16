import Proofs.QuicCCLostX86_64Baseline
import Expected.QuicDetectLossX86CCEnv
import Proofs.QuicDetectLossFinalWords
import Proofs.QuicDetectLossTrailerData
import Proofs.QuicDetectLossX86CCCert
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

theorem CCStart.execute (h : CCStart a s) (e : Loaded l a) (z : CCEnv a d) :
    ∃ es t, CCRun (d.load .congestion) s es t ∧ CCLost.X86_64.NormalReturn s t ∧
      t.mem = CCLost.X86_64.referenceMemory s ∧ es.length ≤ 16 := by
  have entry := h.admit e z
  obtain ⟨t,run,mem,ret,bound⟩ := CCLost.X86_64.contract _ _ (h.core e z)
  have path := cc_fetched_path (l := d.load .congestion) run (cc_away e z)
  exact ⟨_,t,⟨entry,rfl,run,path,ret.1.trans (h.ret e d)⟩,ret,mem,Nat.le_trans bound (by decide)⟩

theorem CCRun.raw {es} (run : CCRun l s es t) : ccRaw l s t := run.2.2.2

end Quic.DetectLoss.Machine.X86_64
