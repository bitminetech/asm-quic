import Proofs.QuicDerDigitsARM64
import Expected.QuicDerTimeARM64Children

namespace Quic.DerTime.ARM64

open Arm64
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)
open Quic.DerTime.Registered

open Quic.DerDigits.ARM64

theorem traceLength (p : DerDigits.Public) (small : p.bytes.length ≤ 4) :
    (trace p).length ≤ 51 := by
  have h := loopBound p.entry p.span p.bytes
  simp only [trace,List.length_append,List.length_cons,List.length_nil]
  omega

theorem applyDigits (os : OS) (l : Load os.profile) (b : Buffers) (s : State)
    (atChild : s.pc = b.digitsEntry) (loaded : Loaded os l s) (p : DerDigits.Public)
    (observed : key (os := os) l s = p) :
    ∃ t, Route engine os.profile b (children os l) [.digits (trace p)] s t ∧
      t.pc = DerDigits.callReturn l ∧ input t = 0 ∧ t.status = .Running ∧ Frame s t ∧
      t.mem = s.mem.write64 (output s) (DerDigits.reference p.bytes).2 := by
  subst p
  obtain ⟨t,run,post⟩ := modelExec os l s loaded
  refine ⟨t,.call .digits (congrArg some atChild) ⟨_,run⟩ ⟨_,rfl,loaded,run,?_⟩ ?_,run.2.1,post⟩
  · cases os
    · exact linux_equal
    · exact windows_equal
    · exact macos_equal
  · intro u other
    obtain ⟨es,r⟩ := other
    exact (uniqueReturn run.1 r.1 run.2.1 r.2.1 run.2.2 r.2.2).1

end Quic.DerTime.ARM64
