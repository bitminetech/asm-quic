import Proofs.QuicStreamFrameDecision
import Expected.QuicStreamFrameRISCV64Images
import Proofs.QuicStreamFrameGateProtect
import Expected.QuicStreamFrameRISCV64GateImage
import Proofs.QuicStreamFrameRISCV64Handler

noncomputable section
namespace Quic.StreamFrame.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.StreamFrame.Registered
open Quic.StreamFree.Registered (wordAt written submem subvalid)
open Quic.HeapAlloc.Registered (offset_nat)

set_option maxRecDepth 50000
set_option maxHeartbeats 7000000

variable {l : Load .linuxRV} {a : Invocation} {s : RAMMachine}

open Quic.RISCV64.WordRAM
open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_in)
open Quic.StreamFree.Registered (subvalid subinside submem)
variable {ring : Load .linuxRV}

variable {fit : representable a.b.q}

theorem pairedRuns {k : Load .linuxRV} {d : Invocation}
    (e : Loaded l a) (f : Loaded k d) (i : Images a ring) (j : Images d ring)
    (layout : a.b = d.b) (links : a.calls = d.calls)
    (agree : HeaderAgreement a.b (bytes a a.initial) (bytes d d.initial) a.publicHeader) :
    ∃ (log : Trace) (x y : RAMMachine), Complete a (children i) log x ∧ Complete d (children j) log y ∧
      SameOutput a.b.q (answer a.b (bytes a a.initial)) (answer d.b (bytes d d.initial)) := by
  obtain ⟨es,left,⟨x,h⟩,_⟩ := singleRun e i
  obtain ⟨fs,right,⟨y,w⟩,_⟩ := singleRun f j
  have shared : schedule a.b a.calls ring (choose a.b (bytes a a.initial) es) =
      schedule d.b d.calls ring (choose d.b (bytes d d.initial) fs) ∧
      SameOutput a.b.q (answer a.b (bytes a a.initial)) (answer d.b (bytes d d.initial)) := by
    rw [← layout] at right
    obtain ⟨decision,same⟩ := Informed.paired readerVerified left right agree
    rw [← layout,← links,decision]
    exact ⟨rfl,same⟩
  rw [← shared.1] at w
  exact ⟨_,x,y,h,w,shared.2⟩

end Quic.StreamFrame.RISCV64
