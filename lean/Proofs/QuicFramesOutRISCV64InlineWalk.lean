import Proofs.QuicFramesOutRISCV64InlineIter
import Proofs.QuicFramesOutRISCV64MoveUtil
import Proofs.QuicFramesOutCryptoPlan

noncomputable section
namespace Quic.FramesOut.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load Profile)
open Quic.FramesOut.Registered
open Quic.StreamFree.Registered (wordAt written submem subvalid)
open Quic.HeapAlloc.Registered (offset_nat)

set_option maxRecDepth 50000
set_option maxHeartbeats 7000000

variable {l : Load .linuxRV} {a : Invocation} {s : RAMMachine}

open Quic.RISCV64.WordRAM
open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_in)
open Quic.StreamFree.Registered (subvalid subinside submem)
variable {m : Bytes}

open Quic.StreamFree.Registered (wordAt)
variable {n : Nat}

open Quic.HeapFree.RISCV64 (Condition)

variable {q : Quic.FramesOut.State}


open Quic.StreamFrame.Registered (ByteWrite Placed)
variable {i : Nat} {base : Bytes}


theorem inlineEnd (e : Loaded l a) (m : Inline l a q base s 732 i 0) :
    ∃ t, Path engine .linuxRV a.b (byteLog a.b q i 0) s t ∧
      Active l a t 750 (sizeCursor a.b q) ∧
      Placed base (bytes a t) (a.b.atByte (payloadStart a.b q)) (payloadBytes a.b q (bytes a a.initial)) ∧
      HasWord t 10 (a.b.atByte (payloadEnd a.b q)) := by
  have done : i = sendCount a.b q := m.remaining
  have h := m.active
  have dst : HasWord s 10 (a.b.atByte (payloadEnd a.b q)) := by
    unfold payloadEnd
    rw [← done,← atByte_add]
    exact m.dst
  have zero : HasWord s 12 0 := m.count
  have p := h.atSite
  have cut := one_branch e p (lhs := 12) (rhs := 0) (target := 750) (by decide +kernel)
    (inst732 s (e.controls _ p.frame).2.1) .eq 18 0 0
    (.inr (validReg _ (by decide))) (.inl rfl) zero rfl rfl
    (by unfold address;rw [BitVec.add_assoc];rfl) (by decide)
  simp only [Condition.holds,decide_true,if_true] at cut
  obtain ⟨run,p1⟩ := cut
  rw [byteLog,inlineExitLog,e.located.entry]
  refine ⟨_,run.path,h.jumpNext p1,?_,dst.jump⟩
  rw [jumpMem]
  exact m.filled.complete done

theorem inlineWalk (e : Loaded l a) (m : Inline l a q base s 732 i n) :
    ∃ t, Path engine .linuxRV a.b (byteLog a.b q i n) s t ∧
      Active l a t 750 (sizeCursor a.b q) ∧
      Placed base (bytes a t) (a.b.atByte (payloadStart a.b q)) (payloadBytes a.b q (bytes a a.initial)) ∧
      HasWord t 10 (a.b.atByte (payloadEnd a.b q)) := by
  induction n generalizing i s with
  | zero => exact inlineEnd e m
  | succ n ih =>
    obtain ⟨u,path,step⟩ := inlineByte e m
    obtain ⟨t,rest,last⟩ := ih step
    exact ⟨t,path.append rest,last⟩

end Quic.FramesOut.RISCV64
