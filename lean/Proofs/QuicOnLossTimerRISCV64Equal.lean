import Proofs.QuicOnLossTimerRISCV64Privacy
import Proofs.QuicOnLossTimerClaim
import Expected.QuicOnLossTimerRISCV64Machine
import Proofs.QuicRingTidyRVRegistered
import Proofs.QuicOnLossTimerWords

noncomputable section
namespace Quic.OnLossTimer.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes Heap Block Write readLE)
open Quic.HeapFree.Registered (Event inside returnPC)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.OnLossTimer.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)

set_option maxRecDepth 25000
set_option maxHeartbeats 650000
set_option linter.unusedSimpArgs false

variable {a : Invocation} {load : Load .linuxRV} {s t : RAMMachine}

open Quic.SetLossTimer (Space spaceBase unset)
variable {pc : Nat} {i : Address} {best : Option Space} {q : Space}


theorem childProofs : contracts := by
  exact ⟨Space.RISCV64.linux_equal,
      DetectLoss.Machine.RISCV64.linux_equal,
      RingTidy.Registered.linuxRV64_equal,
      SetLossTimer.RFC9002.RISCV64.linux_baseline_equal,
      PTOPeriodUncapped.RISCV64.linux_baseline_equal,
      CryptoUnacked.RISCV64.linux_equal⟩

theorem finished {g : Guest} (e : Admitted load g)
    (h : registered.returned g t) :
    ∃ es, Completed g.call g.env g.job es t := by
  obtain ⟨es,u,c⟩ := executeHandler e.1 g.env e.2
  have eq := (c.returned e.1).2 t h
  exact ⟨es,eq ▸ c⟩

theorem baseline : Equal (requirements registered) := by
  apply Registered.implements _ (childProofs)
  · intro l g e
    have e : Admitted l g := e
    obtain ⟨es,t,c⟩ := executeHandler e.1 g.env e.2
    exact ⟨t,c.returned e.1⟩
  · intro l g t e run
    have e : Admitted l g := e
    obtain ⟨es,c⟩ := finished e run
    exact ⟨e.1.geometry,e.2,es,c.walk,c.history.bounded⟩
  · intro l g t e run
    obtain ⟨es,c⟩ := finished e run
    obtain ⟨_,done⟩ := c.saved
    exact ⟨done.exactStatus,c.reported,done.abi,done.frame.2⟩
  · intro l g t k h u e run f run' visible
    have e : Admitted l g := e
    have f : Admitted k h := f
    obtain ⟨es,c⟩ := finished e run
    obtain ⟨fs,d⟩ := finished f run'
    exact ⟨es,fs,c.walk,d.walk,History.sameTrace visible.1 e.1 f.1 c.history d.history visible.2⟩

theorem linux_equal : LinuxExpected := baseline

end Quic.OnLossTimer.RISCV64
