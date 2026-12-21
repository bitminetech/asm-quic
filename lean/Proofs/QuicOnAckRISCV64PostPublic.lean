import Proofs.QuicOnAckRISCV64PostRun

noncomputable section
namespace Quic.OnAck.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.OnAck.Registered
open Quic.StreamFree.Registered (wordAt written submem subvalid)
open Quic.HeapAlloc.Registered (offset_nat)

set_option maxRecDepth 50000
set_option maxHeartbeats 800000

variable {l : Load .linuxRV} {a : Invocation} {s : RAMMachine}

open Quic.RISCV64.WordRAM


open Quic.StreamFree.Registered (wordAt)
variable {q : Request} {k : SpaceID} {m : Bytes}

variable {u : Bytes} {z : Evidence} {v n : Address} {row : Receipt} {rs : List Range}

open Quic.DetectLoss.Registered (Ring)
variable {ring : Ring} {count : Nat} {x : DetectLoss.Expected.Input} {w : Bytes}


variable {a' : Invocation} {es fs : Trace} {f g : Address} {u' : Bytes}
  {x' : DetectLoss.Expected.Input}

theorem PostShown.equal (eq : a.b = a'.b)
    (store : PostStorage .linuxRV a.b q ring x z u)
    (agree : PostAgrees .linuxRV a.b q ring count x x' f g z u u')
    (left : PostShown a q ring count x f z u es)
    (right : PostShown a' q ring count x' g z u' fs) : es = fs := by
  unfold PostShown at left right
  by_cases zero : z.flags = 0
  · rw [if_pos zero] at left right
    rw [left,right,duplicateLog,duplicateLog,eq]
  simp only [if_neg zero] at left right
  obtain ⟨log,calls,timer,seen,rfl,tail⟩ := left
  obtain ⟨log',calls',timer',seen',rfl,tail'⟩ := right
  rw [← eq,← agree.timingEq] at seen'
  have samples := TimingSeen.equal seen seen' agree.sample
  have times (choice : Timing) : timingTrace (Sum DetectLog (Sum GrowthLog (Sum TidyLog TimerEvents))) a q choice log =
      timingTrace _ a' q choice log' := by
    simp only [timingTrace,delayLog,sampleRoute,eq,samples]
  rw [times,← eq,← agree.timingEq]
  by_cases short : z.flags &&& 1 = 0
  · rw [if_pos short] at tail tail'
    have timerEq := tail'.2
    rw [← eq] at timerEq
    rw [tail.1,tail'.1,rearmEqual eq (agree.short short) tail.2 timerEq,eq]
  rw [if_neg short] at tail tail'
  obtain ⟨v,eff,shown,done⟩ := tail
  obtain ⟨v',eff',shown',done'⟩ := tail'
  rw [← eq] at eff' shown'
  have same := agree.recovery short v v' eff eff'
  rw [← eq] at done'
  rw [RecoveryShown.equal eq (store short).1 (agree.detector short) same shown shown',
    rearmEqual eq same.timer done done']

end Quic.OnAck.RISCV64
