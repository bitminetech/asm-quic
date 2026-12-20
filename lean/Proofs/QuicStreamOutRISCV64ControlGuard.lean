import Proofs.QuicStreamOutRISCV64ControlTests

noncomputable section
namespace Quic.StreamOut.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.StreamOut.Registered
open Quic.StreamFree.Registered (wordAt written submem subvalid)
open Quic.HeapAlloc.Registered (offset_nat)

set_option maxRecDepth 50000
set_option maxHeartbeats 7000000

variable {l : Load .linuxRV} {a : Invocation} {s : RAMMachine}

variable {n : Nat}

def guardLog (b : Buffers) (flags : UInt64) : Control → List Event
  | .reset => flagResetLog b ++ if flags.toBitVec &&& 512 = 0 then [] else roomResetLog b
  | .stop => flagStopLog b ++ if flags.toBitVec &&& 1024 = 0 then [] else roomStopLog b
  | .credit => flagCreditLog b ++ if flags.toBitVec &&& 4096 = 0 then [] else
      rxCreditLog b ++ if flags.toBitVec &&& 256 ≠ 0 then [] else roomCreditLog b

theorem guardScope (e : Loaded l a) (flags : UInt64) (c : Control) :
    Scoped .linuxRV a.b (guardLog a.b flags c) := by
  cases c
  · apply (flagResetScope e).append
    split; exact .empty; exact roomResetScope e
  · apply (flagStopScope e).append
    split; exact .empty; exact roomStopScope e
  · apply (flagCreditScope e).append
    split
    · exact .empty
    apply (rxCreditScope e).append
    split; exact .empty; exact roomCreditScope e

theorem guardLength (b : Buffers) (flags : UInt64) (c : Control) :
    (guardLog b flags c).length ≤ 10 := by
  cases c <;> rw [guardLog] <;> split <;> try exact Nat.le_of_ble_eq_true rfl
  split <;> exact Nat.le_of_ble_eq_true rfl

theorem checkControl (e : Loaded l a) (c : Control) (h : Active l a s (guardEntry c) n)
    {flags : UInt64} (data : guardWord a.b s a = flags.toBitVec) (fit : n ≤ a.b.q.room) :
    ∃ t, Path engine .linuxRV a.b (guardLog a.b flags c) s t ∧ t.mem = s.mem ∧
      Active l a t (guardExit c (c.check flags (a.b.q.room-n))) n := by
  cases c
  case reset =>
    obtain ⟨u,start,mem,active⟩ := flagReset e h data
    have mask : (Control.reset.bit).toBitVec = 512 := rfl
    rw [guardLog,Control.check,mask]
    by_cases absent : flags.toBitVec &&& 512 = 0
    · rw [if_pos absent] at active
      rw [if_pos absent,List.append_nil,if_pos absent]
      exact ⟨u,start,mem,active⟩
    rw [if_neg absent] at active
    rw [if_neg absent,if_neg absent]
    rw [if_neg (fun h => nomatch h.1)]
    obtain ⟨t,check,same,result⟩ := roomReset e active fit
    refine ⟨t,start.append check,same.trans mem,?_⟩
    rw [show Control.reset.reserve = 25 from rfl]
    by_cases short : a.b.q.room - n < 25
    · rw [if_pos short] at result ⊢;exact result
    · rw [if_neg short] at result ⊢;exact result
  case stop =>
    obtain ⟨u,start,mem,active⟩ := flagStop e h data
    have mask : (Control.stop.bit).toBitVec = 1024 := rfl
    rw [guardLog,Control.check,mask]
    by_cases absent : flags.toBitVec &&& 1024 = 0
    · rw [if_pos absent] at active
      rw [if_pos absent,List.append_nil,if_pos absent]
      exact ⟨u,start,mem,active⟩
    rw [if_neg absent] at active
    rw [if_neg absent,if_neg absent]
    rw [if_neg (fun h => nomatch h.1)]
    obtain ⟨t,check,same,result⟩ := roomStop e active fit
    refine ⟨t,start.append check,same.trans mem,?_⟩
    rw [show Control.stop.reserve = 17 from rfl]
    by_cases short : a.b.q.room - n < 17
    · rw [if_pos short] at result ⊢;exact result
    · rw [if_neg short] at result ⊢;exact result
  case credit =>
    obtain ⟨u,start,mem,active,raw⟩ := flagCredit e h data
    have mask : (Control.credit.bit).toBitVec = 4096 := rfl
    rw [guardLog,Control.check,mask]
    by_cases absent : flags.toBitVec &&& 4096 = 0
    · rw [if_pos absent] at active
      rw [if_pos absent,List.append_nil,if_pos absent]
      exact ⟨u,start,mem,active⟩
    rw [if_neg absent] at active
    rw [if_neg absent,if_neg absent]
    obtain ⟨v,test,unchanged,next⟩ := rxCredit e active raw
    by_cases done : flags.toBitVec &&& 256 ≠ 0
    · rw [if_pos done] at next
      rw [if_pos done,List.append_nil,if_pos (And.intro rfl done)]
      exact ⟨v,start.append test,unchanged.trans mem,next⟩
    rw [if_neg done] at next
    rw [if_neg done,if_neg (fun h => done h.2)]
    obtain ⟨t,check,same,result⟩ := roomCredit e next fit
    refine ⟨t,start.append (test.append check),same.trans (unchanged.trans mem),?_⟩
    rw [show Control.credit.reserve = 17 from rfl]
    by_cases short : a.b.q.room - n < 17
    · rw [if_pos short] at result ⊢;exact result
    · rw [if_neg short] at result ⊢;exact result

def indexAndPrime (a : Invocation) (rest : Children RAMMachine) :=
  indexedLog a rest ++ (primeLog a.b).map Observation.step

theorem startControls (e : Loaded l a) (img : IndexImage a) (rest : Children RAMMachine) :
    ∃ t, Route engine .linuxRV a.b (indexChild a rest) (indexAndPrime a rest) a.initial t ∧
      Primed (l := l) a t ∧ StreamIndex.Registered.Footprint .linuxRV (lookupKey a.b) := by
  obtain ⟨u,head,h,safe⟩ := indexed e img rest
  obtain ⟨t,tail,ready,scope⟩ := primeControls e h
  exact ⟨t,head.append (.block tail scope),ready,safe⟩

end Quic.StreamOut.RISCV64
