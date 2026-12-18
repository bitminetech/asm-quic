import Proofs.QuicDerTimeRISCV64Ordinary
import Proofs.QuicDerTimeRISCV64Leap

noncomputable section
namespace Quic.DerTime.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes Heap Block Write readLE)
open Quic.HeapFree.Registered (Event inside returnPC)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.DerTime.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)

set_option maxRecDepth 25000
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

variable {a : Invocation} {load : Load .linuxRV} {s t : RAMMachine}

variable {n : Nat}

def selectLog (b : Buffers) (x : Input) (n : Nat) :=
  notCenturyLog b ++
    (if yearWord x n % 100#64 ≠ 0#64 then [] else centuryDivLog b)

theorem selectScope (e : Loaded load a) (n : Nat) :
    Scoped .linuxRV a.b (selectLog a.b a.input n) := by
  refine (notCenturyScope e).append ?_
  split
  · exact Scoped.empty
  · exact centuryDivScope e

theorem selectBase (e : Loaded load a) (c : CenturyRegs a s n 248) :
    ∃ t, Runs a (selectLog a.b a.input n) s t ∧ Selected a t n 256 := by
  obtain ⟨t,r,h⟩ := notCentury e c
  unfold selectLog
  by_cases ge : yearWord a.input n % 100#64 ≠ 0#64
  · rw [if_pos ge] at h ⊢
    rw [List.append_nil]
    refine ⟨t,r,h.fields,h.year,h.month,h.day,?_⟩
    rw [selectYear,if_neg ge];exact h.quot
  · rw [if_neg ge] at h ⊢
    obtain ⟨v,q,z⟩ := centuryDiv e h (by simpa using ge)
    exact ⟨v,r.append q,z⟩

def limitLog (b : Buffers) (x : Input) (n : Nat) :=
  isFebLog b ++ (if value x n 1 = 2#64 then
    centuriesLog b ++ (selectLog b x n ++ leapLog b) else ordinaryLog b)

theorem limitScope (e : Loaded load a) (n : Nat) :
    Scoped .linuxRV a.b (limitLog a.b a.input n) := by
  refine (isFebScope e).append ?_
  split
  · exact (centuriesScope e).append ((selectScope e n).append (leapScope e))
  · exact ordinaryScope e

theorem limitBound (b : Buffers) (x : Input) (n : Nat) :
    (limitLog b x n).length ≤ 12 := by
  unfold limitLog
  split
  · unfold selectLog;split <;> simp [isFebLog,centuriesLog,notCenturyLog,centuryDivLog,leapLog]
  · simp [isFebLog,ordinaryLog]

theorem monthLength (e : Loaded load a) (c : DateReg a s n 216)
    (ok : ¬ 11 < (value a.input n 1 - 1#64).toNat) :
    ∃ t, Runs a (limitLog a.b a.input n) s t ∧ Limited a t n 266 := by
  obtain ⟨u,r,h⟩ := isFeb e c
  unfold limitLog
  by_cases feb : value a.input n 1 = 2#64
  · rw [if_pos feb] at h ⊢
    obtain ⟨v,q,d⟩ := centuries e h
    obtain ⟨w,k,m⟩ := selectBase e d
    obtain ⟨t,l,z⟩ := leapDays e m feb
    exact ⟨t,r.append (q.append (k.append l)),z⟩
  · rw [if_neg feb] at h ⊢
    obtain ⟨t,q,z⟩ := ordinaryDays e h ok feb
    exact ⟨t,r.append q,z⟩

end Quic.DerTime.RISCV64
