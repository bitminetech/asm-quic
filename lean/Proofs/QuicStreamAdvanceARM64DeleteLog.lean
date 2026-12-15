import Proofs.QuicStreamAdvanceARM64Segment
import Expected.QuicStreamAdvanceARM64Services
import Proofs.QuicStreamAdvanceDeletion
import Proofs.QuicRangesRemoveARM64Baseline


namespace Quic.StreamAdvance.ARM64

open Arm64
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)
open Quic.StreamAdvance.Registered

open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
set_option maxRecDepth 32000
set_option maxHeartbeats 2800000


variable {os : OS} {a : Invocation os} {l d : Load os.profile} {s : State}


open Quic.RangesRemove.ARM64 (trace_length entryTrace preloadTrace)

def DeleteLog (profile : Quic.Put24.Contract.Profile) (p : Buffers) (k count : Nat) (es : List Event) : Prop :=
  ∃ s : State,
    s.readReg64 (.gpr 0) = listPtr p k ∧ s.readReg64 (.gpr 1) = nestedOffset p ∧
    (R.count s).toNat = count ∧ (R.capacity s).toNat = 6 ∧ (R.index s).toNat = 0 ∧
    es = (R.callTrace (p.rangesPC profile) s).map (removeEvent (p.rangesPC profile))

variable {p : Buffers} {profile : Quic.Put24.Contract.Profile} {k n : Nat} {xs ys : List Event}

theorem DeleteLog.unique (x : DeleteLog profile p k n xs) (y : DeleteLog profile p k n ys) :
    xs = ys := by
  obtain ⟨u,b,a,m,h,i,rfl⟩ := x
  obtain ⟨v,b',a',m',h',i',rfl⟩ := y
  have count := BitVec.eq_of_toNat_eq (m.trans m'.symm)
  have cap := BitVec.eq_of_toNat_eq (h.trans h'.symm)
  have idx := BitVec.eq_of_toNat_eq (i.trans i'.symm)
  simp only [R.callTrace,entryTrace,preloadTrace,b,b',a,a',count,cap,idx]

theorem DeleteLog.bound (x : DeleteLog profile p k n xs) : xs.length ≤ 74 := by
  obtain ⟨u,_,_,_,h,_,rfl⟩ := x
  rw [List.length_map]
  obtain ⟨eq,le⟩ := trace_length (p.rangesPC profile) u (Or.inr h)
  exact eq ▸ (Nat.le_trans le (by decide))

end Quic.StreamAdvance.ARM64
