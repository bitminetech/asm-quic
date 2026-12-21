import Proofs.QuicFramesOutARM64Inline
import Proofs.QuicFramesOutCryptoPlan

namespace Quic.FramesOut.ARM64
open Quic.Baseline Quic.FramesOut.Registered
open Quic.Put24.Contract (Load Profile)
open Quic.HeapFree.Registered (Event)
open Quic.HeapAlloc (Bytes)

set_option maxRecDepth 50000
set_option maxHeartbeats 5000000

variable {os : OS} {l : Load os.profile} {a : Invocation os}

variable {s : Arm64.State}
open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_in)
open Quic.StreamFree.Registered (subvalid subinside submem)
variable {m : Bytes}

open Quic.StreamFree.Registered (wordAt)
open Quic.TPWrite.ARM64 (read_word)
open Arm64 (ConditionHolds AddWithCarry64)
variable {n : Nat}

variable {q : Quic.FramesOut.State}


open Quic.StreamFrame.Registered (ByteWrite Placed)
open Quic.StreamRead (address)
variable {i : Nat} {base : Bytes}

open Quic.StreamFree.Registered (written wordWritten)
open Quic.HeapAlloc (readLE)
open Quic.StreamDropRx (readLE_succ)

private theorem digitsEq {x y : Bytes} {u v k : Nat} (same : readLE x u k = readLE y v k) :
    ∀ i < k, x (u+i) = y (v+i) := by
  induction k generalizing u v with
  | zero => intro i hi; omega
  | succ k ih =>
    rw [readLE_succ,readLE_succ] at same
    have a := UInt8.toNat_lt (x u)
    have b := UInt8.toNat_lt (y v)
    rintro (_|i) hi
    · apply UInt8.toNat_inj.mp
      simp only [Nat.add_zero]; omega
    · have eq := ih (u := u+1) (v := v+1) (by omega) i (by omega)
      rwa [show u+1+i = u+i.succ by omega,show v+1+i = v+i.succ by omega] at eq

theorem copyWordPlaced (m : Bytes) (x y : Address)
    (dst : x.toNat + 8 ≤ 2^64) (src : y.toNat + 8 ≤ 2^64) :
    Placed m (written m x (wordAt m y)) x
      ((List.range 8).map fun j => m (address y j).toNat) := by
  constructor
  · intro j hj
    have hit : j < 8 := by simpa using hj
    have loc (v : Address) (fit : v.toNat+8 ≤ 2^64) :
        (address v j).toNat = v.toNat+j := by
      rw [address,BitVec.toNat_add,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega),Nat.mod_eq_of_lt (by omega)]
    rw [List.getElem_map,List.getElem_range,loc x dst,loc y src]
    apply digitsEq (k := 8) _ _ hit
    rw [leAt,leAt,wordWritten]
  · intro v out
    simp only [List.length_map,List.length_range] at out
    simp only [written,Quic.HeapAlloc.Write.apply]
    split
    · omega
    · rfl

end Quic.FramesOut.ARM64
