import Proofs.QuicFrameStreamRISCV64Payload

noncomputable section
namespace Quic.FrameStream.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes Heap Block Write readLE)
open Quic.HeapFree.Registered (Event inside returnPC)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.FrameStream.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)

set_option maxRecDepth 25000
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

variable {a : Invocation} {load : Load .linuxRV} {s t : RAMMachine}


open Quic.Vget (accumulator appendByte relativeAddress)

abbrev valueAt (a : Invocation) (i j : Nat) :=
  accumulator (cpuRead (original a)) (relativeAddress a.b.packet i) j

theorem nextValue (a : Invocation) (i j : Nat) :
    appendByte (valueAt a i j) (octet a (i+(j+1))) = valueAt a i (j+1) := by
  unfold valueAt octet
  rw [Quic.Vget.accumulator_succ]
  simp only [relativeAddress,BitVec.ofNat_add,BitVec.add_assoc]

def repeatLog (p : Buffers) (i : Nat) : Nat → List Event
  | 0 => []
  | n+1 => repeatLog p i n ++ moreTestLog p ++ tailReadLog p (i+(n+1)) ++ appendLog p

theorem accumulate (e : Loaded load a) {xs : List Address} {k : Address} {i : Nat}
    (sel : Selected a xs k i s) (start : At (a := a) load s 90)
    (fit : i + widthAt a i ≤ a.input.q.stop) (n : Nat) (lt : n < widthAt a i) :
    ∃ t, Runs a (leadLog (buffers a) ++ repeatLog (buffers a) i n) s t ∧
      Accumulating a xs k (i+(n+1)) (i+widthAt a i) (valueAt a i n) t ∧ At (a := a) load t 98 := by
  induction n with
  | zero =>
    obtain ⟨t,run,q,pc⟩ := lead e sel start
    rw [repeatLog,List.append_nil]
    exact ⟨t,run,q,pc⟩
  | succ n ih =>
    obtain ⟨u,pre,qu,pu⟩ := ih (by omega)
    have := a.input.cap
    obtain ⟨v,cmp,qv,pv⟩ := moreTest e (by omega) (by omega) qu pu
    rw [if_neg (by omega)] at pv
    obtain ⟨w,rd,qw,b,pw⟩ := tailRead e (by omega) qv pv
    obtain ⟨t,r,qt,pt⟩ := appendOctet e qw pw b
    rw [nextValue] at qt
    rw [repeatLog]
    refine ⟨t,?_,?_,pt⟩
    · simpa only [List.append_assoc] using ((pre.append cmp).append rd).append r
    · rw [show i+(n+1+1) = i+(n+1)+1 by omega]
      exact qt

def completeLog (p : Buffers) (i w : Nat) :=
  leadLog p ++ repeatLog p i (w-1) ++ moreTestLog p

theorem consume (e : Loaded load a) {xs : List Address} {k : Address} {i : Nat}
    (sel : Selected a xs k i s) (start : At (a := a) load s 90)
    (fit : i + widthAt a i ≤ a.input.q.stop) :
    ∃ t, Runs a (completeLog (buffers a) i (widthAt a i)) s t ∧
      Produced a xs k (i+widthAt a i) (V3.value (cpuRead (original a)) a.b.packet i) t ∧
      At (a := a) load t 120 := by
  have lo : 1 ≤ widthAt a i := (V3.size _ _ _).1
  obtain ⟨u,pre,q,pc⟩ := accumulate e sel start fit (widthAt a i-1) (by omega)
  rw [Nat.sub_add_cancel lo] at q
  have := a.input.cap
  obtain ⟨t,r,q',pc'⟩ := moreTest e (by omega) (by omega) q pc
  rw [if_pos (Nat.le_refl _)] at pc'
  exact ⟨t,pre.append r,q'.partialValue,pc'⟩

end Quic.FrameStream.RISCV64
