import Proofs.QuicFrameAckRISCV64ByteRound

noncomputable section
namespace Quic.FrameAck.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.FrameAck.Registered
open Quic.StreamFree.Registered (wordAt written submem subvalid)
open Quic.HeapAlloc.Registered (offset_nat)

set_option maxRecDepth 50000
set_option maxHeartbeats 3000000

variable {l : Load .linuxRV} {a : Invocation} {s : RAMMachine}

open Quic.Vget (relativeAddress)
open Quic.Put24.Contract (Profile)

variable {m : Bytes} {xs ys : Slots} {cur last : Address} {wire : Wire}

theorem copyBytes (k : ReadKind) (e : Loaded l a) {q : Input} (c : Children RAMMachine)
    (seg : Segment a.b m cur last wire) (nonempty : 0 < (window k wire).length)
    (act : Active l a q s (byteOffset k))
    (bank : Working .linuxRV a.b m (bytes a s) xs ys)
    (away : ∀ j ∈ xs.map Prod.fst, sharedOffset .linuxRV + capacity k ≤ j ∨ j+8 ≤ sharedOffset .linuxRV)
    (src : HasWord s 10 (cur))
    (slot : HasWord s 14 (a.b.slot .linuxRV))
    (len : HasWord s 13 (BitVec.ofNat 64 (window k wire).length))
    (index : HasWord s 15 (0)) :
    ∃ t, Route engine .linuxRV a.b c
      ((copyLog (byteLog k a.b cur) 0 (window k wire).length).map Observation.step) s t ∧
      Active l a q t (byteOffset k+22) ∧
      Working .linuxRV a.b m (bytes a t) xs ys ∧
      TPRead.Stores (byte (bytes a t)) (a.b.slot .linuxRV) (window k wire) ∧
      HasWord t 14 (a.b.slot .linuxRV) ∧
      (∀ v, HasWord s 18 v → HasWord t 18 v) ∧
      (∀ v, HasWord s 19 v → HasWord t 19 v) ∧
      (∀ v, HasWord s 22 v → HasWord t 22 v) ∧
      (∀ v, HasWord s 23 v → HasWord t 23 v) ∧
      (∀ v, HasWord s 24 v → HasWord t 24 v) := by
  have start : ByteAt l a k m xs ys s s cur wire 0 := by
    refine ⟨?_,src,slot,len,index,fun _ _ => rfl,bank,away,?_⟩
    · rw [bytePC,if_pos nonempty]
      exact act.atSite
    · intro j hj lt; omega
  obtain ⟨t,path,done⟩ := rounds_run (byteLog k a.b cur)
    (fun j u => ByteAt l a k m xs ys s u cur wire j) (window k wire).length
    (fun _ hi _ h => byteRound e c seg hi h) start
  have pc := done.pc
  rw [bytePC,if_neg (Nat.lt_irrefl _)] at pc
  refine ⟨t,path,⟨pc,?_,?_,?_,?_,?_,?_⟩,
    done.filled.bank,done.filled.complete,done.slot,?_,?_,?_,?_,?_⟩
  · exact (done.kept .x2 (by decide)).trans act.sp
  · exact (done.kept .x25 (by decide)).trans act.arena
  · exact (done.kept .x26 (by decide)).trans act.work
  · exact (done.kept .x20 (by decide)).trans act.space
  · exact (done.kept .x9 (by decide)).trans act.connection
  · exact (done.kept .x21 (by decide)).trans act.ranges
  · exact fun _ h => (done.kept .x18 (by decide)).trans h
  · exact fun _ h => (done.kept .x19 (by decide)).trans h
  · exact fun _ h => (done.kept .x22 (by decide)).trans h
  · exact fun _ h => (done.kept .x23 (by decide)).trans h
  · exact fun _ h => (done.kept .x24 (by decide)).trans h

end Quic.FrameAck.RISCV64
