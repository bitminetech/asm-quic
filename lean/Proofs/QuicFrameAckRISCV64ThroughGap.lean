import Proofs.QuicFrameAckRISCV64RowBack
import Proofs.QuicFrameAckRestore
import Proofs.QuicFrameAckRISCV64PairSites
import Proofs.QuicFrameAckRISCV64Prologue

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
set_option maxHeartbeats 18000000

variable {l : Load .linuxRV} {a : Invocation} {s : RAMMachine}

open Quic.RISCV64.WordRAM

structure Rejected (l : Load .linuxRV) (a : Invocation) (x : Packet) (next : Address) (s : RAMMachine) : Prop where
  active : Active l a x.q s 476
  bank : Working .linuxRV a.b (bytes a a.initial) (bytes a s) (held a) []
  cursor : HasWord s 18 (a.b.packet + next)

structure Short (l : Load .linuxRV) (a : Invocation) (x : Packet) (s : RAMMachine) : Prop where
  active : Active l a x.q s 490
  bank : Working .linuxRV a.b (bytes a a.initial) (bytes a s) (held a) []

structure GapState (l : Load .linuxRV) (a : Invocation) (x : Packet) (delay count prior gap len : Nat)
    (rs : List Range) (tail : Wire) (s : RAMMachine) : Prop where
  live : Active l a x.q s (if prior < gap+2 then 476 else 358)
  bank : Working .linuxRV a.b (bytes a a.initial) (bytes a s)
    (loopSlots a (count+1) prior rs.length) (rows rs ++ retained x delay)
  segment : Segment a.b (bytes a a.initial) (pointer a.b x tail) (packetEnd a.b) tail
  cursor : HasWord s 18 (pointer a.b x tail)
  stop : HasWord s 19 (packetEnd a.b)
  low : HasWord s 23 (BitVec.ofNat 64 prior)
  need : HasWord s 7 (BitVec.ofNat 64 (gap+2))
  width : HasWord s 6 (BitVec.ofNat 64 len)
  num : HasWord s 22 (BitVec.ofNat 64 (count+1))
  index : HasWord s 24 (BitVec.ofNat 64 rs.length)

variable {x : Packet} {delay count prior gap len n : Nat} {rs : List Range} {wire tail : Wire} {s : RAMMachine}

theorem loopKeep {m t : Bytes} {ys : Slots} {index : Nat}
    (h : Working .linuxRV a.b m t (loopSlots a count prior index) ys) :
    Working .linuxRV a.b m t (held a) [] := by
  exact (h.restrictWork (zs := []) (by simp)).restrict (by intro z hz;simp [loopSlots,hz])

def gapLog (a : Invocation) (x : Packet) (rest : Children RAMMachine) (wire : Wire) :=
  extraParsedLog a rest (pointer a.b x wire) wire ++
    (match V2.reference wire with
      | .error _ => []
      | .ok _ => (gapGuardLog a.b).map Observation.step)

theorem throughGap (e : Loaded l a) (d : PairGrant l a) (rest : Children RAMMachine)
    (gate : Gate l a x delay (count+1) prior rs wire s) :
    ∃ t, Route engine .linuxRV a.b (decoderChildren a (spaceChildren a (singleChildren a (pairChildren a rest)))) (gapLog a x rest wire) s t ∧
      (wire.length ≠ 0 → (pairLog a.b wire).length ≤ 288) ∧
      match V2.reference wire with
      | .error _ => Short l a x t
      | .ok (_,gap,len,tail) => GapState l a x delay count prior gap len rs tail t := by
  have act := gate.live
  rw [if_neg (Nat.succ_ne_zero _)] at act
  obtain ⟨u,run,bound,res⟩ := extraParsed e d rest gate.segment act gate.bank
    (loopSlotAway _ _ _ _) gate.cursor gate.stop
  unfold gapLog
  cases ref : V2.reference wire with
  | error code =>
    rw [ref] at res
    simp only [List.append_nil]
    exact ⟨u,run,bound,res.1,loopKeep (count := count+1) (prior := prior) (index := rs.length) res.2⟩
  | ok fields =>
    obtain ⟨n,gap,len,tail⟩ := fields
    rw [ref] at res
    obtain ⟨atGap,seg,ptr,bank,_,st,ct,lp,ix⟩ := res
    have field := Quic.FrameAck.pair ref
    have advance : pointer a.b x wire + BitVec.ofNat 64 n = pointer a.b x tail := by
      have eq : n = wire.length-tail.length := by have := field.size;omega
      rw [eq]
      exact pointerNext _ (by have := gate.ordered.used;omega) (by have := field.size;omega)
    rw [advance] at seg ptr
    obtain ⟨t,path,done,same,cur,pr,need,size,endPtr,num,idx⟩ :=
      gapGuard e (prior := BitVec.ofNat 64 prior) (gap := BitVec.ofNat 64 gap)
        (len := BitVec.ofNat 64 len) atGap
        (bank.bank.value 136 _ (by simp)) (bank.bank.value 144 _ (by simp))
        ptr (lp _ gate.low)
    have top := gate.ordered.order.top.2.1
    have cap := field.gapFits
    have shift : BitVec.ofNat 64 gap + 2 = BitVec.ofNat 64 (gap+2) := by rw [BitVec.ofNat_add];rfl
    rw [shift] at done need
    rw [BitVec.toNat_ofNat,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega : prior < 2^64),
      Nat.mod_eq_of_lt (by omega : gap+2 < 2^64)] at done
    refine ⟨t,run.append (.block path (gapGuardScope e)),bound,done,?_,seg,cur,
      (endPtr _ (st _ gate.stop)),pr,need,size,
      (num _ (ct _ gate.num)),(idx _ (ix _ gate.index))⟩
    rw [same]
    exact bank.restrict (fun _ hv => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hv))

end Quic.FrameAck.RISCV64
