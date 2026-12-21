import Proofs.QuicFrameAckARM64RowBack
import Proofs.QuicFrameAckRestore
import Proofs.QuicFrameAckARM64PairSites
import Proofs.QuicFrameAckARM64SaveFrame

namespace Quic.FrameAck.ARM64
open Quic.Baseline Quic.FrameAck.Registered
open Quic.Put24.Contract (Load Profile)
open Quic.HeapFree.Registered (Event)
open Quic.HeapAlloc (Bytes)

set_option maxRecDepth 50000
set_option maxHeartbeats 18000000

variable {os : OS} {l : Load os.profile} {a : Invocation os}

open Quic.TPWrite.ARM64 (read_word)
open Quic.StreamFree.Registered (subvalid wordAt)

structure Rejected (a : Invocation os) (x : Packet) (next : Address) (s : Arm64.State) : Prop where
  active : Active a x.q s 592
  bank : Working os.profile a.b (bytes a.initial.mem) (bytes s.mem) (held a) []
  cursor : reg s 20 = a.b.packet + next

structure Short (a : Invocation os) (x : Packet) (s : Arm64.State) : Prop where
  active : Active a x.q s 616
  bank : Working os.profile a.b (bytes a.initial.mem) (bytes s.mem) (held a) []

structure GapState (a : Invocation os) (x : Packet) (delay count prior gap len : Nat)
    (rs : List Range) (tail : Wire) (s : Arm64.State) : Prop where
  live : Active a x.q s (if prior < gap+2 then 592 else 452)
  bank : Working os.profile a.b (bytes a.initial.mem) (bytes s.mem)
    (loopSlots a (count+1) prior rs.length) (rows rs ++ retained x delay)
  segment : Segment a.b (bytes a.initial.mem) (pointer a.b x tail) (packetEnd a.b) tail
  cursor : reg s 20 = pointer a.b x tail
  stop : reg s 21 = packetEnd a.b
  low : reg s 25 = BitVec.ofNat 64 prior
  need : reg s 11 = BitVec.ofNat 64 (gap+2)
  width : reg s 10 = BitVec.ofNat 64 len
  num : reg s 24 = BitVec.ofNat 64 (count+1)
  index : reg s 26 = BitVec.ofNat 64 rs.length

variable {x : Packet} {delay count prior gap len n : Nat} {rs : List Range} {wire tail : Wire} {s : Arm64.State}

theorem loopKeep {m t : Bytes} {ys : Slots} {index : Nat}
    (h : Working os.profile a.b m t (loopSlots a count prior index) ys) :
    Working os.profile a.b m t (held a) [] := by
  exact (h.restrictWork (zs := []) (by simp)).restrict (by intro z hz;simp [loopSlots,hz])

def gapLog (a : Invocation os) (x : Packet) (rest : Children Arm64.State) (wire : Wire) :=
  extraParsedLog a rest (pointer a.b x wire) wire ++
    (match V2.reference wire with
      | .error _ => []
      | .ok _ => (gapGuardLog os a.b).map Observation.step)

theorem throughGap (e : Loaded l a) (d : PairGrant l a) (v : SingleGrant a) (rest : Children Arm64.State)
    (gate : Gate a x delay (count+1) prior rs wire s) :
    ∃ t, Route engine os.profile a.b (decoderChildren a (spaceChildren a (singleChildren a (pairChildren a rest)))) (gapLog a x rest wire) s t ∧
      (wire.length ≠ 0 → (pairLog os.profile a.b wire).length ≤ 240) ∧
      match V2.reference wire with
      | .error _ => Short a x t
      | .ok (_,gap,len,tail) => GapState a x delay count prior gap len rs tail t := by
  have act := gate.live
  rw [if_neg (Nat.succ_ne_zero _)] at act
  obtain ⟨u,run,bound,res⟩ := extraParsed e d v rest gate.segment act gate.bank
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
        (bank.bank.value 120 _ (by simp)) (bank.bank.value 128 _ (by simp))
        ptr (lp.trans gate.low)
    have top := gate.ordered.order.top.2.1
    have cap := field.gapFits
    have shift : BitVec.ofNat 64 gap + 2 = BitVec.ofNat 64 (gap+2) := by rw [BitVec.ofNat_add];rfl
    rw [shift] at done need
    rw [BitVec.toNat_ofNat,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega : prior < 2^64),
      Nat.mod_eq_of_lt (by omega : gap+2 < 2^64)] at done
    refine ⟨t,run.append (.block path (gapGuardScope e)),bound,done,?_,seg,cur,
      (endPtr.trans (st.trans gate.stop)),pr,need,size,
      (num.trans (ct.trans gate.num)),(idx.trans (ix.trans gate.index))⟩
    rw [same]
    exact bank.restrict (fun _ hv => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hv))

end Quic.FrameAck.ARM64
