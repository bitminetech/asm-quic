import Proofs.QuicConnFreeRISCV64HeapRoom

namespace Quic.ConnFree.RISCV64

open Quic.Baseline Quic.ConnFree.Registered
open Quic.Put24.Contract (Profile)
open Quic.HeapAlloc (Bytes)
open Quic.StreamFree (shape)
open Quic.HeapFree.Registered (Event)

set_option maxRecDepth 20000
set_option maxHeartbeats 1500000

variable {profile : Profile} {p : Buffers} {mem : Bytes}

def NestedBound (profile : Profile) (p : Buffers) (l : Layout) : Action → Prop
  | .stream s ss sh => Scoped profile p (streamLog p l s ss sh) ∧
      (streamLog p l s ss sh).length ≤ 160 + 2424 * s.blocks.length
  | _ => True

theorem call_bounds (g : Geometry profile p) (sz : Sizes profile p) {l : Layout} (room : Room p l)
    {m ph site i off next f} (arg : Argument l f m ph site i off next) :
    Scoped profile p (callLog p l i site) ∧ (callLog p l i site).length ≤ 24 := by
  cases arg with
  | tls _ => exact ⟨tlsCall_scope g sz room, by change 5 ≤ 24; decide⟩
  | history => exact ⟨historyCall_scope g sz, by change 4 ≤ 24; decide⟩
  | ring => exact ⟨ringCall_scope g sz, by change 5 ≤ 24; decide⟩
  | token _ => exact ⟨tokenCall_scope g sz room, by change 5 ≤ 24; decide⟩
  | tx ok _ => exact ⟨txCall_scope g sz room ok, by change 5 ≤ 24; decide⟩
  | rx ok _ => exact ⟨rxCall_scope g sz room ok, by change 5 ≤ 24; decide⟩

theorem segment_bounds (g : Geometry profile p) (sz : Sizes profile p)
    (aligned : p.sp.toNat % 8 = 0) (r : Resources mem p) {ph m op next out}
    (part : Segment r.layout p.extent r.fields ph m op next out)
    (child : NestedBound profile p r.layout op) :
    Scoped profile p (trace (publicKey r) op) ∧
      (trace (publicKey r) op).length ≤ charge op := by
  have room := r.room
  cases part with
  | enter => exact ⟨openLog_scope g sz, by change 17 ≤ 24; decide⟩
  | inspect read =>
    simp only [trace, publicKey, charge]
    split
    · rw [List.append_nil]
      exact ⟨ringTest_scope g sz room, by change 3 ≤ 16; decide⟩
    · rename_i present
      have h := (read.present present).2.2.1
      exact ⟨(ringTest_scope g sz room).append (historyTest_scope g sz room (by omega)),
        by change 10 ≤ 16; decide⟩
  | @call m ph site i off next h arg valid =>
    obtain ⟨first, start⟩ := call_bounds g sz room arg
    obtain ⟨rest, last⟩ := heapLog_safe g sz aligned site valid
    refine ⟨first.append rest, ?_⟩
    simp only [trace, publicKey, List.length_append, charge]
    omega
  | spaces => exact ⟨spaceStart_scope g sz, by change 2 ≤ 4; decide⟩
  | clear valid => exact ⟨spaceEnd_scope g sz room valid, by change 5 ≤ 8; decide⟩
  | head _ => exact ⟨readHead_scope g sz room, by change 2 ≤ 4; decide⟩
  | @stream m u s ss h k input remove =>
    have valid : s.index < r.layout.streams := (StreamFree.Links.locate input.directory.links).2.1
    change Scoped profile p (streamLog p r.layout s ss (shape h)) ∧
      (streamLog p r.layout s ss (shape h)).length ≤ 160 + 2424 * s.blocks.length at child
    refine ⟨(((((streamTest_scope g sz).append (slotCall_scope g sz)).append
      (slotLog_scope g sz room)).append (streamCall_scope g sz room valid)).append child.1).append
      (again_scope g sz), ?_⟩
    simp only [trace, publicKey, List.length_append, charge]
    change 21 +
      (streamLog p r.layout s ss (shape h)).length + 1 ≤ 224 + 2424 * s.blocks.length
    omega
  | exit => exact ⟨(streamTest_scope g sz).append (epilogue_scope g sz room),
      by change 23 ≤ 40; decide⟩

end Quic.ConnFree.RISCV64
