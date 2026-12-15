import Proofs.QuicStreamAdvanceARM64DeleteLog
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


structure RemovalReady (a : Invocation os) (d : Load os.profile) (s : State) (n : Nat) : Prop where
  ctl : Control a s
  pc : s.pc = d.actualEntry
  ret : reg s 30 = Remove.returnPC d
  arg : reg s 0 = listPtr (buffers a) (streamKey a)
  req : reg s 1 = nestedOffset (buffers a)
  cap : (R.capacity s).toNat = 6
  idx : (R.index s).toNat = 0
  count : (R.count s).toNat = n

theorem eraseHead (e : Loaded l a) (srv : Services a d) {n : Nat}
    (k : RemovalReady a d s n) :
    ∃ t es, Segment a d es s t ∧ DeleteLog os.profile (buffers a) (streamKey a) n es ∧
      t.pc = Remove.returnPC d ∧ Control a t ∧
      stateBytes (bytes t.mem) (buffers a) = RangesRemove.byteAfter
        (stateBytes (bytes s.mem) (buffers a)) (ranges (streamKey a)) 0 6 := by
  have core := removeCore e srv k.ctl k.pc k.arg k.req k.cap
  have en := admit e srv core k.ctl k.arg k.req k.ret k.cap
  obtain ⟨t,run,pc,rest⟩ := resume e k.ctl en k.arg k.ret k.cap k.idx
  let es := (R.callTrace d.actualEntry s).map (removeEvent d.actualEntry)
  refine ⟨t,es,⟨?_,?_⟩,?_,pc,rest⟩
  · obtain ⟨same,entry⟩ := en
    refine .remove (removeOS os) same entry k.arg ?_ run rfl pc
    exact k.req.trans (by unfold nestedOffset frame; bv_omega)
  · intro ev mem
    obtain ⟨raw,member,rfl⟩ := List.mem_map.mp mem
    exact removeAllowed e srv en k.arg k.req k.cap run member
  · refine ⟨s,k.arg,k.req,k.count,k.cap,k.idx,?_⟩
    unfold es
    rw [← (remove_pos e srv).2.1]

end Quic.StreamAdvance.ARM64
