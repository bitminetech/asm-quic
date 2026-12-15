import Proofs.QuicStreamAdvanceX86DeleteLog
import Expected.QuicStreamAdvanceX86Services
import Proofs.QuicStreamAdvanceDeletion
import Proofs.QuicRangesRemoveX86Baseline


namespace Quic.StreamAdvance.X86_64

open X86
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event)
open Quic.Put24.Contract (Load Profile)
open Quic.StreamAdvance.Registered

open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.HeapFree.Registered (inside)
set_option maxRecDepth 32000
set_option maxHeartbeats 2800000


variable {os : OS} {a : Invocation os} {l d : Load os.profile} {s : Cpu}


structure RemovalReady (a : Invocation os) (d : Load os.profile) (s : Cpu) (n : Nat) : Prop where
  ctl : Borrowed a s
  pc : s.rip = d.actualEntry
  ret : Quic.RangesRemove.X86_64.returnAddress s = Remove.returnPC d
  arg : s.regs.rdi = listPtr (buffers a) (streamKey a)
  req : s.regs.rsi = nestedOffset (buffers a)
  live : s.ms = none
  cap : (R.capacity s).toNat = 6
  idx : (R.index s).toNat = 0
  count : (R.count s).toNat = n

theorem eraseHead (e : Loaded l a) (srv : Services a d) {n : Nat}
    (k : RemovalReady a d s n) :
    ∃ t es, Segment a d es s t ∧ DeleteLog os.profile (buffers a) (streamKey a) n es ∧
      t.rip = Remove.returnPC d ∧ Control a t ∧
      stateBytes (bytes t.mem) (buffers a) = RangesRemove.byteAfter
        (stateBytes (bytes s.mem) (buffers a)) (ranges (streamKey a)) 0 6 := by
  have back := k.ret.trans (remove_pos e srv).2.2
  have core := removeCore e srv k.ctl.memory k.pc k.live k.arg k.ctl.sp back k.cap
  have en := admit e srv core k.ctl.memory k.ctl.sp k.arg k.req k.ret k.cap
  obtain ⟨t,run,pc,rest⟩ := resume e k.ctl en k.arg k.ret k.cap k.idx
  let es := (R.callTrace d.actualEntry s).map (removeEvent d.actualEntry)
  refine ⟨t,es,⟨?_,?_⟩,?_,pc,rest⟩
  · obtain ⟨same,entry⟩ := en
    refine .remove (removeOS os) same entry k.arg ?_ run rfl pc
    exact k.req.trans (by unfold nestedOffset frame; bv_omega)
  · intro ev mem
    obtain ⟨raw,member,rfl⟩ := List.mem_map.mp mem
    exact removeAllowed e srv en k.arg k.req k.ctl.sp k.cap run member
  · refine ⟨s,k.arg,k.req,k.ctl.sp,k.count,k.cap,k.idx,?_⟩
    unfold es
    rw [← (remove_pos e srv).2.1]

end Quic.StreamAdvance.X86_64
