import Proofs.QuicStreamOutARM64DeleteEffect

namespace Quic.StreamOut.ARM64
open Quic.Baseline Quic.StreamOut.Registered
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
variable {ring : Load os.profile}

variable {m : Bytes} {n : Nat}

open Quic.StreamFree.Registered (wordAt)


variable {q : Quic.StreamOut.State}

theorem BeforeDelete.run (pre : BeforeDelete a m n s) (e : Loaded l a) (z : RemoveImage a)
    (rest : Children Arm64.State) (data : LossImage a.b (wordAt m) q.losses)
    (pos : 0 < q.losses.count) (fit : q.losses.count ≤ 4) :
    let u := invoke a.b .remove s
    AtDelete a m u →
    ∃ t, (removeChildren a rest).run .remove u t ∧
      (removeChildren a rest).witness .remove u t (.inl (deleteLog os.profile a.b q.losses.count)) ∧
      (∀ v, (removeChildren a rest).run .remove u v → t = v) ∧
      Removed a.b (bytes u.mem) (bytes t.mem) ∧ Active a t 908 n := by
  intro u h
  have act := pre.active
  have grant := h.granted e z
  have log := h.trace (q := q) e data pos fit
  obtain ⟨t,ambient,run,pc,sp,live,_,mem,regs⟩ := RangesRemove.ARM64.call_framed _ _ grant
  obtain ⟨effect,f⟩ := h.effect (q := q) e data pos fit mem
  refine ⟨t,run,⟨grant,log.symm,?_⟩,fun _ alt => RangesRemove.ARM64.schedulerTraceDet run alt,
    effect,?_⟩
  · rw [← log];exact run
  have vectors : t.vregs = u.vregs := ambient
  refine ⟨f,pc.trans h.link,sp.trans act.sp,?_,?_,?_,?_,?_,?_,?_,?_,?_,live,vectors.trans act.vectors,?_⟩
  · exact (regs 27 (by decide)).trans act.arena
  · exact (regs 23 (by decide)).trans act.packet
  · exact (regs 20 (by decide)).trans act.stream
  · exact (regs 19 (by decide)).trans act.connection
  · exact (regs 21 (by decide)).trans act.cursor
  · exact (regs 22 (by decide)).trans act.limit
  · exact (regs 25 (by decide)).trans act.slot
  · exact (regs 28 (by decide)).trans act.report
  · exact (regs 26 (by decide)).trans act.space
  · exact (regs 18 (by decide)).trans act.platform

end Quic.StreamOut.ARM64
