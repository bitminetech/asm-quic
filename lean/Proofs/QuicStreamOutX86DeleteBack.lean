import Proofs.QuicStreamOutX86DeleteEffect

namespace Quic.StreamOut.X86_64
open X86
open Quic.Baseline Quic.StreamOut.Registered
open Quic.Put24.Contract (Load Profile)
open Quic.HeapFree.Registered (Event)
open Quic.HeapAlloc (Bytes)

set_option maxRecDepth 50000
set_option maxHeartbeats 6000000

variable {os : OS} {l : Load os.profile} {a : Invocation os}

variable {s : Cpu}
open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_in)
open Quic.StreamFree.Registered (subvalid subinside submem)
variable {ring : Load os.profile}

variable {m : Bytes} {n : Nat}

open Quic.StreamFree.Registered (wordAt)


variable {q : Quic.StreamOut.State}

theorem BeforeDelete.run (pre : BeforeDelete a m n s) (e : Loaded l a) (z : RemoveImage a)
    (rest : Children Cpu) (data : LossImage a.b (wordAt m) q.losses)
    (pos : 0 < q.losses.count) (fit : q.losses.count ≤ 4) :
    let u := invoke a.b .remove s
    AtDelete a m u →
    ∃ t, (removeChildren a rest).run .remove u t ∧
      (removeChildren a rest).witness .remove u t (.inl (deleteLog os.profile a.b q.losses.count)) ∧
      (∀ v, (removeChildren a rest).run .remove u v → t = v) ∧
      Removed a.b (bytes u.mem) (bytes t.mem) ∧ Active a t 1009 n := by
  intro u h
  have act := pre.active
  have grant := h.granted e z
  have log := h.trace (q := q) e data pos fit
  obtain ⟨t,ambient,run,pc,sp,live,_,mem,regs⟩ := RangesRemove.X86_64.call_framed _ _ grant
  obtain ⟨effect,f⟩ := h.effect (q := q) e data pos fit mem
  refine ⟨t,run,⟨grant,log.symm,?_⟩,fun _ alt => RangesRemove.X86_64.schedulerTraceDet run alt,
    effect,?_⟩
  · rw [← log];exact run
  have top : t.regs.rsp = a.b.fp os.profile := by
    rw [sp,h.sp,childSP,show os.profile.stack = 8 by cases os <;> rfl]
    bv_omega
  have same : Quic.HeapFree.X86_64.ambient t = Quic.HeapFree.X86_64.ambient u := ambient
  refine ⟨f,pc.trans h.link,top,?_,?_,?_,?_,?_,?_,live,(congrArg Prod.fst ambient).trans act.direction,
    same.trans act.ambient⟩
  · exact (regs .r15 (by unfold RangesRemove.X86_64.preserved; simp)).trans act.arena
  · exact (regs .r14 (by unfold RangesRemove.X86_64.preserved; simp)).trans act.packet
  · exact (regs .rbp (by unfold RangesRemove.X86_64.preserved; simp)).trans act.stream
  · exact (regs .rbx (by unfold RangesRemove.X86_64.preserved; simp)).trans act.connection
  · exact (regs .r12 (by unfold RangesRemove.X86_64.preserved; simp)).trans act.cursor
  · exact (regs .r13 (by unfold RangesRemove.X86_64.preserved; simp)).trans act.limit

end Quic.StreamOut.X86_64
