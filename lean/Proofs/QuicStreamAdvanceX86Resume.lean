import Proofs.QuicStreamAdvanceX86Effect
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


open Quic.HeapFree.X86_64 (ambient preserved)

structure Borrowed (a : Invocation os) (s : Cpu) : Prop where
  sp : s.regs.rsp = frame (buffers a)
  regs : ∀ j, preserved j → s.regs.get j = a.initial.regs.get j
  ambient : ambient s = ambient a.initial
  memory : MemoryFrame (allowed os (buffers a)) a.initial.mem s.mem
  saved : Saved (buffers a) (offsetWord (bytes a.initial.mem) (buffers a)) s.mem

theorem resume (e : Loaded l a) (ctl : Borrowed a s)
    (entry : admitted os d s)
    (arg : s.regs.rdi = listPtr (buffers a) (streamKey a))
    (ret : Quic.RangesRemove.X86_64.returnAddress s = Remove.returnPC d)
    (cap : (R.capacity s).toNat = 6) (idx : (R.index s).toNat = 0) :
    ∃ t, R.Traced d.actualEntry (R.callTrace d.actualEntry s) s t ∧
      t.rip = Remove.returnPC d ∧ Control a t ∧
      stateBytes (bytes t.mem) (buffers a) = RangesRemove.byteAfter
        (stateBytes (bytes s.mem) (buffers a)) (ranges (streamKey a)) 0 6 := by
  have core : R.CallEntry d.actualEntry s := by
    obtain ⟨h,entry⟩ := entry
    cases os <;> exact entry.core
  obtain ⟨t,env,run,pc,sp,live,_,mem,saved⟩ := Quic.RangesRemove.X86_64.call_framed _ _ core
  obtain ⟨frameOk,eq⟩ := removeEffect e mem arg cap idx
  refine ⟨t,run,pc.trans ret,?_,eq⟩
  exact ⟨sp.trans (congrArg (· + 8) ctl.sp),live,
    fun j hj => (saved j hj).trans (ctl.regs j hj),env.trans ctl.ambient,
    ctl.memory.trans (frameOk.weaken (fun _ => Or.inl)),ctl.saved.stateWrite e.geometry frameOk⟩

end Quic.StreamAdvance.X86_64
