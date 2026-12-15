import Proofs.QuicStreamAdvanceARM64Effect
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


theorem resume (e : Loaded l a) (ctl : Control a s)
    (entry : admitted os d s)
    (arg : s.readReg64 (.gpr 0) = listPtr (buffers a) (streamKey a))
    (ret : s.readReg64 (.gpr 30) = Remove.returnPC d)
    (cap : (R.capacity s).toNat = 6) (idx : (R.index s).toNat = 0) :
    ∃ t, R.Traced d.actualEntry (R.callTrace d.actualEntry s) s t ∧
      t.pc = Remove.returnPC d ∧ Control a t ∧
      stateBytes (bytes t.mem) (buffers a) = RangesRemove.byteAfter
        (stateBytes (bytes s.mem) (buffers a)) (ranges (streamKey a)) 0 6 := by
  have core : R.CallEntry d.actualEntry s := by
    obtain ⟨h,entry⟩ := entry
    cases os <;> exact entry.core
  obtain ⟨t,vec,run,pc,sp,live,_,mem,saved⟩ := Quic.RangesRemove.ARM64.call_framed _ _ core
  obtain ⟨frameOk,eq⟩ := removeEffect e mem arg cap idx
  refine ⟨t,run,pc.trans ret,?_,eq⟩
  exact ⟨sp.trans ctl.sp,live,vec.trans ctl.vregs,(saved 29 (by decide)).trans ctl.fp,
    fun j hj fp lr => (saved j (by omega)).trans (ctl.regs j hj fp lr),
    ctl.memory.trans (frameOk.weaken (fun _ => Or.inl)),ctl.saved.stateWrite e.geometry frameOk⟩

end Quic.StreamAdvance.ARM64
