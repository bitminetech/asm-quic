import Expected.QuicHistoryReserveX86_64
import Proofs.QuicHistoryReserveX86Load
import Proofs.QuicHistoryReserveBaseline
import Proofs.QuicHistoryReserveX86Link

namespace Quic.HistoryReserve.X86_64
open X86 Registered
open Quic.Baseline (Address Region)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapAlloc.Registered (inside)
open Quic.Put24.Contract (Profile Load)
open Quic.SetLossTimer.RFC9002 (Prefix First)

set_option maxRecDepth 28000
set_option maxHeartbeats 3500000
set_option linter.unusedSimpArgs false

variable {os : OS} {c : Call os} {s t u : Cpu}

variable {base want order : Nat}

theorem releaseTail (ok : selection c.d.l.resources = some (want,order,base))
    (h : At c (acquired c.d.a c.d.l.cap base want) 439 s)
    (state : s.regs.rdi = c.d.b.state) (ptr : s.regs.rsi = c.d.freeBuffers.offset)
    (rq : HeapFree.Registered.offsetWord (bytes s.mem) c.d.freeBuffers =
      payload c.d.a.historyBlock) :
    ∃ t, Invariant c .success (replacement c.d.l ok).bytes t ∧
      Route c s (cpu c.d.key 439 5 none (some ((frame c.d.b).base,8)) :: freeEvents os c.d.key base want order) t ∧
      (freeEvents os c.d.key base want order).length ≤ 2400 := by
  let link := HeapFree.Registered.returnPC c.d.freeLoad
  let q := invoke c s c.d.b.release link
  obtain ⟨first,view,ret⟩ := freeCall h
  have args : releaseBuffers c q = c.d.freeBuffers := by
    have sp : q.regs.rsp = (frame c.d.b).base := rfl
    have stk : (frame c.d.b).base = (c.d.b.stack os.profile).base := by rw [stackFrame];rfl
    unfold releaseBuffers
    rw [show q.regs.rdi = _ from state,show q.regs.rsi = _ from ptr,sp,
      show q.mem.readSize .q (frame c.d.b).base = link from ret,stk,c.data.loaded.releasePC]
    rfl
  have df : q.flags.df = false := (congrArg Prod.fst h.1.ambient).trans c.direction
  have req : HeapFree.Registered.offsetWord (bytes q.mem) c.d.freeBuffers =
      payload c.d.a.historyBlock := by
    change readLE (bytes (spill c s 0 link).mem) (slot c.d.b os.profile (argumentOffset os.profile+16)).toNat 8 = _
    have eq : Separate 0 (argumentOffset os.profile+16) := .inl (by omega)
    rw [spillView c s (linkSpace os),putApart (slotSeparate c.d
      (by have := (linkSpace os).stack;omega) (by have := (releaseSlot os.profile).stack;omega) eq)]
    exact rq
  obtain ⟨t,out⟩ := runRelease (s := q) rfl h.1.live view.images df view.codeBytes
    args ok view.state req
  have vt : View c (replacement c.d.l ok).bytes 6 t := view.afterRelease out.outside out.result
  have sp : t.regs.rsp = fp c.d.b := by
    rw [out.sp];change (frame c.d.b).base + 8 = _
    simp only [frame,fp];bv_omega
  exact ⟨t,⟨⟨vt,vt.images,vt.outside,out.live,sp,out.ambient.trans h.1.ambient⟩,
    out.pc.trans (freeLink c).2,trivial⟩,first.cons out.run,out.bound⟩


end Quic.HistoryReserve.X86_64
