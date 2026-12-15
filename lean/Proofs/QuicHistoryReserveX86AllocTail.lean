import Expected.QuicHistoryReserveX86_64
import Proofs.QuicHistoryReserveX86Load
import Proofs.QuicHistoryReserveBaseline
import Proofs.QuicHistoryReserveX86ReleaseBlock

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

theorem allocTail (h : At c c.d.a.readByte 272 s)
    (state : s.regs.rdi = c.d.b.state) (ptr : s.regs.rsi = c.d.allocBuffers.requested)
    (outPtr : s.regs.rdx = c.d.allocBuffers.payload)
    (r1 : s.regs.r15 = c.d.b.state)
    (r2 : s.regs.r12 = Offset c.d.b.state (c.d.key.g.trailer))
    (r3 : s.regs.r13 = BitVec.ofNat 64 (c.d.key.g.old))
    (r4 : localWord c s 8 = BitVec.ofNat 64 (c.d.key.g.count))
    (r5 : localWord c s 16 = Offset c.d.b.state (c.d.key.g.source))
    (rq : HeapAlloc.Registered.requestWord (bytes s.mem) c.d.allocBuffers =
      requestBytes c.d.a) :
    ∃ t, Invariant c .allocated ((response c.d.a).after c.d.a.readByte) t ∧
      Route c s (cpu c.d.key 272 5 none (some ((frame c.d.b).base,8)) :: allocEvents os c.d.key) t ∧
      (allocEvents os c.d.key).length ≤ 1400 := by
  let link := HeapAlloc.Registered.returnPC c.d.allocLoad
  let q := invoke c s c.d.b.allocator link
  obtain ⟨first,view,ret⟩ := allocCall h
  have args : HeapAlloc.X86_64.buffers c.d.allocLoad.actualEntry (allocInvocation c q) =
      c.d.allocBuffers := by
    have sp : q.regs.rsp = (frame c.d.b).base := rfl
    have stk : (frame c.d.b).base = (c.d.b.stack os.profile).base := by rw [stackFrame];rfl
    simp only [HeapAlloc.X86_64.buffers,allocInvocation,c.data.loaded.allocatorPC]
    rw [show q.regs.rdi = _ from state,show q.regs.rsi = _ from ptr,show q.regs.rdx = _ from outPtr,sp,
      show q.mem.readSize .q (frame c.d.b).base = link from ret,stk]
    rfl
  have sep (i : Nat) (lo : 8 ≤ i) (hi : i+8 ≤ stackLimit os.profile) :
      readLE (bytes q.mem) (slot c.d.b os.profile i).toNat 8 =
        readLE (bytes s.mem) (slot c.d.b os.profile i).toNat 8 := by
    change readLE (bytes (spill c s 0 link).mem) _ 8 = _
    rw [spillView c s (linkSpace os)]
    exact putApart (slotSeparate c.d (i := 0) (j := i) (by have := (linkSpace os).stack;omega)
      (by omega) (.inl lo))
  have req : HeapAlloc.Registered.requestWord (bytes q.mem) c.d.allocBuffers = requestBytes c.d.a := by
    have fit := argBounds os.profile
    have p := profileStack os
    exact (sep (argumentOffset os.profile) (by omega) (by omega)).trans rq
  obtain ⟨t,out⟩ := runAllocator (s := q) rfl h.1.live view.images view.codeBytes args view.state req
  have vt : View c ((response c.d.a).after c.d.a.readByte) 6 t :=
    view.afterAlloc out.memory out.result
  have sp : t.regs.rsp = fp c.d.b := by
    rw [out.sp];change (frame c.d.b).base + 8 = _
    simp only [frame,fp];bv_omega
  have locals (i : Nat) (hi : i ≤ 16) : localWord c t i = localWord c s i := by
    have top : 8+i+8 ≤ stackLimit os.profile := by
      rw [show stackLimit os.profile = 136 by cases os <;> rfl];omega
    have fit : (slot c.d.b os.profile (8+i)).toNat + 8 ≤ 2^64 :=
      Nat.le_trans (slotWithin c.d top).2 c.d.valid.frame
    have adj : Offset (fp c.d.b) i = slot c.d.b os.profile (8+i) := by
      unfold slot;rw [stackFrame];simp only [fp,stack,Offset,BitVec.ofNat_add];bv_omega
    have apart : Separate (argumentOffset os.profile+8) (8+i) := by
      rw [show argumentOffset os.profile = 40 by cases os <;> rfl];right;omega
    unfold localWord
    rw [adj,read8View _ _ fit,read8View _ _ fit,out.memory,readStackAlloc c.d top apart,sep _ (by omega) top]
  exact ⟨t,⟨⟨vt,vt.images,vt.outside,out.live,sp,out.ambient.trans h.1.ambient⟩,
    out.pc.trans (allocLink c).2,
    (out.regs .r15 (by simp [HeapAlloc.X86_64.preserved])).trans r1,
    (out.regs .r12 (by simp [HeapAlloc.X86_64.preserved])).trans r2,
    (out.regs .r13 (by simp [HeapAlloc.X86_64.preserved])).trans r3,
    (locals 8 (by decide)).trans r4,(locals 16 (by decide)).trans r5,out.payload⟩,first.cons out.run,out.bound⟩


end Quic.HistoryReserve.X86_64
