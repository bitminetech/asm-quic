import Proofs.QuicStreamOutStage
import Proofs.QuicStreamOutX86Prefix
import Proofs.QuicStreamOutX86WriterLaunch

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

variable {q : Quic.StreamOut.State} {c : Control}


open Quic.StreamFree.Registered (wordAt)
variable {m : Bytes} {job : Transfer} {sel : Selector}


variable {layout : WriterMap os.profile} {tag : Address} {t : Cpu}

/-- On return the report and the packet have already been updated.
    The scheduler still has the old cursor until it consumes the report. -/
structure Dispatched (a : Invocation os) (q : Quic.StreamOut.State) (job : Transfer)
    (sel : Selector) (tag : Address) (r : StreamFrame.Result) (t : Cpu) : Prop where
  active : Active a t 1263 q.wire.length
  data : DataView os.profile a.b (bytes a.initial.mem) (bytes t.mem) (afterFrame a.b q job r)
  saved : Installed os.profile a.b (bytes t.mem) (bytes t.mem)
    (requestWords os.profile a.b q job ++ stagedSlots a tag)
  report : r.status = 0 →
    wordAt (bytes t.mem) (localPtr os.profile a.b 64) = BitVec.ofNat 64 r.report.1 ∧
    wordAt (bytes t.mem) (localPtr os.profile a.b 72) = BitVec.ofNat 64 r.report.2
  status : t.regs.rax = BitVec.ofNat 64 r.status
  selector : tag.setWidth 32 = sel.word.setWidth 32

theorem BeforeWriter.back (e : Loaded l a) (pre : BeforeWriter a m q job sel tag s)
    (data : DataView os.profile a.b (bytes a.initial.mem) m q) :
    let u := invoke a.b .data s
    AtWriter a m q job (stagedSlots a tag) u →
    WriterReturn a layout q job u t →
    Dispatched a q job sel tag (frameResult a.b (bytes a.initial.mem) q job) t := by
  intro u h post
  have act := pre.active
  have g := e.geometry
  have f := post.framed h.frame g data.within.room
  obtain ⟨data',bank⟩ := h.bank.writerPost g (stagedSafe a tag) data post.effect
  have pc : t.rip = resume a.b .data :=
    post.abi.1.trans ((resume_eq e .data).symm)
  refine ⟨?_,data',bank,g.reportAfter post.effect,post.status,pre.tagValue⟩
  obtain ⟨_,sp,live,regs,ambient⟩ := post.abi
  have top : t.regs.rsp = a.b.fp os.profile := by
    change t.regs.rsp = u.regs.rsp + 8 at sp
    rw [sp,h.sp,childSP,show os.profile.stack = 8 by cases os <;> rfl]
    bv_omega
  have df := congrArg Prod.fst ambient
  exact ⟨f,pc,top,
    (regs .r15 (by simp [Quic.HeapFree.X86_64.preserved])).trans act.arena,
    (regs .r14 (by simp [Quic.HeapFree.X86_64.preserved])).trans act.packet,
    (regs .rbp (by simp [Quic.HeapFree.X86_64.preserved])).trans act.stream,
    (regs .rbx (by simp [Quic.HeapFree.X86_64.preserved])).trans act.connection,
    (regs .r12 (by simp [Quic.HeapFree.X86_64.preserved])).trans act.cursor,
    (regs .r13 (by simp [Quic.HeapFree.X86_64.preserved])).trans act.limit,
    live,df.trans act.direction,ambient.trans act.ambient⟩

end Quic.StreamOut.X86_64
