import Proofs.QuicStreamOutStage
import Proofs.QuicStreamOutARM64Prefix
import Proofs.QuicStreamOutARM64WriterLaunch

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

variable {q : Quic.StreamOut.State} {c : Control}


open Quic.StreamFree.Registered (wordAt)
variable {m : Bytes} {job : Transfer} {sel : Selector}


variable {layout : WriterMap os.profile} {tag : Address} {t : Arm64.State}

/-- On return the report and the packet have already been updated.
    The scheduler still has the old cursor until it consumes the report. -/
structure Dispatched (a : Invocation os) (q : Quic.StreamOut.State) (job : Transfer)
    (sel : Selector) (tag : Address) (r : StreamFrame.Result) (t : Arm64.State) : Prop where
  active : Active a t 1136 q.wire.length
  data : DataView os.profile a.b (bytes a.initial.mem) (bytes t.mem) (afterFrame a.b q job r)
  saved : Installed os.profile a.b (bytes t.mem) (bytes t.mem)
    (requestWords os.profile a.b q job ++ stagedSlots a tag)
  report : r.status = 0 →
    wordAt (bytes t.mem) (localPtr os.profile a.b 64) = BitVec.ofNat 64 r.report.1 ∧
    wordAt (bytes t.mem) (localPtr os.profile a.b 72) = BitVec.ofNat 64 r.report.2
  status : reg t 0 = BitVec.ofNat 64 r.status
  selector : reg t 24 = sel.word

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
  have pc : t.pc = resume a.b .data :=
    post.abi.1.trans ((resume_eq e .data).symm)
  refine ⟨?_,data',bank,g.reportAfter post.effect,post.status,?_⟩
  · obtain ⟨_,sp,live,vec,regs,_⟩ := post.abi
    exact ⟨f,pc,sp.trans act.sp,
      (regs 27 (by decide)).trans act.arena,
      (regs 23 (by decide)).trans act.packet,
      (regs 20 (by decide)).trans act.stream,
      (regs 19 (by decide)).trans act.connection,
      (regs 21 (by decide)).trans act.cursor,
      (regs 22 (by decide)).trans act.limit,
      (regs 25 (by decide)).trans act.slot,
      (regs 28 (by decide)).trans act.report,
      (regs 26 (by decide)).trans act.space,
      live,vec.trans act.vectors,(regs 18 (by decide)).trans act.platform⟩
  · exact (post.abi.2.2.2.2.1 24 (by decide)).trans pre.tagValue

end Quic.StreamOut.ARM64
