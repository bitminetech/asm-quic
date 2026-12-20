import Proofs.QuicStreamOutWriterLink
import Expected.QuicStreamOutARM64WriterCall
import Proofs.QuicStreamOutARM64IndexGrant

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


open Quic.StreamAdvance.ARM64 (MemoryFrame)
variable {layout : WriterMap os.profile} {job : Transfer} {m : Bytes}
    {slots : List (Nat × Address)}

structure AtWriter (a : Invocation os) (m : Bytes) (q : Quic.StreamOut.State) (job : Transfer)
    (slots : List (Nat × Address)) (s : Arm64.State) : Prop where
  frame : Framed a s
  bank : Installed os.profile a.b m (bytes s.mem) (requestWords os.profile a.b q job ++ slots)
  pc : s.pc = a.b.child .frame
  live : s.status = .Running
  sp : s.sp = childSP os.profile a.b
  link : reg s 30 = resume a.b .data
  arena : reg s 0 = a.b.arena
  stream : reg s 1 = a.b.stream
  request : reg s 2 = localPtr os.profile a.b 0
  packet : reg s 3 = a.b.packet
  output : reg s 4 = alignedOutput a.b q.wire.length
  report : reg s 5 = localPtr os.profile a.b 64

theorem AtWriter.kept (h : AtWriter a m q job slots s)
    (data : DataView os.profile a.b (bytes a.initial.mem) m q) :
    DataKeep os.profile a.b (bytes a.initial.mem) (bytes s.mem) :=
  fun v ok => (h.bank.outside v ok.2.2.2.2).trans (data.keep v ok)

theorem AtWriter.granted (h : AtWriter a m q job slots s) (e : Loaded l a)
    (z : WriterImage a layout ring) (data : DataView os.profile a.b (bytes a.initial.mem) m q)
    (count : job.count < 2^64) :
    StreamFrame.ARM64.Loaded (a.calls (writerSite os.profile)) (writerGuest a layout q job s) ∧
    StreamFrame.Registered.outcome (writer a.b a.calls layout q job) s.mem.read64 (byteView (bytes s.mem)) =
      StreamFrame.reference (Quic.StreamOut.request a.b.q q job.offset job.count job.fin)
        (view a.b a.initial.mem.read64 (byteView (bytes a.initial.mem))).metadata
        (view a.b a.initial.mem.read64 (byteView (bytes a.initial.mem))).payload := by
  have g := e.geometry
  have room := data.within.room
  have geom := g.writerGeometry e.incoming.1 e.located e.link z.text room job
  have prior : Views a.initial.mem.read64 (bytes a.initial.mem) := fun _ ok => Quic.TPWrite.ARM64.read_word _ _ ok
  have now : Views s.mem.read64 (bytes s.mem) := fun _ ok => Quic.TPWrite.ARM64.read_word _ _ ok
  have fields := h.bank.writerInputs g prior now e.fields data count a.calls layout
  obtain ⟨loans,result⟩ := e.ownership.transfer g prior now (g.stableArena (h.kept data))
    (writer a.b a.calls layout q job) rfl rfl rfl
  have ret : resume a.b .data = continuation (a.calls (writerSite os.profile)) := resume_eq e _
  have loc := writerLocation e.located layout z.text q job
  have top := Framed.text e h.frame
  refine ⟨⟨rfl,z.text.link,loc,geom,h.pc,h.live,h.sp,h.link.trans ret,h.arena,h.stream,h.request,
    h.packet,h.output,h.report,fields,loans,?_,?_,?_,?_,?_⟩,result⟩
  · apply g.writerLink e.incoming.1 e.located e.link top.linked _ room
    intro v n hit
    exact (MemoryFrame.executable h.frame v n).trans (e.executable v n hit)
  · intro t same perm
    have img := z.image t (fun v hit => (same v hit).trans
      (MemoryFrame.outside h.frame v (z.text.stable v hit).notWritable))
      (fun v => (perm v).trans (MemoryFrame.perm h.frame v))
    exact ⟨img.1,img.2⟩
  · exact fun v n hit => (MemoryFrame.executable h.frame v n).trans (z.executable v n hit)
  · exact fun v n hit => Framed.read e h.frame v n (g.writerReads hit)
  · intro v n hit
    cases n with
    | zero => rfl
    | succ n => exact Framed.write e h.frame v _ (g.writerWrites room (Nat.succ_pos n) hit)

end Quic.StreamOut.ARM64
