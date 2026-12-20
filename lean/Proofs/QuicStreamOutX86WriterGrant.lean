import Proofs.QuicStreamOutWriterLink
import Expected.QuicStreamOutX86WriterCall
import Proofs.QuicStreamOutX86IndexGrant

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


variable {layout : WriterMap os.profile} {job : Transfer} {m : Bytes}
    {slots : List (Nat × Address)}

structure AtWriter (a : Invocation os) (m : Bytes) (q : Quic.StreamOut.State) (job : Transfer)
    (slots : List (Nat × Address)) (s : Cpu) : Prop where
  frame : Framed a s
  bank : Installed os.profile a.b m (bytes s.mem) (requestWords os.profile a.b q job ++ slots)
  pc : s.rip = a.b.child .frame
  live : s.ms = none
  direction : s.flags.df = false
  sp : s.regs.rsp = childSP os.profile a.b
  link : s.mem.readSize .q s.regs.rsp = resume a.b .data
  arena : s.regs.rdi = a.b.arena
  stream : s.regs.rsi = a.b.stream
  request : s.regs.rdx = localPtr os.profile a.b 0
  packet : s.regs.rcx = a.b.packet
  output : s.regs.r8 = alignedOutput a.b q.wire.length
  report : s.regs.r9 = localPtr os.profile a.b 64

theorem AtWriter.kept (h : AtWriter a m q job slots s)
    (data : DataView os.profile a.b (bytes a.initial.mem) m q) :
    DataKeep os.profile a.b (bytes a.initial.mem) (bytes s.mem) :=
  fun v ok => (h.bank.outside v ok.2.2.2.2).trans (data.keep v ok)

theorem AtWriter.granted (h : AtWriter a m q job slots s) (e : Loaded l a)
    (z : WriterImage a layout ring) (data : DataView os.profile a.b (bytes a.initial.mem) m q)
    (count : job.count < 2^64) :
    StreamFrame.X86_64.Loaded (a.calls (writerSite os.profile)) (writerGuest a layout q job s) ∧
    StreamFrame.Registered.outcome (writer a.b a.calls layout q job) (s.mem.readSize .q) (byteView (bytes s.mem)) =
      StreamFrame.reference (Quic.StreamOut.request a.b.q q job.offset job.count job.fin)
        (view a.b (a.initial.mem.readSize .q) (byteView (bytes a.initial.mem))).metadata
        (view a.b (a.initial.mem.readSize .q) (byteView (bytes a.initial.mem))).payload := by
  have g := e.geometry
  have room := data.within.room
  have geom := g.writerGeometry e.incoming.1 e.located e.link z.text room job
  have prior : Views (a.initial.mem.readSize .q) (bytes a.initial.mem) := fun _ ok => Quic.TPWrite.X86_64.read_word _ _ ok
  have now : Views (s.mem.readSize .q) (bytes s.mem) := fun _ ok => Quic.TPWrite.X86_64.read_word _ _ ok
  have fields := h.bank.writerInputs g prior now e.fields data count a.calls layout
  obtain ⟨loans,result⟩ := e.ownership.transfer g prior now (g.stableArena (h.kept data))
    (writer a.b a.calls layout q job) rfl rfl rfl
  have ret : resume a.b .data = continuation (a.calls (writerSite os.profile)) := resume_eq e _
  have loc := writerLocation e.located layout z.text q job
  have back := h.link
  rw [h.sp,ret] at back
  have top := Framed.text e h.frame
  refine ⟨⟨rfl,z.text.link,loc,geom,h.pc,h.live,h.sp,back,h.arena,h.stream,h.request,h.packet,
    h.output,h.report,fields,loans,h.direction,?_,?_,z.executable,?_,?_,?_⟩,result⟩
  · apply g.writerLink e.incoming.1 e.located e.link _ _ room
    · rw [show fetchImage os.profile = x86Image by cases os <;> rfl]
      exact top.wrapper
    · intro v n hit i hi
      exact (e.executable _ (offset_in g.code hit hi)).1
  · intro t same
    constructor
    intro i hi
    have eq : StreamFrame.Registered.fetchImage os.profile = StreamFrame.Registered.x86Image :=
      by cases os <;> rfl
    have live : (writerText os.profile a.b).Contains (a.b.child .frame + BitVec.ofNat 64 i) :=
      regionByte (i := i) z.text.valid (by rw [writerText];simp only [eq];exact hi)
    exact (same _ live).trans ((h.frame _ (z.text.stable _ live).notWritable).trans (z.image i hi))
  · exact (e.executable _ (g.writerRet e.incoming.1 e.located e.link)).2
  · exact fun _ hit => e.readable _ (g.writerReadable hit)
  · exact fun _ hit => e.writable _ (g.writerWritable room hit)

end Quic.StreamOut.X86_64
