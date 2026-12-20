import Proofs.QuicStreamOutWriterTrace
import Proofs.QuicStreamOutARM64WriterUnique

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



variable {t : Arm64.State}

noncomputable def writerSchedule (os : OS) (layout : WriterMap os.profile) (ring : Load os.profile)
    (w : StreamFrame.Registered.Buffers) (d : StreamFrame.Registered.Decision w) : WriterLog :=
  StreamFrame.ARM64.schedule os.profile w layout.calls ring d

def WriterObserved (a : Invocation os) (layout : WriterMap os.profile) (ring : Load os.profile)
    (q : Quic.StreamOut.State) (job : Transfer) (log : WriterLog) :=
  WriterTrace (StreamFrame.ARM64.readerModel os) (writerSchedule os layout ring)
    a.publicHeader (bytes a.initial.mem) (writer a.b a.calls layout q job) log
    (frameResult a.b (bytes a.initial.mem) q job)

structure WriterReturn (a : Invocation os) (layout : WriterMap os.profile) (q : Quic.StreamOut.State)
    (job : Transfer) (s t : Arm64.State) : Prop where
  abi : StreamFrame.ARM64.restores (writerGuest a layout q job s) t
  status : reg t 0 = BitVec.ofNat 64 (frameResult a.b (bytes a.initial.mem) q job).status
  effect : StreamFrame.Registered.Effect os.profile (writer a.b a.calls layout q job)
    (bytes s.mem) (bytes t.mem) (frameResult a.b (bytes a.initial.mem) q job)

theorem AtWriter.run (h : AtWriter a m q job slots s) (e : Loaded l a)
    (z : WriterImage a layout ring) (data : DataView os.profile a.b (bytes a.initial.mem) m q)
    (count : job.count < 2^64) :
    ∃ t log, Route engine os.profile a.b (writerChild a layout ring) [.nested .frame log] s t ∧
      WriterObserved a layout ring q job log ∧
      writerCost os.profile log ≤ 24*a.b.q.arena + 8*job.count + 600 ∧
      WriterReturn a layout q job s t := by
  have loaded := (h.granted e z data count).1
  have fixed := h.kept data
  have loans := e.ownership.original e.geometry (orig := bytes a.initial.mem) (fun _ ok => Quic.TPWrite.ARM64.read_word _ _ ok)
  have img := z.nested q job s fixed loaded
  obtain ⟨es,info,⟨u,done⟩,budget⟩ := StreamFrame.ARM64.singleRun loaded img
  obtain ⟨run,checked,unique⟩ := writerOccurrence loaded img done
  have value : StreamFrame.Registered.answer (writer a.b a.calls layout q job) (bytes s.mem) =
      frameResult a.b (bytes a.initial.mem) q job := loans.answer e.geometry fixed
  refine ⟨u,_,.call .frame (Call.data.present _) (congrArg some h.pc) ⟨rfl,run⟩ ⟨rfl,checked⟩
    (fun _ run' => unique _ run'.2),⟨bytes s.mem,es,loans.headersKept e.geometry fixed,info,value,rfl⟩,
    budget,done.abi,?_,?_⟩
  · rw [← value];exact done.value
  · rw [← value];exact done.effect

theorem WriterReturn.framed (h : WriterReturn a layout q job s t)
    (f : Framed a s) (g : Geometry os.profile a.b) (room : q.wire.length ≤ a.b.q.room) :
    Framed a t := by
  apply f.extend
  obtain ⟨_,_,_,_,_,perm,read⟩ := h.abi
  refine ⟨?_,perm,read⟩
  intro v no
  have live : StreamFrame.Registered.untouched os.profile (writer a.b a.calls layout q job) v := by
    have bad := fun hit => no (g.writerWritable (calls := a.calls) (layout := layout)
      (job := job) room hit)
    exact ⟨fun r => bad (.inl r),fun r => bad (.inr (.inl r)),fun r => bad (.inr (.inr (.inl r))),
      fun r => bad (.inr (.inr (.inr r)))⟩
  have same := h.effect.outside _ live
  have eq := (Quic.StreamAdvance.ARM64.bytes_address t.mem v).symm.trans
    (same.trans (Quic.StreamAdvance.ARM64.bytes_address s.mem v))
  exact congrArg UInt8.toBitVec eq

theorem WriterObserved.paired {d : Invocation os} {q' : Quic.StreamOut.State} {x y : WriterLog}
    (left : WriterObserved a layout ring q job x) (right : WriterObserved d layout ring q' job y)
    (buffers : a.b = d.b) (calls : a.calls = d.calls) (pub : a.publicHeader = d.publicHeader)
    (states : Same q q')
    (agree : StreamFrame.Registered.HeaderAgreement (writer a.b a.calls layout q job)
      (bytes a.initial.mem) (bytes d.initial.mem) a.publicHeader) :
    x = y ∧ StreamFrame.SameOutput (request a.b.q q job.offset job.count job.fin)
      (frameResult a.b (bytes a.initial.mem) q job) (frameResult d.b (bytes d.initial.mem) q' job) := by
  unfold WriterObserved at right
  rw [← buffers,← calls,← pub] at right
  rw [← buffers]
  exact WriterTrace.paired (StreamFrame.ARM64.readerVerified os) left right (sameWriter states) agree

end Quic.StreamOut.ARM64
