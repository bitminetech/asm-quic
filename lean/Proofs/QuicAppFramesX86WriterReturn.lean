import Proofs.QuicAppFramesWriterTrace
import Proofs.QuicAppFramesX86WriterGrant
namespace Quic.AppFrames.X86_64
open X86
open Quic.Baseline Quic.AppFrames.Registered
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

variable {q : Quic.AppFrames.State} {c : Control}


open Quic.StreamFree.Registered (wordAt)
variable {layout : WriterMap os.profile} {job : Stream} {m : Bytes} {xs : List Slot}
    {slots : List (Nat × Address)} {t : Cpu}

def WriterObserved (a : Invocation os) (layout : WriterMap os.profile) (ring : Load os.profile)
    (q : Quic.AppFrames.State) (job : Stream) (log : WriterLog) :=
  ∃ s t es, let guest := writerGuest a layout q job s
    ∃ img : StreamOut.X86_64.Images guest layout.lower ring,
      StreamOut.X86_64.Complete guest img es t ∧
      Headers a.b (bytes s.mem) (bytes a.initial.mem) a.publicHeader ∧
      PacketView a.b (bytes s.mem) q.packet ∧ log = StreamOut.X86_64.fullLog guest ring es

structure WriterReturn (a : Invocation os) (layout : WriterMap os.profile) (q : Quic.AppFrames.State)
    (job : Stream) (s t : Cpu) : Prop where
  abi : StreamOut.X86_64.restores (writerGuest a layout q job s) t
  effect : WriterResult os.profile a.b a.calls layout q job (bytes s.mem) (bytes t.mem)

theorem AtWriter.run (h : AtWriter a m q job slots s) (e : Loaded l a)
    (z : WriterImage a layout ring)
    (data : DataView os.profile a.b (bytes a.initial.mem) m q (StreamSlot job :: xs))
    (hx : StreamSlot job ∈ a.b.slots) (original : job.view = originalView a.b (bytes a.initial.mem)) :
    ∃ t log, Route engine os.profile a.b (writerChild a layout ring) [.nested .stream log] s t ∧
      WriterObserved a layout ring q job log ∧
      writerCost os.profile log ≤ 168*a.b.q.arena + 48*job.source.queue.written + 6390 ∧
      WriterReturn a layout q job s t := by
  have loaded := h.granted e z data hx
  have fixed := h.kept data
  have loans := e.ownership.original e.geometry (orig := (bytes a.initial.mem)) (fun _ ok => Quic.TPWrite.X86_64.read_word _ _ ok)
  have img := z.nested q job s fixed loaded
  obtain ⟨es,u,done,gate⟩ := StreamOut.X86_64.singleRunWithGate loaded img
  obtain ⟨run,checked,unique⟩ := writerOccurrence loaded img done
  have pkt := h.bank.packetView e.geometry (s := q) data.packet
  have same := loans.fixed (calls := a.calls) (layout := layout) (s := q)
    e.geometry (fun _ _ => rfl) (e.geometry.stableArena fixed) hx pkt original
  exact ⟨u,_,.call .stream (Call.stream.present _) (congrArg some h.pc) ⟨rfl,run⟩ ⟨rfl,checked⟩
    (fun _ run' => unique _ run'.2),⟨s,u,es,img,done,loans.headersKept e.geometry fixed,pkt,rfl⟩,
    done.bound,done.abi,writerResult same done.delivered done.keep gate⟩

theorem WriterReturn.framed (h : WriterReturn a layout q job s t)
    (f : Framed a s) (g : Geometry os.profile a.b) (hx : StreamSlot job ∈ a.b.slots) (room : q.wire.length ≤ a.b.q.room) :
    Framed a t := by
  apply f.extend
  intro v no
  have live : StreamOut.Registered.untouched os.profile (writer a.b a.calls layout q job) v := by
    have bad := fun hit => no (g.writerWritable (calls := a.calls) (layout := layout)
      (job := job) hx room hit)
    exact ⟨fun r mem hit => bad (.inl ⟨r,mem,hit⟩),fun r => bad (.inr (.inl r)),
      fun r => bad (.inr (.inr (.inl r))),fun r => bad (.inr (.inr (.inr (.inl r)))),
      fun r => bad (.inr (.inr (.inr (.inr r))))⟩
  have same := h.effect.keep _ live
  have eq := (Quic.StreamAdvance.X86_64.bytes_address t.mem v).symm.trans
    (same.trans (Quic.StreamAdvance.X86_64.bytes_address s.mem v))
  exact congrArg UInt8.toBitVec eq

end Quic.AppFrames.X86_64
