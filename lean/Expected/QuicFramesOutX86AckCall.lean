import Expected.QuicFramesOutX86Platform
import Expected.QuicFramesOutAckCall
import Expected.QuicAckFrameX86Machine
import Expected.QuicFramesOutX86PutCall

noncomputable section
namespace Quic.FramesOut.X86_64

open X86
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)
open Quic.FramesOut.Registered
open Quic.TPRead.Registered (readsImage)

def ackInvocation {os : OS} (a : Invocation os) (calls : AckFrame.Registered.Calls os.profile)
    (s : Cpu) : AckFrame.X86_64.Invocation os :=
  ⟨s,a.calls (ackSite os.profile),calls,(ackBuffers os.profile a.b (a.b.entry+236)),
    a.readable,a.writable,a.executable⟩

structure AckImage {os : OS} (a : Invocation os) where
  text : AckText os.profile a.b
  calls : AckFrame.Registered.Calls os.profile
  link : AckFrame.Registered.Resolved (a.calls (ackSite os.profile)) calls
  target : ∀ i, a.b.child .varint = (calls i).actualEntry
  put : PutImage a
  separate : (ackText os.profile a.b).Disjoint (putCode a.b)
  executable : ∀ v, (ackText os.profile a.b).Contains v → a.executable v ∧ canonical v = true
  wire : ∀ v, a.b.wire.Contains v → a.readable v ∧ canonical v = true
  image : readsImage a.initial.mem.read (a.b.child .ack) AckFrame.Registered.x86Image

abbrev AckLog := List (AckFrame.Registered.Observation AckFrame.X86_64.CallLog)

def ackChildren {os : OS} (a : Invocation os) (z : AckImage a) (rest : Children Cpu) :=
  withAck (α := AckLog) rest (fun s t =>
    let c := ackInvocation a z.calls s
    AckFrame.Registered.First AckFrame.X86_64.engine os.profile c.b
      (AckFrame.X86_64.children c) s t)
    fun s t es =>
      let c := ackInvocation a z.calls s
      ∃ env job,
        AckFrame.X86_64.Admitted (a.calls (ackSite os.profile)) ⟨c,env,job⟩ ∧
        AckFrame.Registered.Route AckFrame.X86_64.engine os.profile c.b
          (AckFrame.X86_64.children c) es s t ∧
        AckFrame.Registered.cost AckFrame.X86_64.charge es ≤ 4096

end Quic.FramesOut.X86_64
