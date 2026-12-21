import Expected.QuicFramesOutARM64Platform
import Expected.QuicFramesOutAckCall
import Expected.QuicAckFrameARM64Machine
import Expected.QuicFramesOutARM64PutCall

noncomputable section
namespace Quic.FramesOut.ARM64

open Arm64
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)
open Quic.FramesOut.Registered
open Quic.TPRead.Registered (readsImage)

def ackInvocation {os : OS} (a : Invocation os) (calls : AckFrame.Registered.Calls os.profile)
    (s : Arm64.State) : AckFrame.ARM64.Invocation os :=
  ⟨s,a.calls (ackSite os.profile),calls,(ackBuffers os.profile a.b (a.b.entry+212))⟩

structure AckImage {os : OS} (a : Invocation os) where
  text : AckText os.profile a.b
  calls : AckFrame.Registered.Calls os.profile
  link : AckFrame.Registered.Resolved (a.calls (ackSite os.profile)) calls
  target : ∀ i, a.b.child .varint = (calls i).actualEntry
  put : PutImage a
  separate : (ackText os.profile a.b).Disjoint (putCode a.b)
  aligned : (a.b.child .ack).toNat % 4 = 0
  executable : ∀ v n, inside (ackText os.profile a.b) v n → a.initial.mem.canExec v n = true
  wire : ∀ v n, inside a.b.wire v n → a.initial.mem.canRead v n = true
  image : ∀ m : Memory, (∀ v, (ackText os.profile a.b).Contains v → m.read8 v = a.initial.mem.read8 v) →
    (∀ v, m.perm v = a.initial.mem.perm v) → AckFrame.ARM64.Text (ackInvocation a calls a.initial) m

abbrev AckLog := List (AckFrame.Registered.Observation AckFrame.ARM64.CallLog)

def ackChildren {os : OS} (a : Invocation os) (z : AckImage a) (rest : Children Arm64.State) :=
  withAck (α := AckLog) rest (fun s t =>
    let c := ackInvocation a z.calls s
    AckFrame.Registered.First AckFrame.ARM64.engine os.profile c.b
      (AckFrame.ARM64.children c) s t)
    fun s t es =>
      let c := ackInvocation a z.calls s
      ∃ env job,
        AckFrame.ARM64.Admitted (a.calls (ackSite os.profile)) ⟨c,env,job⟩ ∧
        AckFrame.Registered.Route AckFrame.ARM64.engine os.profile c.b
          (AckFrame.ARM64.children c) es s t ∧
        AckFrame.Registered.cost AckFrame.ARM64.charge es ≤ 4096

end Quic.FramesOut.ARM64
