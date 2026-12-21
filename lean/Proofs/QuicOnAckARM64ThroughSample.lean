import Proofs.QuicOnAckARM64SampleBack

namespace Quic.OnAck.ARM64
open Quic.Baseline Quic.OnAck.Registered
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
variable {m : Bytes}

variable {slots : List (Nat × Address)} {v w : Address}


def SampleShown (os : OS) (b : Buffers) (x : SampleInput) (es : SampleLog) :=
  ∃ c : Arm64.State, RTTSample.ARM64.conn c = b.connection ∧
    RTTSample.ARM64.latestPtr c = latestPtr os.profile b ∧
    RTTSample.ARM64.delayPtr c = delayPtr os.profile b ∧
    RTTSample.ARM64.nowPtr c = b.clock ∧
    samplerValues c = x ∧
    es = RTTSample.ARM64.expectedTrace (b.child .rtt) c

theorem SampleShown.equal {b : Buffers} {x : SampleInput} {es fs : SampleLog}
    (left : SampleShown os b x es) (right : SampleShown os b x fs) : es = fs := by
  obtain ⟨c,a1,l1,d1,n1,v1,rfl⟩ := left
  obtain ⟨c',a2,l2,d2,n2,v2,rfl⟩ := right
  have same := v1.trans v2.symm
  have eq : RTTSample.ARM64.PublicTrace := (sampleEqual os).publicControlAndAddresses
  exact eq _ _ c c' ⟨rfl,a1.trans a2.symm,l1.trans l2.symm,
    d1.trans d2.symm,n1.trans n2.symm,
    congrArg SampleInput.prior same,congrArg SampleInput.latest same,congrArg SampleInput.delay same,
    congrArg SampleInput.handshake same,congrArg SampleInput.cap same⟩

abbrev SampleTrace (α : Type) := SentLog (Sum SampleLog α)

def sampleRoute (α : Type) (a : Invocation os) (log : SampleLog) : SampleTrace α :=
  [Observation.step (callEvent a.b .sample),.nested .rtt (.inr (.inr (.inr (.inl log))))]

theorem throughSample (e : Loaded l a) (code : SampleImage a) (y : GoneEnv a) (rest : Children Arm64.State)
    {q : Request} {k : SpaceID} {u : Bytes} {z : Evidence}
    (act : Active a q s 612)
    (bank : Installed os.profile a.b u (bytes s.mem)
      (sampleSlots os.profile v w (localSlots a q k m z)))
    (args : SampleRegs a s) (batch : reg s 25 = z.flags) (selected : reg s 26 = (k.ptr a.b)) :
    ∃ log t, Route engine os.profile a.b (spaceChildren a (recordChildren a (goneChildren y (sampleChildren a rest))))
      (sampleRoute rest.Log a log) s t ∧
      Sweep a q k m (sampleEffect a.b u v w) z t 616 ∧
      SampleShown os a.b (sampleInput a.b u v w) log ∧ log.length ≤ 56 := by
  let start := invoke a.b .sample s
  obtain ⟨edge,child⟩ := enterSample e act bank args
  obtain ⟨t,raw,checked,abi,mem,bound⟩ := child.execute e code
  have back := sampleBack e act child batch selected abi mem
  let log := RTTSample.ARM64.expectedTrace (a.b.child .rtt) start
  have call : Route engine os.profile a.b (spaceChildren a (recordChildren a (goneChildren y (sampleChildren a rest))))
      [.nested .rtt (.inr (.inr (.inr (.inl log))))] start t :=
    .call .rtt (Call.sample.present os.profile) (congrArg some child.pc) raw checked (fun _ run => sampleUniqueReturn raw run)
  exact ⟨log,t,.append (.block edge (callScope e .sample)) call,back,
    ⟨start,child.args.conn,child.args.latest,child.args.delay,child.args.now,child.values e,rfl⟩,bound⟩

end Quic.OnAck.ARM64
