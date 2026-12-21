import Proofs.QuicOnAckRISCV64SampleBack

noncomputable section
namespace Quic.OnAck.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load Profile)
open Quic.OnAck.Registered
open Quic.StreamFree.Registered (wordAt written submem subvalid)
open Quic.HeapAlloc.Registered (offset_nat)

set_option maxRecDepth 50000
set_option maxHeartbeats 7000000

variable {l : Load .linuxRV} {a : Invocation} {s : RAMMachine}

open Quic.RISCV64.WordRAM
open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_in)
open Quic.StreamFree.Registered (subvalid subinside submem)
variable {m : Bytes}

variable {slots : List (Nat × Address)} {v w : Address}


def SampleShown (b : Buffers) (x : SampleInput) (es : SampleLog) :=
  ∃ c : RTTSample.RISCV64.Context, c.p.base = b.child .rtt ∧ c.p.conn = b.connection ∧
    c.p.latestPtr = latestPtr .linuxRV b ∧
    c.p.delayPtr = delayPtr .linuxRV b ∧
    c.p.nowPtr = b.clock ∧
    samplerValues c = x ∧
    es = RTTSample.RISCV64.expectedTrace c

theorem SampleShown.equal {b : Buffers} {x : SampleInput} {es fs : SampleLog}
    (left : SampleShown b x es) (right : SampleShown b x fs) : es = fs := by
  obtain ⟨c,b1,a1,l1,d1,n1,v1,rfl⟩ := left
  obtain ⟨c',b2,a2,l2,d2,n2,v2,rfl⟩ := right
  have same := v1.trans v2.symm
  have eq : RTTSample.RISCV64.PublicTrace := RTTSample.RISCV64.linux_equal.publicControlAndAddresses
  exact eq c c' ⟨b1.trans b2.symm,a1.trans a2.symm,l1.trans l2.symm,
    d1.trans d2.symm,n1.trans n2.symm,
    congrArg SampleInput.prior same,congrArg SampleInput.latest same,congrArg SampleInput.delay same,
    congrArg SampleInput.handshake same,congrArg SampleInput.cap same⟩

abbrev SampleTrace (α : Type) := SentLog (Sum SampleLog α)

def sampleRoute (α : Type) (a : Invocation) (log : SampleLog) : SampleTrace α :=
  [Observation.step (callEvent a.b .sample),.nested .rtt (.inr (.inr (.inr (.inl log))))]

theorem throughSample (e : Loaded l a) (code : SampleImage a) (y : GoneEnv a) (rest : Children RAMMachine)
    {q : Request} {k : SpaceID} {u : Bytes} {z : Evidence}
    (act : Active l a q s 514)
    (bank : Installed .linuxRV a.b u (bytes a s)
      (sampleSlots .linuxRV v w (localSlots a q k m z)))
    (args : SampleRegs a s) (batch : HasWord s 23 z.flags) (selected : HasWord s 24 (k.ptr a.b)) :
    ∃ log t, Route engine .linuxRV a.b (spaceChildren a (recordChildren a (goneChildren y (sampleChildren a rest))))
      (sampleRoute rest.Log a log) s t ∧
      Sweep l a q k m (sampleEffect a.b u v w) z t 518 ∧
      SampleShown a.b (sampleInput a.b u v w) log ∧ log.length ≤ 56 := by
  let start := callStep l.actualEntry (callOffset .sample) (a.b.child .rtt) s
  obtain ⟨edge,child⟩ := enterSample e code act bank args
  obtain ⟨t,raw,checked,abi,mem,regs,bound⟩ := child.execute e code
  have back := sampleBack e code act child batch selected abi mem regs
  let log := RTTSample.RISCV64.expectedTrace (child.context e code)
  have call : Route engine .linuxRV a.b (spaceChildren a (recordChildren a (goneChildren y (sampleChildren a rest))))
      [.nested .rtt (.inr (.inr (.inr (.inl log))))] start t :=
    .call .rtt (Call.sample.present .linuxRV) child.pc raw checked (fun _ run => sampleUniqueReturn raw run)
  exact ⟨log,t,.append (.block edge (callScope e .sample)) call,back,
    ⟨child.context e code,rfl,rfl,rfl,rfl,rfl,child.values e code,rfl⟩,bound⟩

end Quic.OnAck.RISCV64
