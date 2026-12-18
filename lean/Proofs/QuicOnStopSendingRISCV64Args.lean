import Proofs.QuicOnStopSendingRISCV64Drop
import Proofs.QuicOnStopSendingRoom
import Expected.QuicOnStopSendingRISCV64Lease
import Proofs.QuicStreamDropRISCV64


noncomputable section
namespace Quic.OnStopSending.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes Heap Block Write readLE)
open Quic.HeapFree.Registered (Event inside returnPC)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.OnStopSending.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)

set_option maxRecDepth 25000
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

open Quic.StreamDrop.Registered (publicKey offsetWord)

def dropArgs (a : Invocation) (s : RAMMachine) : StreamDrop.Registered.Buffers :=
  ⟨a.calls.drop.actualEntry,a.calls.release.actualEntry,
    reg s .x10,reg s .x11,reg s .x2,reg s .x1,a.b.extent⟩

variable {a : Invocation} {load : Load .linuxRV} {s t : RAMMachine}

theorem coordinates (e : Loaded load a) (k : Dropping a s) :
    dropArgs a s = a.b.drop .linuxRV := by
  unfold dropArgs
  have av : s.regs.get? .x10 = some a.b.state := k.arg
  have st : s.regs.get? .x2 = some (a.b.childSP .linuxRV) := k.sp
  rw [← e.located.drop,← e.located.heap,reg11 k.req]
  simp only [reg,av,st,k.link]; rfl

abbrev InputAt (a : Invocation) (s : RAMMachine) :=
  StreamDrop.Registered.Input (mappedBytesView a.physical s) (dropArgs a s)

def dropCall (a : Invocation) (s : RAMMachine) (q : InputAt a s) :
    Quic.StreamDrop.RISCV64.Invocation :=
  ⟨s,a.calls.drop,a.calls.release,a.b.extent,a.physical,a.footprint,q⟩

theorem dropCoords (e : Loaded load a) (k : Dropping a s) (q : InputAt a s) :
    Quic.StreamDrop.RISCV64.buffers (dropCall a s q) = a.b.drop .linuxRV := by
  exact coordinates e k

theorem dropGrant (e : Loaded load a) (k : Dropping a s) (o : Owned a.input)
    (active : process (resolved a.input)) :
    ∃ q : InputAt a s, publicKey q = dropKey .linuxRV o ∧ q.offsets = o.tx ∧ q.receive = o.rx ∧
      ∀ {last : Bytes}, StreamDrop.Outcome q.heap (offsetWord (mappedBytesView a.physical s) (dropArgs a s))
        q.offsets q.receive last → Outcome a.input o last :=
  grant e.geometry o active (coordinates e k) k.after.arena k.after.offset

theorem dropFacts (e : Loaded load a) (lease : DropLease a) (k : Dropping a s) :
    DropPlatform a s ∧ StreamDrop.Registered.callerBinding a.calls.drop (a.b.drop .linuxRV)
      (mappedRead a.physical s) ∧
    StreamDrop.Registered.Setup a.calls.drop (a.b.drop .linuxRV)
      (mappedRead a.physical s) := by
  refine ⟨lease s k.frame.1.platform,?_⟩
  apply dropIncoming e.geometry e.located e.link e.incoming.1
  · intro i hi
    have hit : Executable .linuxRV a.b (a.b.entry + BitVec.ofNat 64 i) :=
      ⟨_,List.mem_cons_self,e.geometry.site hi⟩
    have frozen := k.frame.1.ram _ (e.protectedCode _ (.inl hit))
    rw [← e.wrapper i hi]
    unfold mappedRead
    rw [frozen]

end Quic.OnStopSending.RISCV64
