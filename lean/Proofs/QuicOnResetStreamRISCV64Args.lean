import Proofs.QuicOnResetStreamRISCV64Drop
import Proofs.QuicOnResetStreamWindow
import Expected.QuicOnResetStreamRISCV64Lease
import Proofs.QuicStreamDropRxRISCV64


noncomputable section
namespace Quic.OnResetStream.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes Heap Block Write readLE)
open Quic.HeapFree.Registered (Event inside returnPC)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.OnResetStream.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)

set_option maxRecDepth 25000
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

open Quic.StreamDropRx.Registered (publicKey offsetWord)

def dropArgs (a : Invocation) (s : RAMMachine) : StreamDropRx.Registered.Buffers :=
  ⟨a.calls.drop.actualEntry,a.calls.release.actualEntry,
    reg s .x10,reg s .x11,reg s .x2,reg s .x1,a.b.extent⟩

variable {a : Invocation} {load : Load .linuxRV} {s t : RAMMachine}

theorem coordinates (e : Loaded load a) (k : Dropping a s) :
    dropArgs a s = a.b.drop .linuxRV := by
  unfold dropArgs
  have av : s.regs.get? .x10 = some a.b.state := k.arg
  have st : s.regs.get? .x2 = some (a.b.childSP .linuxRV) := k.sp
  have off : s.regs.get? .x11 = some (a.b.output+8) := k.req
  rw [← e.located.drop,← e.located.heap]
  simp only [reg,av,st,k.link,off]; rfl

abbrev InputAt (a : Invocation) (s : RAMMachine) :=
  StreamDropRx.Registered.Input (mappedBytesView a.physical s) (dropArgs a s)

def dropCall (a : Invocation) (s : RAMMachine) (q : InputAt a s) :
    Quic.StreamDropRx.RISCV64.Invocation :=
  ⟨s,a.calls.drop,a.calls.release,a.b.extent,a.physical,a.footprint,q⟩

theorem dropCoords (e : Loaded load a) (k : Dropping a s) (q : InputAt a s) :
    Quic.StreamDropRx.RISCV64.buffers (dropCall a s q) = a.b.drop .linuxRV := by
  exact coordinates e k

theorem dropGrant (e : Loaded load a) (k : Dropping a s) (o : Owned a.input)
    (active : accepted (resolved a.input) (conn a.input) a.input.size) :
    ∃ q : InputAt a s, publicKey q = dropKey .linuxRV o ∧ q.offsets = o.rx ∧
      ∀ {last : Bytes}, Released q last → Outcome a.input o last :=
  grant e.geometry o active (coordinates e k) k.after.arena k.after.offset

theorem dropFacts (e : Loaded load a) (lease : DropLease a) (k : Dropping a s) :
    DropPlatform a s ∧ StreamDropRx.Registered.callerBinding a.calls.drop (a.b.drop .linuxRV)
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

end Quic.OnResetStream.RISCV64
