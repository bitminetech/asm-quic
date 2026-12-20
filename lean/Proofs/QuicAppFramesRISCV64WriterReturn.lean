import Proofs.QuicAppFramesWriterTrace
import Proofs.QuicAppFramesRISCV64WriterGrant
noncomputable section
namespace Quic.AppFrames.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load Profile)
open Quic.AppFrames.Registered
open Quic.StreamFree.Registered (wordAt written submem subvalid)
open Quic.HeapAlloc.Registered (offset_nat)

set_option maxRecDepth 50000
set_option maxHeartbeats 7000000

variable {l : Load .linuxRV} {a : Invocation} {s : RAMMachine}

open Quic.RISCV64.WordRAM
open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_in)
open Quic.StreamFree.Registered (subvalid subinside submem)
variable {ring : Load .linuxRV}

variable {q : Quic.AppFrames.State} {c : Control}


open Quic.StreamFree.Registered (wordAt)
variable {layout : WriterMap .linuxRV} {job : Stream} {m : Bytes} {xs : List Slot}
    {slots : List (Nat × Address)} {t : RAMMachine}

def WriterObserved (a : Invocation) (layout : WriterMap .linuxRV) (ring : Load .linuxRV)
    (q : Quic.AppFrames.State) (job : Stream) (log : WriterLog) :=
  ∃ s t es, let guest := writerGuest a layout q job s
    ∃ img : StreamOut.RISCV64.Images guest layout.lower ring,
      StreamOut.RISCV64.Complete guest img es t ∧
      Headers a.b (bytes a s) (bytes a a.initial) a.publicHeader ∧
      PacketView a.b (bytes a s) q.packet ∧ log = StreamOut.RISCV64.fullLog guest ring es

structure WriterReturn (a : Invocation) (layout : WriterMap .linuxRV) (q : Quic.AppFrames.State)
    (job : Stream) (s t : RAMMachine) : Prop where
  abi : StreamOut.RISCV64.restores (writerGuest a layout q job s) t
  effect : WriterResult .linuxRV a.b a.calls layout q job (bytes a s) (bytes a t)

theorem AtWriter.run (h : AtWriter a m q job slots s) (e : Loaded l a)
    (z : WriterImage a layout ring)
    (data : DataView .linuxRV a.b (bytes a a.initial) m q (StreamSlot job :: xs))
    (hx : StreamSlot job ∈ a.b.slots) (original : job.view = originalView a.b (bytes a a.initial)) :
    ∃ t log, Route engine .linuxRV a.b (writerChild a layout ring) [.nested .stream log] s t ∧
      WriterObserved a layout ring q job log ∧
      writerCost .linuxRV log ≤ 168*a.b.q.arena + 48*job.source.queue.written + 6390 ∧
      WriterReturn a layout q job s t := by
  have loaded := h.granted e z data hx
  have fixed := h.kept data
  have loans := e.ownership.original e.geometry (orig := (bytes a a.initial)) (fun _ ok => mappedWord ok rfl)
  have img := z.nested q job s fixed loaded
  obtain ⟨es,u,done,gate⟩ := StreamOut.RISCV64.singleRunWithGate loaded img
  obtain ⟨run,checked,unique⟩ := writerOccurrence loaded img done
  have pkt := h.bank.packetView e.geometry (s := q) data.packet
  have same := loans.fixed (calls := a.calls) (layout := layout) (s := q)
    e.geometry (fun _ _ => rfl) (e.geometry.stableArena fixed) hx pkt original
  exact ⟨u,_,.call .stream (Call.stream.present _) h.pc ⟨rfl,run⟩ ⟨rfl,checked⟩
    (fun _ run' => unique _ run'.2),⟨s,u,es,img,done,loans.headersKept e.geometry fixed,pkt,rfl⟩,
    done.bound,done.abi,writerResult same done.delivered done.keep gate⟩

theorem WriterReturn.framed (h : WriterReturn a layout q job s t)
    (f : CallFrame a s) (g : Geometry .linuxRV a.b) (hx : StreamSlot job ∈ a.b.slots) (room : q.wire.length ≤ a.b.q.room) :
    CallFrame a t := by
  obtain ⟨_,regs,ram,kept⟩ := h.abi
  refine ⟨fun j no => (f.regs j no).trans (regs j (fun v => no (.inl v))),
    fun i hit => (f.ram i hit).trans (ram i (.inl hit)),f.retains.trans kept,?_⟩
  intro j mem pres
  have safe : ¬ StreamOut.RISCV64.volatileReg j := by
    simp at mem
    rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [StreamOut.RISCV64.volatileReg,ScratchRegister]
  rw [← regs j safe]
  exact f.present j mem pres

end Quic.AppFrames.RISCV64
