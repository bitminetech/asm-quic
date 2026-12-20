import Proofs.QuicStreamOutWriterTrace
import Proofs.QuicStreamOutRISCV64WriterUnique

noncomputable section
namespace Quic.StreamOut.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load Profile)
open Quic.StreamOut.Registered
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

variable {q : Quic.StreamOut.State} {c : Control}


variable {layout : WriterMap .linuxRV} {job : Transfer} {m : Bytes}
    {slots : List (Nat × Address)}



variable {t : RAMMachine}

noncomputable def writerSchedule (layout : WriterMap .linuxRV) (ring : Load .linuxRV)
    (w : StreamFrame.Registered.Buffers) (d : StreamFrame.Registered.Decision w) : WriterLog :=
  StreamFrame.RISCV64.schedule w layout.calls ring d

def WriterObserved (a : Invocation) (layout : WriterMap .linuxRV) (ring : Load .linuxRV)
    (q : Quic.StreamOut.State) (job : Transfer) (log : WriterLog) :=
  WriterTrace (StreamFrame.RISCV64.readerModel) (writerSchedule layout ring)
    a.publicHeader (bytes a a.initial) (writer a.b a.calls layout q job) log
    (frameResult a.b (bytes a a.initial) q job)

structure WriterReturn (a : Invocation) (layout : WriterMap .linuxRV) (q : Quic.StreamOut.State)
    (job : Transfer) (s t : RAMMachine) : Prop where
  abi : StreamFrame.RISCV64.restores (writerGuest a layout q job s) t
  status : HasWord t 10 (BitVec.ofNat 64 (frameResult a.b (bytes a a.initial) q job).status)
  effect : StreamFrame.Registered.Effect .linuxRV (writer a.b a.calls layout q job)
    (bytes a s) (bytes a t) (frameResult a.b (bytes a a.initial) q job)

theorem AtWriter.run (h : AtWriter a m q job slots s) (e : Loaded l a)
    (z : WriterImage a layout ring) (data : DataView .linuxRV a.b (bytes a a.initial) m q)
    (count : job.count < 2^64) :
    ∃ t log, Route engine .linuxRV a.b (writerChild a layout ring) [.nested .frame log] s t ∧
      WriterObserved a layout ring q job log ∧
      writerCost .linuxRV log ≤ 24*a.b.q.arena + 8*job.count + 600 ∧
      WriterReturn a layout q job s t := by
  have loaded := (h.granted e z data count).1
  have fixed := h.kept data
  have loans := e.ownership.original e.geometry (orig := bytes a a.initial) (fun _ ok => mappedWord ok rfl)
  have img := z.nested q job s fixed loaded
  obtain ⟨es,info,⟨u,done⟩,budget⟩ := StreamFrame.RISCV64.singleRun loaded img
  obtain ⟨run,checked,unique⟩ := writerOccurrence loaded img done
  have value : StreamFrame.Registered.answer (writer a.b a.calls layout q job) (bytes a s) =
      frameResult a.b (bytes a a.initial) q job := loans.answer e.geometry fixed
  refine ⟨u,_,.call .frame (Call.data.present _) h.pc ⟨rfl,run⟩ ⟨rfl,checked⟩
    (fun _ run' => unique _ run'.2),⟨bytes a s,es,loans.headersKept e.geometry fixed,info,value,rfl⟩,
    budget,done.abi,?_,?_⟩
  · rw [← value];exact done.value
  · rw [← value];exact done.effect

theorem WriterReturn.framed (h : WriterReturn a layout q job s t)
    (f : CallFrame a s) (g : Geometry .linuxRV a.b) (room : q.wire.length ≤ a.b.q.room) :
    CallFrame a t := by
  obtain ⟨_,regs,ram,kept⟩ := h.abi
  refine ⟨fun j no => (f.regs j no).trans (regs j (fun v => no (.inl v))),
    fun i hit => (f.ram i hit).trans (ram i (.inl hit)),f.retains.trans kept,?_⟩
  intro j mem pres
  have safe : ¬ StreamFrame.RISCV64.volatileReg j := by
    simp at mem
    rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [StreamFrame.RISCV64.volatileReg,ScratchRegister]
  rw [← regs j safe]
  exact f.present j mem pres

theorem WriterObserved.paired {d : Invocation} {q' : Quic.StreamOut.State} {x y : WriterLog}
    (left : WriterObserved a layout ring q job x) (right : WriterObserved d layout ring q' job y)
    (buffers : a.b = d.b) (calls : a.calls = d.calls) (pub : a.publicHeader = d.publicHeader)
    (states : Same q q')
    (agree : StreamFrame.Registered.HeaderAgreement (writer a.b a.calls layout q job)
      (bytes a a.initial) (bytes d d.initial) a.publicHeader) :
    x = y ∧ StreamFrame.SameOutput (request a.b.q q job.offset job.count job.fin)
      (frameResult a.b (bytes a a.initial) q job) (frameResult d.b (bytes d d.initial) q' job) := by
  unfold WriterObserved at right
  rw [← buffers,← calls,← pub] at right
  rw [← buffers]
  exact WriterTrace.paired (StreamFrame.RISCV64.readerVerified) left right (sameWriter states) agree

end Quic.StreamOut.RISCV64
