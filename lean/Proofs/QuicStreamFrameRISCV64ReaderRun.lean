import Proofs.QuicStreamReadRVEqual
import Proofs.QuicStreamFrameReaderFacts
import Proofs.QuicStreamFrameGateProtect
import Expected.QuicStreamFrameRISCV64GateImage
import Proofs.QuicStreamFrameRISCV64ReaderGrant

noncomputable section
namespace Quic.StreamFrame.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.StreamFrame.Registered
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

open Quic.Put24.Contract (Profile)
variable {fit : representable a.b.q} {t : RAMMachine} {es : ReaderLog}

def readerModel := StreamRead.RISCV64.machine

theorem readerVerified : Quic.Baseline.Equal (StreamRead.requirements readerModel) := by
  exact StreamRead.RISCV64.linux_equal

def ReaderABI (a : Invocation) (s t : RAMMachine) :=
  let d := (a.calls (readerSite .linuxRV))
  let before := readerState a s
  let after := {before with machine := t}
  t.regs.get? .PC = some (StreamRead.continuation d) ∧
    StreamRead.RISCV64.frame before after ∧ RetainsRAM s t ∧ (t.regs.get? .x10).isSome

structure ReadBack (a : Invocation) (fit : representable a.b.q) (s t : RAMMachine) (es : ReaderLog) : Prop where
  report : ReaderReport readerModel a.b fit (bytes a a.initial) a.publicHeader es
  bounded : es.length ≤ StreamRead.workBound (readerKey .linuxRV a.b fit)
  cert : readerCert .linuxRV a.b es
  abi : ReaderABI a s t
  effect : ReaderEffect a.b fit (bytes a a.initial) (bytes a s) (bytes a t) (reg t .x10)

theorem readerReturns (a : Invocation) (s : RAMMachine)
    (u : StreamRead.RISCV64.Guest) (keep : {u with machine := s} = readerState a s) :
    {readerState a s with machine := u.machine} = u := by
  cases u
  unfold readerState at *
  cases keep
  rfl

theorem readerByteView (a : Invocation) (s : RAMMachine) :
    mappedRead a.physical s = byteView (bytes a s) := by
  funext v
  exact (congrArg UInt8.toBitVec (rvByte a s v)).symm

theorem AtReader.execute (h : AtReader a fit s) (e : Loaded l a)
    (grant : StreamRead.RISCV64.Loaded (a.calls (readerSite .linuxRV)) (readerState a s))
    (reach : reachesReader a.b.q fit) :
    ∃ t es, readerRun a s t es ∧ ReadBack a fit s t es := by
  let d := (a.calls (readerSite .linuxRV))
  let src := readerState a s
  have key := h.key e
  have curr (v : Address) (hv : v.toNat+8 ≤ 2^64) :
      StreamRead.RISCV64.read64 src v = wordView (bytes a s) v :=
    mappedWord hv rfl
  · have checked := StreamRead.RISCV64.linux_equal
    obtain ⟨log,u,ran⟩ := checked.terminationAndBounds.1 d src grant
    have kept : {u with machine := s} = src := ran.2
    have eq := readerReturns a s u kept
    have output : StreamRead.RISCV64.machine.byte u = byteView (bytes a u.machine) := by
      conv => lhs;rw [← eq]
      exact readerByteView a u.machine
    have facts := readerFacts (model := StreamRead.RISCV64.machine) (d := d) (s := src) (final := u)
      (pub := a.publicHeader) checked grant ran key rfl e.geometry reach curr (readerByteView a s)
      output h.setup.bank
    refine ⟨u.machine,log,?_,facts.report,facts.bounded,facts.cert,?_,facts.effect⟩
    · exact ran.1
    · have keeps := StreamRead.RISCV64.Loaded.resident (l := d) (s := src) (t := u) grant ran
      have present := StreamRead.RISCV64.Loaded.statusPresent (l := d) (s := src) (t := u) grant ran
      exact ⟨facts.abi.1,by rw [eq];exact facts.abi.2,keeps,present⟩

end Quic.StreamFrame.RISCV64
