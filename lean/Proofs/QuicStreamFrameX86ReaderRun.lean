import Proofs.QuicStreamReadX86Equal
import Proofs.QuicStreamFrameReaderFacts
import Proofs.QuicStreamFrameGateProtect
import Expected.QuicStreamFrameX86GateImage
import Proofs.QuicStreamFrameX86ReaderGrant

namespace Quic.StreamFrame.X86_64
open X86
open Quic.Baseline Quic.StreamFrame.Registered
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

variable {fit : representable a.b.q} {t : Cpu} {es : ReaderLog}

def readerModel : (os : OS) → StreamRead.Model os.profile
  | .linux => StreamRead.X86_64.machine .linux
  | .macos => StreamRead.X86_64.machine .macos
  | .windows => StreamRead.X86_64.machine .windows

theorem readerVerified (os : OS) : Quic.Baseline.Equal (StreamRead.requirements (readerModel os)) := by
  cases os
  · exact StreamRead.X86_64.linux_equal
  · exact StreamRead.X86_64.macos_equal
  · exact StreamRead.X86_64.windows_equal

def ReaderABI {os : OS} (a : Invocation os) (s t : Cpu) :=
  let d := (a.calls (readerSite os.profile))
  let before := readerState a s
  let after := readerState a t
  t.rip = StreamRead.continuation d ∧ t.ms = none ∧
    t.regs.rsp = StreamRead.address s.regs.rsp 8 ∧ StreamRead.X86_64.frame before after

structure ReadBack {os : OS} (a : Invocation os) (fit : representable a.b.q) (s t : Cpu) (es : ReaderLog) : Prop where
  report : ReaderReport (readerModel os) a.b fit (bytes a.initial.mem) a.publicHeader es
  bounded : es.length ≤ StreamRead.workBound (readerKey os.profile a.b fit)
  cert : readerCert os.profile a.b es
  abi : ReaderABI a s t
  effect : ReaderEffect a.b fit (bytes a.initial.mem) (bytes s.mem) (bytes t.mem) (t.regs.rax)

theorem readerReturns {os : OS} (a : Invocation os) (s : Cpu)
    (u : StreamRead.X86_64.State) (keep : {u with cpu := s} = readerState a s) :
    readerState a u.cpu = u := by
  cases u
  unfold readerState at *
  cases keep
  rfl

theorem readerByteView (s : Cpu) :
    s.mem.read = byteView (bytes s.mem) := by
  funext v
  exact (congrArg UInt8.toBitVec (byteAtAddress s.mem v)).symm

theorem AtReader.execute (h : AtReader a fit s) (e : Loaded l a)
    (grant : ReaderLoaded os (a.calls (readerSite os.profile)) (readerState a s))
    (reach : reachesReader a.b.q fit) :
    ∃ t es, readerRun a s t es ∧ ReadBack a fit s t es := by
  let d := (a.calls (readerSite os.profile))
  let src := readerState a s
  have key := h.key e
  have curr (v : Address) (hv : v.toNat+8 ≤ 2^64) :
      s.mem.readSize .q v = wordView (bytes s.mem) v :=
    Quic.TPWrite.X86_64.read_word _ _ hv
  cases os
  · have checked := StreamRead.X86_64.linux_equal
    obtain ⟨log,u,ran⟩ := checked.terminationAndBounds.1 d src grant
    have facts := readerFacts (model := (StreamRead.X86_64.machine .linux)) (d := d) (s := src) (final := u)
      (pub := a.publicHeader) checked grant ran key rfl e.geometry reach curr (readerByteView s)
      (readerByteView u.cpu) h.setup.bank
    have kept : {u with cpu := s} = src := facts.abi.2.2.2.2.2
    have eq := readerReturns a s u kept
    refine ⟨u.cpu,log,?_,facts.report,facts.bounded,facts.cert,?_,facts.effect⟩
    · unfold readerRun;dsimp only;rw [eq];exact ran
    · unfold ReaderABI
      dsimp only
      rw [eq]
      exact facts.abi
  · have checked := StreamRead.X86_64.macos_equal
    obtain ⟨log,u,ran⟩ := checked.terminationAndBounds.1 d src grant
    have facts := readerFacts (model := (StreamRead.X86_64.machine .macos)) (d := d) (s := src) (final := u)
      (pub := a.publicHeader) checked grant ran key rfl e.geometry reach curr (readerByteView s)
      (readerByteView u.cpu) h.setup.bank
    have kept : {u with cpu := s} = src := facts.abi.2.2.2.2.2
    have eq := readerReturns a s u kept
    refine ⟨u.cpu,log,?_,facts.report,facts.bounded,facts.cert,?_,facts.effect⟩
    · unfold readerRun;dsimp only;rw [eq];exact ran
    · unfold ReaderABI
      dsimp only
      rw [eq]
      exact facts.abi
  · have checked := StreamRead.X86_64.windows_equal
    obtain ⟨log,u,ran⟩ := checked.terminationAndBounds.1 d src grant
    have facts := readerFacts (model := (StreamRead.X86_64.machine .windows)) (d := d) (s := src) (final := u)
      (pub := a.publicHeader) checked grant ran key rfl e.geometry reach curr (readerByteView s)
      (readerByteView u.cpu) h.setup.bank
    have kept : {u with cpu := s} = src := facts.abi.2.2.2.2.2
    have eq := readerReturns a s u kept
    refine ⟨u.cpu,log,?_,facts.report,facts.bounded,facts.cert,?_,facts.effect⟩
    · unfold readerRun;dsimp only;rw [eq];exact ran
    · unfold ReaderABI
      dsimp only
      rw [eq]
      exact facts.abi

end Quic.StreamFrame.X86_64
