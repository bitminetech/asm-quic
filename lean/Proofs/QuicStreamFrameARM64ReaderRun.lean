import Proofs.QuicStreamReadARM64Equal
import Proofs.QuicStreamFrameReaderFacts
import Proofs.QuicStreamFrameGateProtect
import Expected.QuicStreamFrameARM64GateImage
import Proofs.QuicStreamFrameARM64ReaderGrant

namespace Quic.StreamFrame.ARM64
open Quic.Baseline Quic.StreamFrame.Registered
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
variable {ring : Load os.profile}

variable {fit : representable a.b.q} {t : Arm64.State} {es : ReaderLog}

def readerModel : (os : OS) → StreamRead.Model os.profile
  | .linux => StreamRead.ARM64.machine .linux
  | .macos => StreamRead.ARM64.machine .macos
  | .windows => StreamRead.ARM64.machine .windows

theorem readerVerified (os : OS) : Quic.Baseline.Equal (StreamRead.requirements (readerModel os)) := by
  cases os
  · exact StreamRead.ARM64.linux_equal
  · exact StreamRead.ARM64.windows_equal
  · exact StreamRead.ARM64.macos_equal

def ReaderABI {os : OS} (a : Invocation os) (s t : Arm64.State) :=
  let d := (a.calls (readerSite os.profile))
  let before := readerState a s
  let after := readerState a t
  t.pc = StreamRead.continuation d ∧ t.status = .Running ∧ t.sp = s.sp ∧
    StreamRead.ARM64.frame before after ∧
    ∀ v w, s.mem.canRead v w = true → t.mem.canRead v w = true

structure ReadBack {os : OS} (a : Invocation os) (fit : representable a.b.q) (s t : Arm64.State) (es : ReaderLog) : Prop where
  report : ReaderReport (readerModel os) a.b fit (bytes a.initial.mem) a.publicHeader es
  bounded : es.length ≤ StreamRead.workBound (readerKey os.profile a.b fit)
  cert : readerCert os.profile a.b es
  abi : ReaderABI a s t
  effect : ReaderEffect a.b fit (bytes a.initial.mem) (bytes s.mem) (bytes t.mem) (reg t 0)

theorem readerReturns {os : OS} (a : Invocation os) (s : Arm64.State)
    (u : StreamRead.ARM64.State) (keep : {u with cpu := s} = readerState a s) :
    readerState a u.cpu = u := by
  cases u
  unfold readerState at *
  cases keep
  rfl

theorem readerByteView (s : Arm64.State) :
    s.mem.read8 = byteView (bytes s.mem) := by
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
      s.mem.read64 v = wordView (bytes s.mem) v :=
    Quic.TPWrite.ARM64.read_word _ _ hv
  cases os
  · have checked := StreamRead.ARM64.linux_equal
    obtain ⟨log,u,ran⟩ := checked.terminationAndBounds.1 d src grant
    have facts := readerFacts (model := (StreamRead.ARM64.machine .linux)) (d := d) (s := src) (final := u)
      (pub := a.publicHeader) checked grant ran key rfl e.geometry reach curr (readerByteView s)
      (readerByteView u.cpu) h.setup.bank
    have kept : {u with cpu := s} = src := ran.2
    have eq := readerReturns a s u kept
    refine ⟨u.cpu,log,?_,facts.report,facts.bounded,facts.cert,?_,facts.effect⟩
    · exact ran.1
    · obtain ⟨pc,live,sp,frame⟩ := facts.abi
      have read := StreamRead.ARM64.Loaded.readable (os := .linux) (l := d) (s := src)
        (t := u) grant ran
      exact ⟨pc,live,sp,by rw [eq];exact frame,read⟩
  · have checked := StreamRead.ARM64.windows_equal
    obtain ⟨log,u,ran⟩ := checked.terminationAndBounds.1 d src grant
    have facts := readerFacts (model := (StreamRead.ARM64.machine .windows)) (d := d) (s := src) (final := u)
      (pub := a.publicHeader) checked grant ran key rfl e.geometry reach curr (readerByteView s)
      (readerByteView u.cpu) h.setup.bank
    have kept : {u with cpu := s} = src := ran.2
    have eq := readerReturns a s u kept
    refine ⟨u.cpu,log,?_,facts.report,facts.bounded,facts.cert,?_,facts.effect⟩
    · exact ran.1
    · obtain ⟨pc,live,sp,frame⟩ := facts.abi
      have read := StreamRead.ARM64.Loaded.readable (os := .windows) (l := d) (s := src)
        (t := u) grant ran
      exact ⟨pc,live,sp,by rw [eq];exact frame,read⟩
  · have checked := StreamRead.ARM64.macos_equal
    obtain ⟨log,u,ran⟩ := checked.terminationAndBounds.1 d src grant
    have facts := readerFacts (model := (StreamRead.ARM64.machine .macos)) (d := d) (s := src) (final := u)
      (pub := a.publicHeader) checked grant ran key rfl e.geometry reach curr (readerByteView s)
      (readerByteView u.cpu) h.setup.bank
    have kept : {u with cpu := s} = src := ran.2
    have eq := readerReturns a s u kept
    refine ⟨u.cpu,log,?_,facts.report,facts.bounded,facts.cert,?_,facts.effect⟩
    · exact ran.1
    · obtain ⟨pc,live,sp,frame⟩ := facts.abi
      have read := StreamRead.ARM64.Loaded.readable (os := .macos) (l := d) (s := src)
        (t := u) grant ran
      exact ⟨pc,live,sp,by rw [eq];exact frame,read⟩

end Quic.StreamFrame.ARM64
