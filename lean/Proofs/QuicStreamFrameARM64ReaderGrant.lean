import Proofs.QuicStreamFrameGateProtect
import Expected.QuicStreamFrameARM64GateImage
import Proofs.QuicStreamFrameARM64ReaderLive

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

open Quic.StreamAdvance.ARM64 (MemoryFrame bytes_address)
variable {fit : representable a.b.q}

theorem AtReader.granted (h : AtReader a fit s) (e : Loaded l a) (z : ReaderImage a)
    (reach : reachesReader a.b.q fit) :
    ReaderLoaded os (a.calls (readerSite os.profile)) (readerState a s) := by
  have g := e.geometry
  let d := a.calls (readerSite os.profile)
  let guest := readerState a s
  let key := StreamRead.ARM64.key d guest
  have eq : key = readerKey os.profile a.b fit := h.key e
  obtain ⟨linked,site,target,resumePC⟩ := readerCoordinates e.incoming.1 e.located e.link
  have geometry : StreamRead.Geometry os.profile key := by
    rw [eq];exact g.readerGeometry fit z.text.valid z.text.output z.text.separate
  have borrowed : StreamRead.Borrowed os.profile key guest.outside :=
    ⟨by simp [guest,readerState],by simp [guest,readerState]⟩
  have arena : key.values.arenaExtent = guest.arenaExtent := by rw [eq];rfl
  have dst : key.values.destinationExtent = guest.dstExtent := by rw [eq];rfl
  have loan : StreamRead.Provenance key s.mem.read64
      guest.publicHeader guest.payloadLoan := by
    rw [eq]
    have same := h.setup.bank.headers (fit := fit) g
      (prior := a.initial.mem.read64)
      (live := s.mem.read64)
      (fun _ ok => Quic.TPWrite.ARM64.read_word _ _ ok)
      (fun _ ok => Quic.TPWrite.ARM64.read_word _ _ ok)
    exact same.transfer (e.ownership fit reach)
  have pc : s.pc = d.actualEntry := h.pc.trans target.symm
  have sp : s.sp.toNat%16 = 0 := by
    rw [h.sp,childSP,g.nested_aligned];cases os <;> rfl
  have imageOK (v : Address) (hit : (readerCode os.profile a.b).Contains v) :
      s.mem.read8 v = a.initial.mem.read8 v := by
    have same := h.setup.bank.outside _ (fun q => z.text.stack _ (submem (Geometry.scratchStack _ _) q) hit)
    exact congrArg UInt8.toBitVec ((bytes_address s.mem _).symm.trans (same.trans (bytes_address a.initial.mem _)))
  have image : StreamRead.ARM64.Image d.actualEntry s.mem := by
    unfold d
    rw [target];exact z.image _ imageOK (MemoryFrame.perm h.frame)
  have ret := (MemoryFrame.executable h.frame _ _).trans
    (e.executable _ _ (g.readerResume 4 (by decide) (by decide)))
  rw [← resumePC] at ret
  have align : (StreamRead.continuation d).toNat % 4 = 0 := by
    unfold d
    rw [resumePC,g.readerPC]
    have := z.aligned
    cases os <;> simp only [Quic.HeapAlloc.ARM64.OS.profile,readerNext] <;> omega
  have read : ∀ r ∈ StreamRead.dataLoans os.profile key, ∀ v w,
      (w = 8 ∨ w = 1) → StreamRead.Within r v w → s.mem.canRead v w = true := by
    rw [eq]
    exact fun _ hr _ _ _ hit => h.frame.read e _ _ (g.readerRead hr hit)
  have write : ∀ v, (StreamRead.destinationRegion key).Contains v →
      s.mem.canWrite v 1 = true := by
    rw [eq]
    exact fun _ hv => h.frame.write e _ _ (readerWrite hv)
  cases os <;> exact ⟨linked,site,pc,h.live,h.link,sp,geometry,borrowed,arena,dst,loan,image,
    ret,align,read,write⟩

end Quic.StreamFrame.ARM64
