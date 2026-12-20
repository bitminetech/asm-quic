import Proofs.QuicStreamFrameGateProtect
import Expected.QuicStreamFrameX86GateImage
import Proofs.QuicStreamFrameX86ReaderLive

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

open Quic.StreamAdvance.X86_64 (MemoryFrame bytes_address)
variable {fit : representable a.b.q}

theorem AtReader.granted (h : AtReader a fit s) (e : Loaded l a) (z : ReaderImage a)
    (reach : reachesReader a.b.q fit) :
    ReaderLoaded os (a.calls (readerSite os.profile)) (readerState a s) := by
  have g := e.geometry
  let d := a.calls (readerSite os.profile)
  let guest := readerState a s
  let key := StreamRead.X86_64.key d guest
  have eq : key = readerKey os.profile a.b fit := h.key e
  obtain ⟨linked,site,target,resumePC⟩ := readerCoordinates e.incoming.1 e.located e.link
  have geometry : StreamRead.Geometry os.profile key := by
    rw [eq];exact g.readerGeometry fit z.text.valid z.text.output z.text.separate
  have borrowed : StreamRead.Borrowed os.profile key guest.outside :=
    ⟨by simp [guest,readerState],by simp [guest,readerState]⟩
  have arena : key.values.arenaExtent = guest.arenaExtent := by rw [eq];rfl
  have dst : key.values.destinationExtent = guest.dstExtent := by rw [eq];rfl
  have loan : StreamRead.Provenance key (s.mem.readSize .q)
      guest.publicHeader guest.payloadLoan := by
    rw [eq]
    have same := h.setup.bank.headers (fit := fit) g
      (prior := a.initial.mem.readSize .q)
      (live := s.mem.readSize .q)
      (fun _ ok => Quic.TPWrite.X86_64.read_word _ _ ok)
      (fun _ ok => Quic.TPWrite.X86_64.read_word _ _ ok)
    exact same.transfer (e.ownership fit reach)
  have pc : s.rip = d.actualEntry := h.pc.trans target.symm
  have sp : s.regs.rsp.toNat%16 = 8 := by
    rw [h.sp,childSP,g.nested_aligned];cases os <;> rfl
  have imageOK (v : Address) (hit : (readerCode os.profile a.b).Contains v) :
      s.mem.read v = a.initial.mem.read v := by
    have same := h.setup.bank.outside _ (fun q => z.text.stack _ (submem (Geometry.scratchStack _ _) q) hit)
    exact congrArg UInt8.toBitVec ((bytes_address s.mem _).symm.trans (same.trans (bytes_address a.initial.mem _)))
  have code (i : Nat) (hi : i < StreamRead.X86_64.image.length) :
      (readerCode os.profile a.b).Contains (StreamRead.address (a.b.child .payload) i) := by
    have len : StreamRead.X86_64.image.length = StreamRead.fetchLength os.profile := by cases os <;> decide +kernel
    exact offset_in z.text.valid (a := a.b.child .payload)
      (includes (Nat.le_refl (StreamRead.fetchLength os.profile))) (len ▸ hi)
  have image : StreamRead.X86_64.Image d.actualEntry guest := by
    intro i hi
    unfold d
    rw [target]
    exact ⟨(imageOK _ (code i hi)).trans (z.image i hi),(z.executable _ (code i hi)).1⟩
  have canonicalCode : ∀ i < StreamRead.X86_64.image.length,
      canonical (StreamRead.address d.actualEntry i) = true := by
    unfold d
    rw [target]
    exact fun i hi => (z.executable _ (code i hi)).2
  have ret := e.executable _ g.resumeInside
  rw [← resumePC] at ret
  have stack : inside (a.b.stack os.profile) (childSP os.profile a.b) 9 := by
    have below := g.below
    have fp := g.fp_nat
    have st : os.profile.stack = 8 := by cases os <;> rfl
    have fs : Quic.StreamFrame.Registered.frame os.profile = 184 := by cases os <;> rfl
    simp only [inside,Buffers.stack,childSP,g.nested_sp,g.stack_nat]
    unfold writable depth at below ⊢
    rw [st] at below ⊢
    omega
  have canonicalStack : ∀ i ≤ 8, canonical (StreamRead.address s.regs.rsp i) = true := by
    rw [h.sp]
    exact fun i hi => (e.readable _ (.inr (.inr (.inr (.inr (offset_in g.stack stack
      (d := i) (by omega))))))).2
  have read : ∀ r ∈ StreamRead.dataLoans os.profile key, ∀ v,
      r.Contains v → a.readable v ∧ canonical v = true := by
    rw [eq]
    intro r hr v hv
    apply e.readable
    rcases g.readerByte hr hv with state|slot|stack
    · exact .inl state
    · exact .inr (.inl slot)
    · exact .inr (.inr (.inr (.inr stack)))
  have write : ∀ v, (StreamRead.destinationRegion key).Contains v →
      a.writable v ∧ canonical v = true := by
    rw [eq]
    exact fun v hv => e.writable _ (.inr (.inl hv))
  cases os <;> exact ⟨linked,site,pc,h.live,h.link,sp,geometry,borrowed,arena,dst,loan,image,
    ret.1,ret.2,canonicalStack,canonicalCode,read,write⟩

end Quic.StreamFrame.X86_64
