import Proofs.QuicFrameCloseX86DrainGrant

namespace Quic.FrameClose.X86_64

open X86
open Quic.Baseline Quic.FrameClose.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)
open Quic.StreamAdvance.X86_64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 5000000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : Cpu}


open Quic.HeapAlloc.Registered (offset_in offset_nat inside_offset)
open Quic.StreamFree.Registered (subinside)
open Quic.PTOPeriodUncapped (extent apart connectionSize)
set_option linter.unusedSimpArgs false

open Quic.PTOPeriodUncapped.X86_64 (address)

theorem codeAccess (e : Loaded load a) {r : Region} {n : Nat} (m : r ∈ a.b.images os.profile)
    (len : n ≤ r.size) (i : Nat) (hi : i < n) :
    a.executable (address r.base i) ∧ canonical (address r.base i) = true :=
  e.executable _ ⟨r,m,offset_in (e.geometry.executable m) (coversBase r.base r.size) (by omega : i < r.size)⟩

theorem connAccess (e : Loaded load a) (d : Nat) (hd : d + 8 ≤ 2520) :
    let v := a.b.state + BitVec.ofNat 64 d
    (canonical v = true ∧ ∀ i < 8, a.readable (address v i)) ∧
    (canonical v = true ∧ ∀ i < 8, a.writable (address v i)) := by
  have hit := e.geometry.stateField hd
  have ok := fun i (hi : i < 8) => offset_in e.geometry.state hit hi
  have base := ok 0 (by decide)
  rw [BitVec.add_zero] at base
  have canon := (e.writable _ (.inl base)).2
  exact ⟨⟨canon,fun i hi => (e.readable _ (.inr (.inr (.inr (.inl (ok i hi)))))).1⟩,
    canon,fun i hi => (e.writable _ (.inl (ok i hi))).1⟩

theorem stackAccess (e : Loaded load a) (i : Nat) (hi : i < 56) :
    let v := address (a.b.stackBase os.profile) i
    a.readable v ∧ canonical v = true := by
  have size : 48 + os.profile.stack = 56 := by cases os <;> rfl
  exact e.readable _ (.inr (.inr (.inr (.inr
    (offset_in e.geometry.stack e.geometry.childSpace (by rwa [size] : i < 48 + os.profile.stack))))))

theorem writeStack (e : Loaded load a) (i : Nat) (hi : i < 48) :
    a.writable (address (a.b.stackBase os.profile) i) :=
  (e.writable _ (.inr (offset_in e.geometry.scratch e.geometry.childScratch hi))).1

theorem errorAccess (e : Loaded load a) :
    canonical (a.b.peer os.profile) = true ∧ ∀ i < 8, a.readable (address (a.b.peer os.profile) i) := by
  have ok := fun i (hi : i < 8) => e.readable _ (.inr (.inr (.inr (.inr
    (offset_in e.geometry.stack (peerCell e.geometry).read hi)))))
  exact ⟨by simpa using (ok 0 (by decide)).2,fun i hi => (ok i hi).1⟩

theorem clockAccess (e : Loaded load a) :
    canonical a.b.now = true ∧ ∀ i < 8, a.readable (address a.b.now i) := by
  have ok := fun i (hi : i < 8) => e.readable _ (.inr (.inl
    (offset_in e.geometry.clockValid (coversBase a.b.now 8) hi)))
  exact ⟨by simpa using (ok 0 (by decide)).2,fun i hi => (ok i hi).1⟩

theorem returnCanonical (e : Loaded load a) (h : DrainReady a s) :
    canonical (s.mem.readSize .q s.regs.rsp) = true := by
  rw [drainReturn e h,← e.located.resume]
  exact (e.executable _ ⟨_,by simp [Buffers.images],drainResumeInside e.geometry⟩).2

end Quic.FrameClose.X86_64
