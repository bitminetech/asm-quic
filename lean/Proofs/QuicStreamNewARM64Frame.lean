import Proofs.QuicStreamNewARM64Fetch
import Expected.QuicStreamNewARM64Complete
import Proofs.QuicStreamAdvanceARM64Memory
import Proofs.QuicStreamNewBorrow

namespace Quic.StreamNew.ARM64

open Arm64
open Quic.Baseline Quic.StreamNew.Registered
open Quic.StreamAdvance.ARM64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 3500000

structure Sizes (profile : Profile) (p : Buffers) : Prop where
  wrapper : (Part.region profile p .wrapper).size = 260
  alloc : (Part.region profile p .alloc).size = 96
  conn : (Part.region profile p .conn).size = 40
  index : (Part.region profile p .index).size = 40
  stack : stackWritable profile = 112
  caller : profile.stack = 0

theorem sizes (os : OS) (p : Buffers) : Sizes os.profile p := by
  cases os <;> constructor <;> rfl

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : State}

def Framed (a : Invocation os) (s : State) :=
  MemoryFrame (mutableAt os.profile (buffers a)) a.initial.mem s.mem

theorem Framed.start (a : Invocation os) : Framed a a.initial := MemoryFrame.refl _ _

theorem Framed.extend (f : Framed a s)
    (h : MemoryFrame (mutableAt os.profile (buffers a)) s.mem t.mem) : Framed a t :=
  MemoryFrame.trans f h

theorem Framed.outside (f : Framed a s) (v : Address) (h : untouched os.profile (buffers a) v) :
    bytes s.mem v.toNat = bytes a.initial.mem v.toNat := by
  exact (Quic.StreamAdvance.ARM64.bytes_address _ v).trans ((congrArg UInt8.ofBitVec
    (MemoryFrame.outside f v (fun yes => yes.elim h.1 h.2))).trans (Quic.StreamAdvance.ARM64.bytes_address _ v).symm)

theorem Framed.image (e : Loaded load a) (f : Framed a s) :
    HasImage (buffers a).entry s.mem := by
  have init := e.wrapperImage
  rw [← e.caller] at init
  have len := (sizes os (buffers a)).wrapper
  intro i
  obtain ⟨aligned, executable, fetched⟩ := init i
  refine ⟨aligned, (MemoryFrame.executable f _ _).trans executable, ?_⟩
  rw [MemoryFrame.read32 f]
  · exact fetched
  intro j fit
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  apply e.geometry.text .wrapper
  have bound : i.val < 65 := i.isLt
  omega

theorem Framed.read (e : Loaded load a) (f : Framed a s) (v : Address) (n : Nat)
    (scope : inside (buffers a).stateRegion v n ∨ inside (buffers a).offsetRegion v n ∨
      inside ((buffers a).stackRead os.profile) v n) : s.mem.canRead v n = true :=
  MemoryFrame.readable f _ _ (e.readable v n scope)

theorem Framed.write (e : Loaded load a) (f : Framed a s) (v : Address) (n : Nat)
    (scope : inside (buffers a).stateRegion v n ∨ inside ((buffers a).stackWrite os.profile) v n) :
    s.mem.canWrite v n = true :=
  (MemoryFrame.writeable f _ _).trans (e.writable v n scope)

end Quic.StreamNew.ARM64
