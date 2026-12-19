import Proofs.QuicTPReadARM64Invoke

namespace Quic.TPRead.ARM64
open Quic.Baseline Quic.TPRead.Registered
open Quic.Put24.Contract (Load Profile)
open Quic.HeapFree.Registered (Event)
open Quic.HeapAlloc (Bytes)

set_option maxRecDepth 50000
set_option maxHeartbeats 5000000

variable {os : OS} {l : Load os.profile} {a : Invocation os}

open Quic.HeapFree.Registered (inside)
open Quic.StreamFree.Registered (wordAt subvalid)
open Quic.TPWrite.ARM64 (read_word)
variable {s : Arm64.State}

open Quic.Vget (relativeAddress)
open Arm64
variable {t : Arm64.State}
variable {m : Bytes} {cur last : Address} {wire : Wire} {i : Nat}

variable {origin : Arm64.State} {k : ReadKind}

structure Arrived (a : Invocation os) (k : ReadKind) (origin t : Arm64.State)
    (cur last : Address) (wire : Wire) : Prop where
  frame : Framed a t
  live : t.status = .Running
  pc : t.pc = a.b.child .varint
  returning : reg t 30 = resume k a.b
  sp : t.sp = a.b.fp os.profile
  input : Quic.Vget.ARM64.input t = a.b.slot os.profile
  capacity : Quic.Vget.ARM64.availablePtr t = arg os.profile a.b 8
  output : Quic.Vget.ARM64.output t = arg os.profile a.b 16
  size : Quic.Vget.ARM64.available t = count wire
  ambient : t.vregs = origin.vregs
  kept : ∀ j : BitVec 5, 18 ≤ j.toNat → j ≠ 30 → t.regs.read j = origin.regs.read j
  args : Arguments os.profile a.b (bytes origin.mem) (bytes t.mem) cur last wire
  data : Stores t.mem.read8 (a.b.slot os.profile) (window wire)

def invokeLog (k : ReadKind) (b : Buffers) : List Event :=
  [⟨b.entry + BitVec.ofNat 64 (callOffset k),4,[]⟩]

theorem arrive (e : Loaded l a) (c : Children Arm64.State)
    (h : Caller a k origin s cur last wire) :
    ∃ t, Route engine os.profile a.b c ((invokeLog k a.b).map Observation.step) s t ∧
      Arrived a k origin t cur last wire := by
  let u := callDecoder k s
  have scope : Scoped os.profile a.b (invokeLog k a.b) :=
    .cons (e.geometry.observed (d := callOffset k) (by rw [size os];cases k <;> decide)
      (by decide) noAccess) .empty
  have call := decoderStep k e h.frame h.live h.pc
  refine ⟨u,.block call scope,h.frame,h.live,?_,?_,h.sp,h.input,h.capacity,h.output,
    h.size,h.ambient,?_,h.args,h.data⟩
  · change s.pc + distance k = _
    rw [h.pc,branchTarget e]
  · change s.pc + 4 = _
    rw [h.pc,resume,BitVec.add_assoc,BitVec.ofNat_add];rfl
  · intro j hj ne
    rw [← h.kept j hj]
    simp only [u,callDecoder,RegFile.read,RegFile.write,if_neg ne]

end Quic.TPRead.ARM64
