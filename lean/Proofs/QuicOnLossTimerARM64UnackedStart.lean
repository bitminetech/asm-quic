import Proofs.QuicCryptoUnackedARM64Equal
import Proofs.QuicOnLossTimerARM64SpaceChild
import Expected.QuicOnLossTimerARM64UnackedEnv
import Proofs.QuicOnLossTimerUnackedGeometry
import Proofs.QuicOnLossTimerWords

namespace Quic.OnLossTimer.ARM64

open Arm64
open Quic.Baseline Quic.OnLossTimer.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)
open Quic.StreamAdvance.ARM64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 3500000

def unackedLoad {os : OS} (a : Invocation os) : Load (unackedOS os).profile :=
  cast (congrArg Load (show os.profile = (unackedOS os).profile from by cases os <;> rfl)) (a.calls 8)


variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : State}

open Quic.SetLossTimer (Space)
variable {q : Space} {r : SentRing}

structure UnackedStart (a : Invocation os) (q : Space) (s : State) : Prop where
  framed : Framed a s
  pc : s.pc = a.b.child .unacked
  link : reg s 30 = a.b.resume os.profile 8
  sp : s.sp = a.b.fp os.profile
  running : s.status = .Running
  conn : reg s 0 = a.b.state
  arg : reg s 1 = a.b.work os.profile
  out : reg s 2 = a.b.work os.profile + 16
  offset : wordAt (bytes s.mem) (a.b.work os.profile) = BitVec.ofNat 64 a.b.conn
  index : wordAt (bytes s.mem) (a.b.work os.profile + 8) = q.id
  view : View a.b (bytes s.mem) (posted a.b (original a) q)

open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)

theorem UnackedStart.image (h : UnackedStart a q s) (e : Loaded load a) :
    readsImage s.mem.read8 a.b.entry (fetchImage os.profile) := by
  exact (h.framed.text e).linked

theorem UnackedStart.child (h : UnackedStart a q s) (e : Loaded load a) (z : UnackedEnv a) :
    CryptoUnacked.ARM64.HasImage (a.b.child .unacked) s.mem := by
  apply z.image
  · intro v hv
    apply MemoryFrame.outside h.framed
    rintro (state|scratch)
    · exact z.state v state hv
    · exact z.stack v (submem (Geometry.scratchStack _ _) scratch) hv
  · exact MemoryFrame.perm h.framed


def unackedGuest (a : Invocation os) (q : Space) (r : SentRing) (s : State) :
    CryptoUnacked.ARM64.Guest :=
  ⟨s,r.layout a.b os.profile q,sentWord a.b (original a) q,r.slots,[]⟩

theorem UnackedStart.inputs (h : UnackedStart a q s) (e : Loaded load a)
    (input : SentInput a.b (original a) q r) :
    CryptoUnacked.Agreement (r.layout a.b os.profile q) (sentWord a.b (original a) q)
      r.slots s.mem.read8 := by
  refine input.agreement e.geometry h.view _ ?_ h.offset h.index
  intro v
  simp only [bytes,Quic.HeapFree.ARM64.bytes,if_pos (BitVec.isLt v),BitVec.ofNat_toNat,BitVec.setWidth_eq,UInt8.ofBitVec_toBitVec]

end Quic.OnLossTimer.ARM64
