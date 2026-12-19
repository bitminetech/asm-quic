import Proofs.QuicCryptoUnackedX86Equal
import Proofs.QuicOnLossTimerX86SpaceChild
import Expected.QuicOnLossTimerX86UnackedEnv
import Proofs.QuicOnLossTimerUnackedGeometry
import Proofs.QuicOnLossTimerWords

namespace Quic.OnLossTimer.X86_64

open X86
open Quic.Baseline Quic.OnLossTimer.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)
open Quic.StreamAdvance.X86_64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 3500000

def unackedLoad {os : OS} (a : Invocation os) : Load (unackedOS os).profile :=
  cast (congrArg Load (show os.profile = (unackedOS os).profile from by cases os <;> rfl)) (a.calls 8)


variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : Cpu}

open Quic.SetLossTimer (Space)
variable {q : Space} {r : SentRing}

structure UnackedStart (a : Invocation os) (q : Space) (s : Cpu) : Prop where
  framed : Framed a s
  pc : s.rip = a.b.child .unacked
  link : s.mem.readSize .q s.regs.rsp = a.b.resume os.profile 8
  sp : s.regs.rsp = a.b.childSP os.profile
  running : s.ms = none
  clear : s.flags.df = false
  conn : s.regs.rdi = a.b.state
  arg : s.regs.rsi = a.b.work os.profile
  out : s.regs.rdx = a.b.work os.profile + 16
  offset : wordAt (bytes s.mem) (a.b.work os.profile) = BitVec.ofNat 64 a.b.conn
  index : wordAt (bytes s.mem) (a.b.work os.profile + 8) = q.id
  view : View a.b (bytes s.mem) (posted a.b (original a) q)

open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)

theorem UnackedStart.image (h : UnackedStart a q s) (e : Loaded load a) :
    readsImage s.mem.read a.b.entry (fetchImage os.profile) := by
  have im := (h.framed.text e).wrapper
  cases os <;> exact im

theorem UnackedStart.child (h : UnackedStart a q s) (e : Loaded load a) (z : UnackedEnv a) :
    CryptoUnacked.X86_64.HasImage (a.b.child .unacked) s.mem := by
  apply z.image
  · intro v hv
    apply h.framed
    rintro (state|scratch)
    · exact z.state v state hv
    · exact z.stack v (submem (Geometry.scratchStack _ _) scratch) hv


def unackedGuest (a : Invocation os) (q : Space) (r : SentRing) (s : Cpu) :
    CryptoUnacked.X86_64.Guest :=
  ⟨s,r.layout a.b os.profile q,sentWord a.b (original a) q,r.slots,[]⟩

theorem UnackedStart.inputs (h : UnackedStart a q s) (e : Loaded load a)
    (input : SentInput a.b (original a) q r) :
    CryptoUnacked.Agreement (r.layout a.b os.profile q) (sentWord a.b (original a) q)
      r.slots s.mem.read := by
  refine input.agreement e.geometry h.view _ ?_ h.offset h.index
  intro v
  simp only [bytes,Quic.HeapFree.X86_64.bytes,if_pos (BitVec.isLt v),BitVec.ofNat_toNat,BitVec.setWidth_eq,UInt8.ofBitVec_toBitVec]

end Quic.OnLossTimer.X86_64
