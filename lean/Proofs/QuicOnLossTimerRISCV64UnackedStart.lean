import Proofs.QuicCryptoUnackedRISCV64Equal
import Proofs.QuicOnLossTimerRISCV64SpaceChild
import Expected.QuicOnLossTimerRISCV64UnackedEnv
import Proofs.QuicOnLossTimerUnackedGeometry
import Proofs.QuicOnLossTimerWords

noncomputable section
namespace Quic.OnLossTimer.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes Heap Block Write readLE)
open Quic.HeapFree.Registered (Event inside returnPC)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.OnLossTimer.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)

set_option maxRecDepth 25000
set_option maxHeartbeats 6000000
set_option linter.unusedSimpArgs false

variable {a : Invocation} {load : Load .linuxRV} {s t : RAMMachine}

open Quic.SetLossTimer (Space)
variable {q : Space} {r : SentRing}

structure UnackedStart (a : Invocation) (q : Space) (s : RAMMachine) : Prop where
  framed : Framed a s
  pc : s.regs.get? .PC = some (a.b.child .unacked)
  link : s.regs.get? .x1 = some (a.b.resume .linuxRV 8)
  sp : s.regs.get? .x2 = some (a.b.fp .linuxRV)
  conn : s.regs.get? .x10 = some a.b.state
  arg : s.regs.get? .x11 = some (a.b.work .linuxRV)
  out : s.regs.get? .x12 = some (a.b.work .linuxRV + 16)
  offset : wordAt (bytes a s) (a.b.work .linuxRV) = BitVec.ofNat 64 a.b.conn
  index : wordAt (bytes a s) (a.b.work .linuxRV + 8) = q.id
  view : View a.b (bytes a s) (posted a.b (original a) q)

open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)

theorem UnackedStart.image (h : UnackedStart a q s) (e : Loaded load a) :
    readsImage (mappedRead a.physical s) a.b.entry (fetchImage .linuxRV) := by
  intro i hi
  let v := a.b.entry + BitVec.ofNat 64 i
  have area : (a.b.code .linuxRV).Contains v := region_hit e.geometry.code hi
  have fixed := h.framed.1.ram _ (e.protectedCode _ (.inl area))
  rw [← e.wrapper i hi]
  change mappedRead a.physical s v = mappedRead a.physical a.initial v
  unfold mappedRead
  rw [fixed]
def unackedGuest (a : Invocation) (z : UnackedEnv a) (q : Space) (r : SentRing) (s : RAMMachine) :
    CryptoUnacked.RISCV64.Guest :=
  ⟨s,r.layout a.b .linuxRV q,sentWord a.b (original a) q,r.slots,[],a.b.childSP .linuxRV,mapping a s,a.physical,z.footprint⟩

theorem UnackedStart.inputs (h : UnackedStart a q s) (e : Loaded load a)
    (input : SentInput a.b (original a) q r) :
    CryptoUnacked.Agreement (r.layout a.b .linuxRV q) (sentWord a.b (original a) q)
      r.slots (mappedRead a.physical s) := by
  refine input.agreement e.geometry h.view _ ?_ h.offset h.index
  intro v
  simp only [bytes,mappedBytesView,if_pos (BitVec.isLt v),BitVec.ofNat_toNat,BitVec.setWidth_eq,UInt8.ofBitVec_toBitVec]

end Quic.OnLossTimer.RISCV64
