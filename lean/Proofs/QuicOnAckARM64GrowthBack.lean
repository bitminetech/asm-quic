import Proofs.QuicOnAckARM64GrowthWrites

namespace Quic.OnAck.ARM64
open Quic.Baseline Quic.OnAck.Registered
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
variable {m : Bytes}

variable {slots : List (Nat × Address)} {row : Receipt} {n : Address}

variable {q : Request} {k : SpaceID} {u : Bytes} {z : Evidence} {t : Arm64.State}

theorem growthBack (e : Loaded l a) (act : Active a q s 740)
    (h : AtGrowth a u (scanSlots a q k m z n) row (invoke a.b .grow s))
    (index : reg s 24 = n) (batch : reg s 25 = z.flags) (selected : reg s 26 = (k.ptr a.b))
    (abi : CCAckedRFC.ARM64.NormalReturn (invoke a.b .grow s) t)
    (memory : t.mem = CCAckedRFC.ARM64.referenceMemory (invoke a.b .grow s)) :
    Indexed a q k m (growthEffect a.b u row (snapshot a.b m)) z n t 744 := by
  let c := invoke a.b .grow s
  have store := h.writes e (flagSlot a q k m z n)
  rw [← memory] at store
  obtain ⟨pc,sp,live,_,regs,ambient⟩ := abi
  have vec := congrArg Arm64.State.vregs ambient
  change t.vregs = c.vregs at vec
  refine ⟨⟨⟨store.1,pc.trans h.link,sp.trans act.sp,?_,?_,?_,?_,?_,?_,live,vec.trans act.vectors,?_⟩,
    store.2,?_,?_⟩,?_⟩
  · exact (regs 27 (by decide)).trans act.arena
  · exact (regs 21 (by decide)).trans act.ranges
  · exact (regs 20 (by decide)).trans act.space
  · exact (regs 22 (by decide)).trans act.count
  · exact (regs 23 (by decide)).trans act.delay
  · exact (regs 19 (by decide)).trans act.connection
  · exact (regs 18 (by decide)).trans act.platform
  · exact (regs 25 (by decide)).trans batch
  · exact (regs 26 (by decide)).trans selected
  · exact (regs 24 (by decide)).trans index

end Quic.OnAck.ARM64
