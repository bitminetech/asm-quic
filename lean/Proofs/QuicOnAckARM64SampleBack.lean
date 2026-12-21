import Proofs.QuicOnAckARM64SampleExecute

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

variable {slots : List (Nat × Address)} {v w : Address}

variable {q : Request} {k : SpaceID} {u : Bytes} {z : Evidence} {t : Arm64.State}

theorem sampleBack (e : Loaded l a) (act : Active a q s 612)
    (h : AtSample a u (localSlots a q k m z) v w (invoke a.b .sample s))
    (batch : reg s 25 = z.flags) (selected : reg s 26 = (k.ptr a.b))
    (abi : RTTSample.ARM64.NormalReturn (invoke a.b .sample s) t)
    (memory : t.mem = RTTSample.ARM64.referenceMemory (invoke a.b .sample s)) :
    Sweep a q k m (sampleEffect a.b u v w) z t 616 := by
  let c := invoke a.b .sample s
  have store := h.writes e
  rw [← memory] at store
  obtain ⟨pc,sp,live,_,regs,ambient⟩ := abi
  have vec := congrArg Arm64.State.vregs ambient
  change t.vregs = c.vregs at vec
  refine ⟨⟨store.1,pc.trans h.link,sp.trans act.sp,?_,?_,?_,?_,?_,?_,live,vec.trans act.vectors,?_⟩,
    store.2,?_,?_⟩
  · exact (regs 27 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans act.arena
  · exact (regs 21 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans act.ranges
  · exact (regs 20 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans act.space
  · exact (regs 22 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans act.count
  · exact (regs 23 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans act.delay
  · exact (regs 19 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans act.connection
  · exact (regs 18 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans act.platform
  · exact (regs 25 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans batch
  · exact (regs 26 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans selected

end Quic.OnAck.ARM64
