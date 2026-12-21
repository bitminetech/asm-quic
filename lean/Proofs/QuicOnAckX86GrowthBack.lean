import Proofs.QuicOnAckX86GrowthWrites

namespace Quic.OnAck.X86_64
open X86
open Quic.Baseline Quic.OnAck.Registered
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
variable {m : Bytes}

variable {slots : List (Nat × Address)} {row : Receipt} {n : Address}

variable {q : Request} {k : SpaceID} {u : Bytes} {z : Evidence} {t : Cpu}

theorem growthBack (e : Loaded l a) (act : Active a q s 814)
    (h : AtGrowth a u (scanSlots a q k m z n) row (invoke a.b .grow s))
    (abi : CCAckedRFC.X86_64.NormalReturn (invoke a.b .grow s) t)
    (memory : t.mem = CCAckedRFC.X86_64.referenceMemory (invoke a.b .grow s)) :
    Indexed a q k m (growthEffect a.b u row (snapshot a.b m)) z n t 819 := by
  let c := invoke a.b .grow s
  have store := h.writes e (flagSlot a q k m z n)
  rw [← memory] at store
  obtain ⟨pc,sp,_,regs,live,ambient⟩ := abi
  have stack : t.regs.rsp = a.b.fp os.profile := by
    rw [sp]
    change s.regs.rsp-8+8 = _
    rw [BitVec.sub_add_cancel,act.sp]
  have saved : Quic.HeapFree.X86_64.ambient t = Quic.HeapFree.X86_64.ambient c := by
    change CCAcked.X86_64.ambient t = CCAcked.X86_64.ambient c at ambient
    simp only [CCAcked.X86_64.ambient,Prod.mk.injEq] at ambient
    unfold Quic.HeapFree.X86_64.ambient
    exact Prod.ext ambient.2.2.2.2.2 (by
      simp only [Prod.mk.injEq]
      exact ⟨ambient.1,ambient.2.1,ambient.2.2.1,ambient.2.2.2.1,ambient.2.2.2.2.1⟩)
  have direction : t.flags.df = false :=
    (congrArg Prod.fst saved).trans act.direction
  refine ⟨⟨⟨store.1,pc.trans h.link,stack,?_,?_,?_,?_,?_,live,direction,saved.trans act.ambient⟩,store.2.drop⟩,store.2.value _ _ List.mem_cons_self⟩
  · exact (regs .r15 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans act.arena
  · exact (regs .r12 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans act.ranges
  · exact (regs .rbp (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans act.space
  · exact (regs .r13 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans act.count
  · exact (regs .rbx (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans act.connection

end Quic.OnAck.X86_64
