import Proofs.QuicSendVNRISCV64Random
import Expected.QuicSendVNRISCV64Log
noncomputable section
namespace Quic.SendVN.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.TlsHash.RISCV64
open Quic.HeapFree.Registered (Event)
open Quic.HeapFree.RISCV64 (reg StoreGrant patch)
open Quic.SendVN.Registered

set_option maxRecDepth 40000
set_option maxHeartbeats 3500000
set_option linter.unusedSimpArgs false

variable {p : Placement} {base a b : Address} {s t u : RAMMachine} {perm : Native.Rights}


variable {z w : RAMMachine} {off n i j k m pc pc2 len root : Nat} {next v x y src : Address}

theorem Draw.slots (h : Draw p base s t) (e : Entry p base s perm)
    (f : Frame t u (Quic.Random.RISCV64.writes p t)) : Slots p s u := by
  intro i hi
  refine Eq.trans ?_ (h.held.slots i hi)
  apply mapped_agrees
  intro j hj
  apply congrArg (fun z : Option (BitVec 8) => z.getD 0)
  apply f.2
  have own := slotOwn p s (i:=i) (by omega) hj
  have lo := e.lower
  have sn := RISCV64.stackNat e
  have low : (stack s-704).toNat = (stackPointer s).toNat-864 := by
    rw [BitVec.toNat_sub];simp;omega
  have sep : ¬ owns p (stack s-704) 704 (p.physical (offset (slot s i) j)).toNat := by
    apply e.outside (by omega) (fun _ x => .inr (.inl x))
    unfold Outside slot
    rw [plus,offset,offset_nat _ _ (by omega)]
    omega
  rintro (x|x|x|x)
  · exact sep (h.outer x)
  · exact sep (h.inner x)
  · rw [h.counter] at x
    obtain ⟨k,hk,eq⟩ := x
    apply (e.stackSep (e.geometry.node.word 256 (by decide) k hk).1).1
    exact eq.symm ▸ own
  · obtain ⟨k,hk,eq⟩ := h.target e x
    apply (e.stackSep (e.geometry.queue.get k hk).1).1
    exact eq.symm ▸ own

theorem Draw.changed (h : Draw p base s t) (e : Entry p base s perm)
    (f : Frame t u (Quic.Random.RISCV64.writes p t)) :
    Changed (away (pointers s) (stackFree s)) (offset (data p s).slot 64) 1
      (view p t).byteAt (view p u).byteAt := by
  intro a ha out
  apply congrArg (fun z : Option (BitVec 8) => z.getD 0)
  apply f.2
  have sep := (e.stackSep ha.1).2
  rintro (x|x|x|x)
  · exact sep (h.outer x)
  · exact sep (h.inner x)
  · rw [h.counter] at x
    exact e.outside (by rw [e.geometry.ctrNat];exact e.geometry.node.bound)
      (fun _ hit => .inr (.inr (.inl hit))) ha.2 x
  · have lim := (e.geometry.slot h.reserved.room).dstEnd
    rw [h.dst,h.size] at x
    exact e.outside lim (fun _ hit => h.scope e (.inr (.inr (.inr (by rw [h.dst,h.size];exact hit))))) out x

theorem Draw.initial (h : Draw p base s t) (e : Entry p base s perm) :
    collect (view p t).byteAt ((pointers s).node+224) 32 = collect (view p s).byteAt ((pointers s).node+224) 32 ∧
    rd p t ((pointers s).node+256) = rd p s ((pointers s).node+256) := by
  apply initialDraw e.geometry (e.geometry.slot h.reserved.room) h.reserved (endian p s) (endian p t)
  intro a free
  exact congrArg (fun z : Option (BitVec 8) => z.getD 0) (h.frame.2 _ (e.clear free))

end Quic.SendVN.RISCV64
