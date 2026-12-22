import Proofs.QuicSendVNRISCV64Hold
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


variable {i j k n off : Nat} {preDraw : Prop} {next v x y src : Address}

variable {d : BitVec (8*n)}

theorem queueSaved (e : Entry p base s perm) (sl : readySlot p s)
    (len : i+n ≤ (data p s).size)
    (ok : writeAt p s (offset (data p s).slot i) n) (hj : j < 20) :
    rd p (store p t next (offset (data p s).slot i) n d) (slot s j) = rd p t (slot s j) := by
  apply mapped_agrees
  intro k hk
  apply outside e ok
  intro l hl eq
  have free := (sl.bytes.get (i+l) (by omega)).1
  rw [← plus] at free
  apply (e.stackSep free).1
  rw [← eq]
  exact slotOwn p s hj hk

theorem Held.write (h : Held p s t preDraw) (e : Entry p base s perm) (sl : readySlot p s)
    (len : i+n ≤ (data p s).size) (ok : writeAt p s (offset (data p s).slot i) n) :
    Held p s (store p t next (offset (data p s).slot i) n d) preDraw := by
  refine ⟨h.sp.stored,h.header.stored,h.size.stored,h.dst.stored,h.node.stored,
    fun hp => initializedWrite (h.init hp),?_⟩
  intro j hj
  exact (queueSaved e sl len ok (j:=j) (by omega)).trans (h.slots j hj)

theorem queueChange (e : Entry p base s perm) (sl : readySlot p s)
    (len : i+n ≤ (data p s).size) (ok : writeAt p s (offset (data p s).slot i) n) :
    Changed (stackFree s) (offset (data p s).slot i) n (view p t).byteAt
      (view p (store p t next (offset (data p s).slot i) n d)).byteAt := by
  intro a _ sep
  apply outside e ok
  intro j hj hit
  have bound := sl.bytes.bound
  unfold Outside at sep
  rw [hit,plus,sl.atNat (by omega),sl.atNat (by omega)] at sep
  omega

theorem heldWrite (_pos : At p base s (store p t next (offset (data p s).slot i) n d) off)
    (h : Held p s t preDraw) (e : Entry p base s perm) (sl : readySlot p s)
    (len : i+n ≤ (data p s).size) (ok : writeAt p s (offset (data p s).slot i) n) :
    Held p s (store p t next (offset (data p s).slot i) n d) preDraw ∧
    Changed (stackFree s) (offset (data p s).slot i) n (view p t).byteAt
      (view p (store p t next (offset (data p s).slot i) n d)).byteAt :=
  ⟨h.write e sl len ok,queueChange e sl len ok⟩

end Quic.SendVN.RISCV64
