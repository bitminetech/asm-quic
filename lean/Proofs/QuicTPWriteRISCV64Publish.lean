import Proofs.QuicTPWriteRISCV64FinalArea

noncomputable section
namespace Quic.TPWrite.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Baseline (Region)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load)
open Quic.TPWrite.Registered
open Quic.TPInt.RISCV64.RegisteredTarget (body width writer)
open EthLib.Networking.Quic (Varint)

set_option maxHeartbeats 3000000
set_option maxRecDepth 20000

variable {l : Load .linuxRV} {a : Invocation} {s t : RAMMachine}
    {k : Fin 6} {key v : Varint}

open Quic.TPInt.RISCV64
variable {bs : List (BitVec 8)}

def Staged (a : Invocation) (t : RAMMachine) (bs : List (BitVec 8)) :=
  ∀ j (hj : j < bs.length), t.mem[(slot a (112+j)).toNat]? = some bs[j]

theorem Assembled.published (h : Assembled a s t bs) (e : Loaded l a) (z : Environment a)
    (k : Fin 6) (ok : ¬finishShort (finalData a k s bs)) (live : Staged a t bs) :
    let d := finalData a k s bs
    let u := publication t (a.b.child .integer) d
    CopyStart a 3 d.payload u ∧ u.regs.get? .x2 = some (frameBase a.b) ∧ Spilled a s u := by
  let d := finalData a k s bs
  let b := a.b.child .integer
  let u := publication t b d
  have f : PlatformFrame a (gated t b d) := h.frame.gating _ _ _
  have w := e.localField (j := 32) (by decide) (by decide)
  have header := ((f.next (linkedAddress b 288)).word e w (finishSize d)).pc (linkedAddress b 288)
  have pub : PlatformFrame a u :=
    ((header.next _).change .x10 _ (by simp [platformReg,volatileReg,ScratchRegister])).pc _
  obtain ⟨_,_,size,src,_,mg,rg⟩ := capacity_equal _ _ _ (h.gate e z k)
  rw [size_exact] at size
  obtain ⟨_,_,pc,dst,mem,reg⟩ := publish_equal _ _ _ _ _ (h.publish e z k ok)
  have stable (m : Nat) (hm : m < 192) :
      u.mem[(slot a m).toNat]? = t.mem[(slot a m).toNat]? := by
    unfold u publication
    rw [mem,patchWord_outside]
    · rw [gated,mg]
    · exact fun i hi => e.headerSlot hm hi
  refine ⟨⟨pub,pc,dst,?_,?_,?_⟩,?_,?_⟩
  · exact (reg .x11 (by decide) (by decide) (by decide)).trans src
  · exact (reg .x12 (by decide) (by decide) (by decide)).trans size
  · intro j hj
    change j < bs.length at hj
    have := h.small
    change u.mem[(a.physical (temp a.b 112 + BitVec.ofNat 64 j)).toNat]? = some bs[j]
    rw [← temp_step]
    exact (stable (112+j) (by omega)).trans (live _ hj)
  · exact (reg .x2 (by decide) (by decide) (by decide)).trans
      ((rg .x2 (by decide) (by decide) (by decide) (by decide) (by decide)).trans h.sp)
  · intro i hi j hj
    exact (stable _ (by omega)).trans (h.spilled i hi j hj)

end Quic.TPWrite.RISCV64
