import Proofs.QuicInstallKeysRISCV64Select
noncomputable section
namespace Quic.InstallKeys.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.TlsHash.RISCV64
open Quic.HeapFree.Registered (Event)
open Quic.HeapFree.RISCV64 (reg StoreGrant patch)
open Quic.InstallKeys.Registered
open Quic.MessageHash

set_option maxRecDepth 40000
set_option maxHeartbeats 3500000
set_option linter.unusedSimpArgs false

variable {p : Placement} {base a b : Address} {s t u : RAMMachine} {perm : Native.Rights}

open Quic.HkdfExtract (atByte within)
variable {v : RAMMachine} {k : Direction} {done : List UInt8}


def rxLog (base : Address) := [quiet base 58,quiet base 60,quiet base 64]

theorem rxPath (e : Entry p base s perm) (h : Held p base s t done)
    (pos : At p base s t 58) (src : HasWord t 20 (selected p s .rx)) :
    ∃ u, Path base t (rxLog base) u ∧ Ready p base s u .rx done := by
  obtain ⟨p1,a1⟩ := pos.move e src (valid 20 (by decide)) 10 (valid 10 (by decide)) site58
  let t1 := set t (offset base 60) 10 (selected p s .rx)
  obtain ⟨p2,a2⟩ := a1.addi e (h.space.keep (by decide)) (.inr (valid 19 (by decide)))
    11 (valid 11 (by decide)) 272 site60
  let t2 := set t1 (offset base 64) 11 (flagsAt s + 272)
  have call := a2.expandCall e site64 (by simp only [childPC,offset,BitVec.sub_eq_add_neg,BitVec.add_assoc];rfl)
  refine ⟨expanded base 68 t2,p1.trans (p2.trans call),
    ⟨?_,?_,?_,?_,h.slots,h.progress⟩,read_put _ _ _,(read_put_other _ _ _ _ (by decide)).trans (read_put _ _ _),
    frame_put (frame_put (frame_put (stageFrame a2 _) .nextPC _ rfl) .x1 _ rfl) .PC _ rfl,?_,?_⟩
  · exact expandedWord ((h.sp.keep (by decide)).keep (by decide)) (by decide)
  · exact expandedWord ((h.space.keep (by decide)).keep (by decide)) (by decide)
  · exact expandedWord ((h.tx.keep (by decide)).keep (by decide)) (by decide)
  · unfold expanded t2 t1 set stage
    repeat apply Native.initialized_put
    exact h.init
  · change HasWord (expanded base 68 t2) 10 (selected p s .rx)
    refine expandedWord ?_ (by decide)
    refine HasWord.keep ?_ (by decide)
    exact wrote _ _ _ _ (by decide)
  · change HasWord (expanded base 68 t2) 11 (flagsAt s + 272)
    refine expandedWord ?_ (by decide)
    exact wrote _ _ _ _ (by decide)

def txLog (base : Address) := [quiet base 68,quiet base 70,quiet base 74]

theorem txPath (e : Entry p base s perm) (h : Held p base s t done)
    (pos : At p base s t 68) :
    ∃ u, Path base t (txLog base) u ∧ Ready p base s u .tx done := by
  obtain ⟨p1,a1⟩ := pos.move e h.tx (valid 21 (by decide)) 10 (valid 10 (by decide)) site68
  let t1 := set t (offset base 70) 10 (selected p s .tx)
  obtain ⟨p2,a2⟩ := a1.addi e (h.space.keep (by decide)) (.inr (valid 19 (by decide)))
    11 (valid 11 (by decide)) 320 site70
  let t2 := set t1 (offset base 74) 11 (flagsAt s + 320)
  have call := a2.expandCall e site74 (by simp only [childPC,offset,BitVec.sub_eq_add_neg,BitVec.add_assoc];rfl)
  refine ⟨expanded base 78 t2,p1.trans (p2.trans call),
    ⟨?_,?_,?_,?_,h.slots,h.progress⟩,read_put _ _ _,(read_put_other _ _ _ _ (by decide)).trans (read_put _ _ _),
    frame_put (frame_put (frame_put (stageFrame a2 _) .nextPC _ rfl) .x1 _ rfl) .PC _ rfl,?_,?_⟩
  · exact expandedWord ((h.sp.keep (by decide)).keep (by decide)) (by decide)
  · exact expandedWord ((h.space.keep (by decide)).keep (by decide)) (by decide)
  · exact expandedWord ((h.tx.keep (by decide)).keep (by decide)) (by decide)
  · unfold expanded t2 t1 set stage
    repeat apply Native.initialized_put
    exact h.init
  · change HasWord (expanded base 78 t2) 10 (selected p s .tx)
    refine expandedWord ?_ (by decide)
    refine HasWord.keep ?_ (by decide)
    exact wrote _ _ _ _ (by decide)
  · change HasWord (expanded base 78 t2) 11 (flagsAt s + 320)
    refine expandedWord ?_ (by decide)
    exact wrote _ _ _ _ (by decide)

end Quic.InstallKeys.RISCV64
