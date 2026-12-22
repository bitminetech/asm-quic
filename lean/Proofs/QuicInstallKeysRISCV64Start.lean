import Proofs.QuicInstallKeysRISCV64Ready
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


structure Pending (p : Placement) (base : Address) (s t : RAMMachine) : Prop where
  pos : At p base s t 50
  sp : HasWord t 2 (stack s)
  space : HasWord t 19 (flagsAt s)
  left : HasWord t 11 (client s)
  right : HasWord t 12 (server s)
  rx : HasWord t 20 (client s)
  tx : HasWord t 21 (server s)
  roleValue : HasWord t 5 (role (pointers base s) (view p s).byteAt)
  init : Native.Initialized t
  slots : Slots p s t 13
  progress : Progress (bottom s) 1744 (pointers base s) (view p s).byteAt (view p t).byteAt []

def startLog (base ptr : Address) :=
  [quiet base 28,quiet base 32,quiet base 36,quiet base 38,
   ⟨offset base 42,fetchWidth (offset base 42) 42,[(.read,ptr,8)]⟩,quiet base 46,quiet base 48]

theorem reg9 {a : Address} (h : HasWord t 9 a) : reg t .x9 = a := by
  change t.regs.get? .x9 = some a at h
  simp [reg,h]

theorem start (e : Entry p base s perm) (h : Pushed p base s t 13) :
    ∃ u, Path base t (startLog base (roleAt s)) u ∧ Pending p base s u := by
  obtain ⟨p1,a1⟩ := h.pos.addi e (zero t) (.inl rfl) 5 (valid 5 (by decide)) 496 site28
  let t1 := set t (offset base 32) 5 496
  have value : (0 : Address) + sign_extend (m:=64) (496 : BitVec 12) = 496 := rfl
  rw [value] at p1 a1
  have stride : HasWord t1 5 496 := wrote _ _ _ _ (by decide)
  obtain ⟨p2,a2⟩ := a1.multiply e (h.index.keep (by decide)) stride
  let t2 := set t1 (offset base 36) 19 (idx s * 496)
  have owner : HasWord t2 9 (conn s) := (h.owner.keep (by decide)).keep (by decide)
  have term : HasWord t2 19 (idx s * 496) := wrote _ _ _ _ (by decide)
  obtain ⟨p3,a3⟩ := a2.addReg e term owner (.inr (valid 19 (by decide))) (.inr (valid 9 (by decide)))
    19 (valid 19 (by decide)) site36
  let t3 := set t2 (offset base 38) 19 (idx s * 496 + conn s)
  have sum : HasWord t3 19 (idx s * 496 + conn s) := wrote _ _ _ _ (by decide)
  obtain ⟨p4,a4⟩ := a3.addi e sum (.inr (valid 19 (by decide))) 19 (valid 19 (by decide)) 344 site38
  have addr : idx s * 496 + conn s + sign_extend (m:=64) (344 : BitVec 12) = flagsAt s := by
    rw [BitVec.add_comm (idx s * 496)]
    exact (address _ e.inputs.index).symm
  rw [addr] at p4 a4
  let t4 := set t3 (offset base 42) 19 (flagsAt s)
  have reg : HasWord t4 9 (conn s) := (owner.keep (by decide)).keep (by decide)
  obtain ⟨p5,a5⟩ := a4.load8 e reg (.inr (valid 9 (by decide))) 5 (valid 5 (by decide)) 16 site42
    rfl (.inr ⟨rfl,rfl⟩) e.roleAlign
  have event : observe (offset base 42) 42 t4 =
      ⟨offset base 42,fetchWidth (offset base 42) 42,[(.read,roleAt s,8)]⟩ := by
    rw [roleAt,← reg9 reg];rfl
  rw [event] at p5
  have progress := pushed e h
  have read : mappedBytes (view p t4) (roleAt s) 8 = role (pointers base s) (view p s).byteAt := by
    rw [wordRead]
    apply wordSame
    intro i hi
    exact progress.frame _ (e.inputs.role.away hi) (by simp [within])
  change Path base t4 _ (set t4 (offset base 46) 5 (mappedBytes (view p t4) (roleAt s) 8)) at p5
  change At p base s (set t4 (offset base 46) 5 (mappedBytes (view p t4) (roleAt s) 8)) 46 at a5
  rw [read] at p5 a5
  let t5 := set t4 (offset base 46) 5 (role (pointers base s) (view p s).byteAt)
  have left : HasWord t5 11 (client s) := by
    iterate 5 refine HasWord.keep ?_ (by decide)
    exact h.left
  obtain ⟨p6,a6⟩ := a5.move e left (valid 11 (by decide)) 20 (valid 20 (by decide)) site46
  let t6 := set t5 (offset base 48) 20 (client s)
  have right : HasWord t6 12 (server s) := by
    iterate 6 refine HasWord.keep ?_ (by decide)
    exact h.right
  obtain ⟨p7,a7⟩ := a6.move e right (valid 12 (by decide)) 21 (valid 21 (by decide)) site48
  let t7 := set t6 (offset base 50) 21 (server s)
  refine ⟨t7,p1.trans (p2.trans (p3.trans (p4.trans (p5.trans (p6.trans p7))))),a7,?_,?_,
    (left.keep (by decide)).keep (by decide),right.keep (by decide),?_,wrote _ _ _ _ (by decide),
    ?_,?_,h.slots,progress⟩
  · iterate 7 refine HasWord.keep ?_ (by decide)
    exact h.sp
  · iterate 3 refine HasWord.keep ?_ (by decide)
    exact wrote _ _ _ _ (by decide)
  · refine HasWord.keep ?_ (by decide)
    exact wrote _ _ _ _ (by decide)
  · iterate 2 refine HasWord.keep ?_ (by decide)
    exact wrote _ _ _ _ (by decide)
  · unfold t7 t6 t5 t4 t3 t2 t1 set stage
    repeat apply Native.initialized_put
    exact h.init

end Quic.InstallKeys.RISCV64
