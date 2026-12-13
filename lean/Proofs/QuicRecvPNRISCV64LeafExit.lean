import Proofs.QuicRecvPNRISCV64RemoveEntry

noncomputable section
namespace Quic.RecvPN.RISCV64
open LeanRV64D LeanRV64D.Functions
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.Put24.Contract (Load)
open Linked (addr)

set_option maxHeartbeats 350000

def leafReturnEvents (l : Load .linuxRV) (im : Image) (off : Nat) : List Access :=
  [event (addr (im.base l) off) 2,event (addr (im.base l) (off + 2)) 2]

theorem leafReturn {l : Load .linuxRV} {g : Guest} {im : Image} {off link : Nat} {s : RAMMachine}
    (loaded : Loaded l g) (head : LeafFrame l g im off link s)
    (aligned : Sail.BitVec.access (addr l.actualEntry link) 0 = 0#1)
    (site0 : off ∈ im.code.starts) (site1 : off + 2 ∈ im.code.starts)
    (row0 : im.atInstruction off = some (2, .ITYPE (0,.Regidx 0,x10.number,.ADDI)))
    (row1 : im.atInstruction (off + 2) = some (2, .JALR (0,.Regidx 1,.Regidx 0))) :
    ∃ t, Fragment l g s (leafReturnEvents l im off) [] t ∧ PublishHead l g link t ∧
      x10.has t 0 ∧ bytesAt g t = bytesAt g s := by
  let a := afterRegister x10 s (addr (im.base l) off) 2 0
  let t := afterJump a (addr (im.base l) (off + 2)) (addr l.actualEntry link) 2
  have li := liAt (width := 2) loaded head.site x10 0 (by decide) site0 row0
  have ha : LeafFrame l g im (off + 2) link a := head.regular (width := 2) x10 0
    (by simp [x10, ScratchRegister]) (by decide) (by decide) (by decide)
  have ret := returnAt (width := 2) loaded ha.site _ ha.returnPC aligned site1 row1
  have zero : x10.has a 0 := afterRegisterKnown _ _ _ _ _ (by decide)
  exact ⟨t, li.append ret, ha.returned, afterJumpKnown _ (by decide) (by decide) zero, rfl⟩

def countExitEvents (l : Load .linuxRV) (g : Guest) (im : Image) (off : Nat) : List Access :=
  [event (addr (im.base l) off) 2 none (some (addr g.layout.space.base countOffset,8))] ++
    leafReturnEvents l im (off + 2)

theorem exitCount {l : Load .linuxRV} {g : Guest} {im : Image} {off link : Nat} {s : RAMMachine}
    (loaded : Loaded l g) (head : LeafFrame l g im off link s) (r : GPR) (value : Address)
    (space : x10.has s g.layout.space.base) (count : r.has s value) (reg : r.reg ≠ .nextPC)
    (aligned : Sail.BitVec.access (addr l.actualEntry link) 0 = 0#1)
    (site0 : off ∈ im.code.starts) (site1 : off + 2 ∈ im.code.starts) (site2 : off + 4 ∈ im.code.starts)
    (row0 : im.atInstruction off = some (2, .STORE (72,r.number,x10.number,8)))
    (row1 : im.atInstruction (off + 2) = some (2, .ITYPE (0,.Regidx 0,x10.number,.ADDI)))
    (row2 : im.atInstruction (off + 4) = some (2, .JALR (0,.Regidx 1,.Regidx 0))) :
    ∃ t, Fragment l g s (countExitEvents l g im off) [] t ∧ PublishHead l g link t ∧
      ∀ q < 2^64, bytesAt g t q = wordStore (bytesAt g s) (g.layout.space.base.toNat + countOffset) value.toNat q := by
  have grant : MayWrite g (addr g.layout.space.base countOffset) := spaceWrite loaded 72 (by decide) (by decide)
  have fits : Fits g.layout.space (addr g.layout.space.base countOffset) 8 :=
    widenSpaceFits loaded (spaceWord loaded 72 (by decide) (by decide)).2
  let a := afterStore g s (addr (im.base l) off) 2 (addr g.layout.space.base countOffset) value
  have write := storeAt (width := 2) loaded head.site x10 r 72 _ _ space count (by decide) reg site0 row0 grant
  have ha : LeafFrame l g im (off + 2) link a := head.store (width := 2) loaded _ _ grant fits
  obtain ⟨t, ran, finish, _, bytes⟩ := leafReturn loaded ha aligned site1 (by simpa [Nat.add_assoc] using site2)
    row1 (by simpa [Nat.add_assoc] using row2)
  refine ⟨t, write.append ran, finish, ?_⟩
  intro q valid
  rw [bytes]
  have updated := afterStoreBytes loaded s (addr (im.base l) off) 2 grant (countNoWrap loaded) value q valid
  have size := spaceSizeBound loaded
  change g.layout.space.base.toNat + 496 ≤ 2^64 at size
  have countAddress : (addr g.layout.space.base countOffset).toNat =
      g.layout.space.base.toNat + countOffset := addrNat _ 72 (by omega)
  rwa [countAddress] at updated

def removeExitEvents (l : Load .linuxRV) (g : Guest) : List Access :=
  [event (addr (Linked.removeEntry l) 52) 2] ++ countExitEvents l g .remove 54

theorem removeExit {l : Load .linuxRV} {g : Guest} (loaded : Loaded l g)
    {i : Nat} {s : RAMMachine} (head : RemoveLoop l g 52 i s) (valid : i < (machineCount g).toNat) :
    ∃ t, Fragment l g s (removeExitEvents l g) [] t ∧ PublishHead l g 126 t ∧
      ∀ q < 2^64, bytesAt g t q =
        wordStore (bytesAt g s) (g.layout.space.base.toNat + countOffset) ((machineCount g).toNat - 1) q := by
  let count := machineCount g - 1
  let a := afterRegister x12 s (addr (Linked.removeEntry l) 52) 2 count
  have step := addiAt (width := 2) loaded head.frame.site x12 x12 (-1) _ head.count
    (by decide) (by decide) (by decide) rfl
  have dec : machineCount g + sign_extend (m := 64) (-1 : BitVec 12) = count := by
    change machineCount g + (-1 : BitVec 64) = machineCount g - 1
    bv_omega
  rw [dec] at step
  have ha : LeafFrame l g .remove 54 126 a := head.frame.regular (width := 2) x12 count
    (by simp [x12, ScratchRegister]) (by decide) (by decide) (by decide)
  have aCount : x12.has a count := afterRegisterKnown _ _ _ _ _ (by decide)
  have aSpace : x10.has a g.layout.space.base :=
    afterRegisterOther _ _ _ _ _ _ _ (by decide) (by decide) (by decide) head.space
  obtain ⟨t, rest, returned, result⟩ := exitCount loaded ha x12 count aSpace aCount (by decide)
    (siteAligned loaded .receiver 126 (by decide)) (by decide) (by decide) (by decide) rfl rfl rfl
  refine ⟨t, step.append rest, returned, ?_⟩
  intro q valid
  have bytes := result q valid
  have n : count.toNat = (machineCount g).toNat - 1 :=
    BitVec.toNat_sub_of_le (by change 1 ≤ (machineCount g).toNat; omega)
  rw [n] at bytes
  exact bytes

end Quic.RecvPN.RISCV64
