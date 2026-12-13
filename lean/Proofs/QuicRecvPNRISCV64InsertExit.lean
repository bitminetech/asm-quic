import Proofs.QuicRecvPNRISCV64InsertLoop
import Proofs.QuicRecvPNRISCV64LeafMemory

noncomputable section
namespace Quic.RecvPN.RISCV64
open LeanRV64D LeanRV64D.Functions
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.Put24.Contract (Load)
open Linked (addr)

set_option maxHeartbeats 450000

def insertionWrite (space i count packet : Nat) (mem : ByteMemory) : ByteMemory :=
  let dst := slotAddress space i
  wordStore (wordStore (wordStore mem dst packet) (dst + 8) packet) (space + countOffset) count

def insertExitEvents (l : Load .linuxRV) (g : Guest) (i : Nat) : List Access :=
  let base := Linked.insertEntry l
  [event (addr base 62) 4,event (addr base 66) 2,
    event (addr base 68) 4 none (some (slot g i,8)),
    event (addr base 72) 4 none (some (addr (slot g i) 8,8)),event (addr base 76) 2] ++
    countExitEvents l g .insert 78

theorem insertExit {l : Load .linuxRV} {g : Guest} (loaded : Loaded l g)
    {i : Nat} {s : RAMMachine} (head : InsertLoop l g 62 i i s) (bound : i < 12) :
    ∃ t, Fragment l g s (insertExitEvents l g i) [] t ∧ PublishHead l g 166 t ∧
      BytesAgree (bytesAt g t) (insertionWrite g.layout.space.base.toNat i (insertCursor g + 1)
        (machinePacket g).toNat (bytesAt g s)) := by
  let base := Linked.insertEntry l
  let dest := slot g i
  let packet := machinePacket g
  let n := BitVec.ofNat 64 (insertCursor g + 1)
  obtain ⟨a, compute, ha, ptr, bytes, keep⟩ :=
    leafSlot loaded slotInsertPlace head.frame i bound head.index head.first
  let b := afterStore g a (addr base 68) 4 dest packet
  let c := afterStore g b (addr base 72) 4 (addr dest 8) packet
  let d := afterRegister x13 c (addr base 76) 2 n
  have pa : x12.has a packet := keep _ _ (by decide) (by decide) (by decide) head.packet
  have write0 : MayWrite g dest := by
    simpa only [dest, addr, BitVec.add_zero] using slotWrite loaded i 0 bound (Or.inl rfl)
  have write1 : MayWrite g (addr dest 8) := slotWrite loaded i 8 bound (Or.inr rfl)
  have fit0 : Fits g.layout.space dest 8 := by
    simpa only [dest, addr, BitVec.add_zero] using widenSpaceFits loaded (slotFits loaded i 0 bound (Or.inl rfl))
  have fit1 : Fits g.layout.space (addr dest 8) 8 := widenSpaceFits loaded (slotFits loaded i 8 bound (Or.inr rfl))
  have wrap0 : dest.toNat + 8 ≤ 2^64 := by
    simpa only [dest, addr, BitVec.add_zero] using slotNoWrap loaded i 0 bound (Or.inl rfl)
  have zero := zeroImmediate dest
  have step0 := storeAt (width := 4) loaded ha.site x16 x12 0 dest packet ptr pa (by decide) (by decide)
    (by decide) rfl (by rw [zero]; exact write0)
  rw [zero] at step0
  have hb : LeafFrame l g .insert 72 166 b := ha.store (width := 4) loaded _ _ write0 fit0
  have bPtr : x16.has b dest := afterStoreKnown _ _ _ _ _ _ _ _ (by decide) (by decide) ptr
  have bPN : x12.has b packet := afterStoreKnown _ _ _ _ _ _ _ _ (by decide) (by decide) pa
  have step1 := storeAt (width := 4) loaded hb.site x16 x12 8 dest packet bPtr bPN (by decide) (by decide)
    (by decide) rfl write1
  have hc : LeafFrame l g .insert 76 166 c := hb.store (width := 4) loaded _ _ write1 fit1
  have preserve (r : GPR) (v : Address) (npc : r.reg ≠ .PC) (nn : r.reg ≠ .nextPC) (n16 : r.reg ≠ x16.reg)
      (h : r.has s v) : r.has c v :=
    afterStoreKnown _ _ _ _ _ _ _ _ npc nn
      (afterStoreKnown _ _ _ _ _ _ _ _ npc nn (keep r v npc nn n16 h))
  have cCount : x13.has c (BitVec.ofNat 64 (insertCursor g)) :=
    preserve _ _ (by decide) (by decide) (by decide) head.count
  have cSpace : x10.has c g.layout.space.base :=
    preserve _ _ (by decide) (by decide) (by decide) head.space
  have step2 := addiAt (width := 2) loaded hc.site x13 x13 1 _ cCount (by decide) (by decide) (by decide) rfl
  have nEq : BitVec.ofNat 64 (insertCursor g) + sign_extend (m := 64) (1 : BitVec 12) = n :=
    (BitVec.ofNat_add _ _).symm
  rw [nEq] at step2
  have hd : LeafFrame l g .insert 78 166 d := hc.regular (width := 2) x13 n
    (by simp [x13, ScratchRegister]) (by decide) (by decide) (by decide)
  have dCount : x13.has d n := afterRegisterKnown _ _ _ _ _ (by decide)
  have dSpace : x10.has d g.layout.space.base := afterRegisterOther _ _ _ _ _ _ _ (by decide) (by decide) (by decide) cSpace
  obtain ⟨t, returned, final, image⟩ := exitCount loaded hd x13 n dSpace dCount (by decide)
    (siteAligned loaded .receiver 166 (by decide)) (by decide) (by decide) (by decide) rfl rfl rfl
  refine ⟨t, (((compute.append step0).append step1).append step2).append returned, final, ?_⟩
  have first : BytesAgree (bytesAt g b) (wordStore (bytesAt g a) dest.toNat packet.toNat) :=
    afterStoreBytes loaded a (addr base 68) 4 write0 wrap0 packet
  have second : BytesAgree (bytesAt g c) (wordStore (bytesAt g b) (addr dest 8).toNat packet.toNat) :=
    afterStoreBytes loaded b (addr base 72) 4 write1 (slotNoWrap loaded i 8 bound (Or.inr rfl)) packet
  have nNat : n.toNat = insertCursor g + 1 := by
    have small : insertCursor g + 1 < 2^64 := by unfold insertCursor; omega
    simp [n, Nat.mod_eq_of_lt small]
  have total := (fun q valid => (image q valid).trans ((second.store _ _) q valid |>.trans
    (((first.store _ _).store _ _) q valid)))
  rw [bytes, nNat, show dest.toNat = slotAddress g.layout.space.base.toNat i from slotsZero loaded i bound,
    show (addr dest 8).toNat = slotAddress g.layout.space.base.toNat i + 8 from slotsAddress loaded i 8 bound (by decide)] at total
  exact total

end Quic.RecvPN.RISCV64
