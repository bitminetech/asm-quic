import Proofs.QuicTPWriteRISCV64Dispatch

noncomputable section
namespace Quic.TPWrite.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes Heap Block Write readLE)
open Quic.HeapFree.Registered (Event inside returnPC)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.TPWrite.Registered
open Quic.StreamFree.Registered (wordAt written submem subvalid)

set_option maxRecDepth 25000
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)

open Quic.HeapAlloc.Registered (offset_in)
variable {l : Load .linuxRV} {a : Invocation} {s t : RAMMachine}
    {k : Fin 6} {key v : EthLib.Networking.Quic.Varint}

variable {off : Nat}

variable {dst : Address}

theorem send (e : Loaded l a) (z : Environment a) (p : At (a := a) l s (putBegin k))
    (sp : HasWord s 2 (a.b.fp .linuxRV)) (id : HasWord s 11 (BitVec.ofNat 64 key.val))
    (val : HasWord s 12 (BitVec.ofNat 64 v.val)) (dest : HasWord s 10 dst)
    (room : wordAt (bytes a s) (field .linuxRV a.b 16) = 17) :
    ∃ t, Runs a (sendLog a.b k) s t ∧ Sent a k key v dst s t := by
  have g := e.geometry
  have addr0 : a.b.fp .linuxRV + 112 = field .linuxRV a.b 0 := by
    change _ = a.b.fp .linuxRV + 112 + 0
    rw [BitVec.add_assoc];rfl
  have c0 := g.slot (i := 0) (by decide) (by decide)
  have addr8 : a.b.fp .linuxRV + 120 = field .linuxRV a.b 8 := by
    change _ = a.b.fp .linuxRV + 112 + 8
    rw [BitVec.add_assoc];rfl
  have c8 := g.slot (i := 8) (by decide) (by decide)
  have addr16 : a.b.fp .linuxRV + 128 = field .linuxRV a.b 16 := by
    change _ = a.b.fp .linuxRV + 112 + 16
    rw [BitVec.add_assoc];rfl
  have c16 := g.slot (i := 16) (by decide) (by decide)
  have addr24 : a.b.fp .linuxRV + 136 = field .linuxRV a.b 24 := by
    change _ = a.b.fp .linuxRV + 112 + 24
    rw [BitVec.add_assoc];rfl
  have c24 := g.slot (i := 24) (by decide) (by decide)
  have addr32 : a.b.fp .linuxRV + 144 = field .linuxRV a.b 32 := by
    change _ = a.b.fp .linuxRV + 112 + 32
    rw [BitVec.add_assoc];rfl
  let u1 := storeStep l.actualEntry (putBegin k) s
    (a.physical (field .linuxRV a.b 24)) 8 ((dst : Address).setWidth (8*8))
  obtain ⟨r0,p1⟩ := one_store8 e p (base := 2) (src := 10) (sendSite0 k).1
    (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide)))
    _ (dst) (field .linuxRV a.b 24) sp dest 136 (sendEnc0 k) addr24
    ⟨by decide,c24.aligned,.inr (.inr c24.write)⟩ c24.aligned
  have m0 : bytes a u1 = written (bytes a s) (field .linuxRV a.b 24) (dst) :=
    slot_store (off := putBegin k) (w := dst) (s := s) e c24
  rw [(sendSite0 k).2] at p1
  change At (a := a) l u1 (putBegin k + 2) at p1
  have sp1 : HasWord u1 2 (a.b.fp .linuxRV) := sp.storeKeep
  let u2 := storeStep l.actualEntry (putBegin k + 2) u1
    (a.physical (field .linuxRV a.b 0)) 8 ((BitVec.ofNat 64 key.val : Address).setWidth (8*8))
  obtain ⟨r1,p2⟩ := one_store8 e p1 (base := 2) (src := 11) (sendSite2 k).1
    (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide)))
    _ (BitVec.ofNat 64 key.val) (field .linuxRV a.b 0) sp1 id.storeKeep 112 (sendEnc2 k) addr0
    ⟨by decide,c0.aligned,.inr (.inr c0.write)⟩ c0.aligned
  have m1 : bytes a u2 = written (bytes a u1) (field .linuxRV a.b 0) (BitVec.ofNat 64 key.val) :=
    slot_store (off := putBegin k + 2) (w := BitVec.ofNat 64 key.val) (s := u1) e c0
  rw [(sendSite2 k).2] at p2
  change At (a := a) l u2 (putBegin k + 4) at p2
  have sp2 : HasWord u2 2 (a.b.fp .linuxRV) := sp1.storeKeep
  let u3 := storeStep l.actualEntry (putBegin k + 4) u2
    (a.physical (field .linuxRV a.b 8)) 8 ((BitVec.ofNat 64 v.val : Address).setWidth (8*8))
  obtain ⟨r2,p3⟩ := one_store8 e p2 (base := 2) (src := 12) (sendSite4 k).1
    (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide)))
    _ (BitVec.ofNat 64 v.val) (field .linuxRV a.b 8) sp2 val.storeKeep.storeKeep 120 (sendEnc4 k) addr8
    ⟨by decide,c8.aligned,.inr (.inr c8.write)⟩ c8.aligned
  have m2 : bytes a u3 = written (bytes a u2) (field .linuxRV a.b 8) (BitVec.ofNat 64 v.val) :=
    slot_store (off := putBegin k + 4) (w := BitVec.ofNat 64 v.val) (s := u2) e c8
  rw [(sendSite4 k).2] at p3
  change At (a := a) l u3 (putBegin k + 6) at p3
  have sp3 : HasWord u3 2 (a.b.fp .linuxRV) := sp2.storeKeep
  let u4 := regStep l.actualEntry (putBegin k + 6) u3 10
    (a.b.fp .linuxRV + sign_extend (m := 64) (112 : BitVec 12))
  obtain ⟨r3,p4⟩ := one_addi e p3 (src := 2) (dst := 10) (sendSite6 k).1
    (.inr (validReg _ (by decide))) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) (a.b.fp .linuxRV) sp3 112 (sendEnc6 k)
  have arg10 : HasWord u4 10 (field .linuxRV a.b 0) := by
    rw [← addr0]
    exact word_set (validReg _ (by decide)) _
  rw [(sendSite6 k).2] at p4
  change At (a := a) l u4 (putBegin k + 8) at p4
  have sp4 : HasWord u4 2 (a.b.fp .linuxRV) := sp3.regKeep (by decide)
  let u5 := regStep l.actualEntry (putBegin k + 8) u4 11
    (a.b.fp .linuxRV + sign_extend (m := 64) (120 : BitVec 12))
  obtain ⟨r4,p5⟩ := one_addi e p4 (src := 2) (dst := 11) (sendSite8 k).1
    (.inr (validReg _ (by decide))) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) (a.b.fp .linuxRV) sp4 120 (sendEnc8 k)
  have arg11 : HasWord u5 11 (field .linuxRV a.b 8) := by
    rw [← addr8]
    exact word_set (validReg _ (by decide)) _
  rw [(sendSite8 k).2] at p5
  change At (a := a) l u5 (putBegin k + 10) at p5
  have sp5 : HasWord u5 2 (a.b.fp .linuxRV) := sp4.regKeep (by decide)
  let u6 := regStep l.actualEntry (putBegin k + 10) u5 12
    (a.b.fp .linuxRV + sign_extend (m := 64) (128 : BitVec 12))
  obtain ⟨r5,p6⟩ := one_addi e p5 (src := 2) (dst := 12) (sendSite10 k).1
    (.inr (validReg _ (by decide))) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) (a.b.fp .linuxRV) sp5 128 (sendEnc10 k)
  have arg12 : HasWord u6 12 (field .linuxRV a.b 16) := by
    rw [← addr16]
    exact word_set (validReg _ (by decide)) _
  rw [(sendSite10 k).2] at p6
  change At (a := a) l u6 (putBegin k + 12) at p6
  have sp6 : HasWord u6 2 (a.b.fp .linuxRV) := sp5.regKeep (by decide)
  let u7 := regStep l.actualEntry (putBegin k + 12) u6 13
    (a.b.fp .linuxRV + sign_extend (m := 64) (144 : BitVec 12))
  obtain ⟨r6,p7⟩ := one_addi e p6 (src := 2) (dst := 13) (sendSite12 k).1
    (.inr (validReg _ (by decide))) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) (a.b.fp .linuxRV) sp6 144 (sendEnc12 k)
  have arg13 : HasWord u7 13 (field .linuxRV a.b 32) := by
    rw [← addr32]
    exact word_set (validReg _ (by decide)) _
  rw [(sendSite12 k).2] at p7
  change At (a := a) l u7 (putBegin k + 14) at p7
  have sp7 : HasWord u7 2 (a.b.fp .linuxRV) := sp6.regKeep (by decide)

  let t := callStep l.actualEntry (putBegin k + 14) (a.b.child .integer) u7
  obtain ⟨r7,pc,frame,link⟩ := putJump e z p7
  have ret : t.regs.get? .x1 = some (continuation (a.calls k)) := by
    rw [fromPut e k]
    exact link
  have data : Deposited .linuxRV a.b (bytes a s) (bytes a t) key v dst := by
    change Deposited .linuxRV a.b (bytes a s) (bytes a u3) key v dst
    rw [m2,m1,m0]
    exact g.deposited _ _ _ _ room
  have path := r0.append (r1.append (r2.append (r3.append (r4.append (r5.append (r6.append (r7)))))))
  have callSP : HasWord t 2 (a.b.childSP .linuxRV) := by
    change HasWord t 2 (a.b.fp .linuxRV - 0#64)
    rw [BitVec.sub_zero]
    exact sp7.callKeep (by decide)
  have a10 : HasWord t 10 (field .linuxRV a.b 0) :=
    (((arg10.regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).callKeep (by decide)
  have a11 : HasWord t 11 (field .linuxRV a.b 8) :=
    ((arg11.regKeep (by decide)).regKeep (by decide)).callKeep (by decide)
  have a12 : HasWord t 12 (field .linuxRV a.b 16) :=
    (arg12.regKeep (by decide)).callKeep (by decide)
  have a13 : HasWord t 13 (field .linuxRV a.b 32) :=
    arg13.callKeep (by decide)

  have same : bytes a t = bytes a t := rfl
  refine ⟨t,?_,⟨frame,pc,callSP,a10,a11,a12,a13,
    (mappedWord c0.fit same).trans data.idWord,(mappedWord c8.fit same).trans data.valueWord,
    (mappedWord c16.fit same).trans data.available,ret,frame.saved e k ret⟩,data,?_⟩
  · simp only [atSend0,atSend2,atSend4,atSend6,atSend8,atSend10,atSend12,atSend14,
      reg2 sp,reg2 sp1,reg2 sp2,addr0,addr8,addr24,List.cons_append,List.nil_append] at path
    unfold sendLog
    rw [e.located.entry]
    exact path
  · intro r pc nx ra a0 a1 a2 a3
    change r ≠ xreg 10 at a0
    change r ≠ xreg 11 at a1
    change r ≠ xreg 12 at a2
    change r ≠ xreg 13 at a3
    have next {m : RAMMachine} {off : Nat} {dst : Nat} {data : Address} (ne : r ≠ xreg dst) :
        (regStep l.actualEntry off m dst data).regs.get? r = m.regs.get? r := by
      unfold regStep stage
      rw [read_put_other _ _ _ _ pc,read_put_other _ _ _ _ ne,read_put_other _ _ _ _ nx]
    have write {m : RAMMachine} {off : Nat} {addr : Address} {data : BitVec (8*8)} :
        (storeStep l.actualEntry off m addr 8 data).regs.get? r = m.regs.get? r := by
      unfold storeStep stage
      rw [read_put_other _ _ _ _ pc,patch_regs,read_put_other _ _ _ _ nx]
    unfold t callStep stage
    rw [read_put_other _ _ _ _ pc,read_put_other _ _ _ _ ra,
      read_put_other _ _ _ _ nx, read_put_other _ _ _ _ nx]
    unfold u7 u6 u5 u4 u3 u2 u1
    rw [next a3,next a2,next a1,next a0,write,write,write]

end Quic.TPWrite.RISCV64
