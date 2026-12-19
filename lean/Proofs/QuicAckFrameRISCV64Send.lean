import Proofs.QuicAckFrameRISCV64Sites

noncomputable section
namespace Quic.AckFrame.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes Heap Block Write readLE)
open Quic.HeapFree.Registered (Event inside returnPC)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.AckFrame.Registered
open Quic.StreamFree.Registered (wordAt written submem subvalid)

set_option maxRecDepth 25000
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)


open EthLib.Networking.Quic (Varint)
open Quic.HeapAlloc.Registered (offset_in)
variable {l : Load .linuxRV} {a : Invocation} {s t : RAMMachine}
    {k : Fin 6} {v : Varint}


open Quic.Put24.Contract (Profile)
variable {dst : Address}
def sendLog (p : Profile) (b : Buffers) (k : Fin 6) : List Event :=
  [⟨b.entry + BitVec.ofNat 64 (putBegin k),fetchWidth (address b.entry (putBegin k)) (putBegin k),[(.write,b.work p,8)]⟩,
   ⟨b.entry + BitVec.ofNat 64 (putBegin k + 2),fetchWidth (address b.entry (putBegin k + 2)) (putBegin k + 2),[]⟩,
   ⟨b.entry + BitVec.ofNat 64 (putBegin k + 4),fetchWidth (address b.entry (putBegin k + 4)) (putBegin k + 4),[(.write,b.cap p,8)]⟩,
   ⟨b.entry + BitVec.ofNat 64 (putBegin k + 6),fetchWidth (address b.entry (putBegin k + 6)) (putBegin k + 6),[(.write,b.cursor p,8)]⟩,
   ⟨b.entry + BitVec.ofNat 64 (putBegin k + 8),fetchWidth (address b.entry (putBegin k + 8)) (putBegin k + 8),[]⟩,
   ⟨b.entry + BitVec.ofNat 64 (putBegin k + 10),fetchWidth (address b.entry (putBegin k + 10)) (putBegin k + 10),[]⟩,
   ⟨b.entry + BitVec.ofNat 64 (putBegin k + 12),fetchWidth (address b.entry (putBegin k + 12)) (putBegin k + 12),[]⟩,
   ⟨b.entry + BitVec.ofNat 64 (putBegin k + 14),fetchWidth (address b.entry (putBegin k + 14)) (putBegin k + 14),[]⟩]


structure Sent (a : Invocation) (k : Fin 6) (v : Varint) (dst : Address) (s t : RAMMachine) : Prop where
  ready : Prepared a k v t
  memory : Deposited .linuxRV a.b (bytes a s) (bytes a t) v dst
  kept : ∀ r : Register, r ≠ .PC → r ≠ .nextPC → r ≠ .x1 → r ≠ .x10 → r ≠ .x11 → r ≠ .x12 →
    t.regs.get? r = s.regs.get? r

theorem slot_store (e : Loaded l a) {x w : Address} {off : Nat} (cell : Cell .linuxRV a.b x) :
    bytes a (storeStep l.actualEntry off s (a.physical x) 8 (w.setWidth (8*8))) =
      written (bytes a s) x w := by
  change bytes a (patch (stage l.actualEntry off s) (a.physical x) 8 (w.setWidth 64)) = _
  rw [BitVec.setWidth_eq]
  exact store_bytes (s := stage l.actualEntry off s) e cell.fit
    ⟨by decide,cell.aligned,.inr (.inr cell.write)⟩ w


theorem atSend0 (k : Fin 6) (b : Address) (s : RAMMachine) :
    observe (address b (putBegin k)) (putBegin k) s =
      ⟨address b (putBegin k),fetchWidth (address b (putBegin k)) (putBegin k),[(.write,reg s .x2 + 112,8)]⟩ := by
  rcases fin6 k with rfl|rfl|rfl|rfl|rfl|rfl <;> rfl

theorem sendSite0 (k : Fin 6) :
    (putBegin k) ∈ rvSites ∧ instructionWidth (putBegin k) = 2 := by
  rcases fin6 k with rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel

theorem sendEnc0 (k : Fin 6) :
    Quic.HeapFree.RISCV64.expand (expand (instructionAt (putBegin k))) = .STORE (112,r 11,r 2,8) := by
  rcases fin6 k with rfl|rfl|rfl|rfl|rfl|rfl <;> rfl

theorem atSend2 (k : Fin 6) (b : Address) (s : RAMMachine) :
    observe (address b (putBegin k + 2)) (putBegin k + 2) s =
      ⟨address b (putBegin k + 2),fetchWidth (address b (putBegin k + 2)) (putBegin k + 2),[]⟩ := by
  rcases fin6 k with rfl|rfl|rfl|rfl|rfl|rfl <;> rfl

theorem sendSite2 (k : Fin 6) :
    (putBegin k + 2) ∈ rvSites ∧ instructionWidth (putBegin k + 2) = 2 := by
  rcases fin6 k with rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel

theorem sendEnc2 (k : Fin 6) :
    Quic.HeapFree.RISCV64.expand (expand (instructionAt (putBegin k + 2))) = .ITYPE (8,r 0,r 12,.ADDI) := by
  rcases fin6 k with rfl|rfl|rfl|rfl|rfl|rfl <;> rfl

theorem atSend4 (k : Fin 6) (b : Address) (s : RAMMachine) :
    observe (address b (putBegin k + 4)) (putBegin k + 4) s =
      ⟨address b (putBegin k + 4),fetchWidth (address b (putBegin k + 4)) (putBegin k + 4),[(.write,reg s .x2 + 120,8)]⟩ := by
  rcases fin6 k with rfl|rfl|rfl|rfl|rfl|rfl <;> rfl

theorem sendSite4 (k : Fin 6) :
    (putBegin k + 4) ∈ rvSites ∧ instructionWidth (putBegin k + 4) = 2 := by
  rcases fin6 k with rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel

theorem sendEnc4 (k : Fin 6) :
    Quic.HeapFree.RISCV64.expand (expand (instructionAt (putBegin k + 4))) = .STORE (120,r 12,r 2,8) := by
  rcases fin6 k with rfl|rfl|rfl|rfl|rfl|rfl <;> rfl

theorem atSend6 (k : Fin 6) (b : Address) (s : RAMMachine) :
    observe (address b (putBegin k + 6)) (putBegin k + 6) s =
      ⟨address b (putBegin k + 6),fetchWidth (address b (putBegin k + 6)) (putBegin k + 6),[(.write,reg s .x2 + 144,8)]⟩ := by
  rcases fin6 k with rfl|rfl|rfl|rfl|rfl|rfl <;> rfl

theorem sendSite6 (k : Fin 6) :
    (putBegin k + 6) ∈ rvSites ∧ instructionWidth (putBegin k + 6) = 2 := by
  rcases fin6 k with rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel

theorem sendEnc6 (k : Fin 6) :
    Quic.HeapFree.RISCV64.expand (expand (instructionAt (putBegin k + 6))) = .STORE (144,r 10,r 2,8) := by
  rcases fin6 k with rfl|rfl|rfl|rfl|rfl|rfl <;> rfl

theorem atSend8 (k : Fin 6) (b : Address) (s : RAMMachine) :
    observe (address b (putBegin k + 8)) (putBegin k + 8) s =
      ⟨address b (putBegin k + 8),fetchWidth (address b (putBegin k + 8)) (putBegin k + 8),[]⟩ := by
  rcases fin6 k with rfl|rfl|rfl|rfl|rfl|rfl <;> rfl

theorem sendSite8 (k : Fin 6) :
    (putBegin k + 8) ∈ rvSites ∧ instructionWidth (putBegin k + 8) = 2 := by
  rcases fin6 k with rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel

theorem sendEnc8 (k : Fin 6) :
    Quic.HeapFree.RISCV64.expand (expand (instructionAt (putBegin k + 8))) = .ITYPE (112,r 2,r 10,.ADDI) := by
  rcases fin6 k with rfl|rfl|rfl|rfl|rfl|rfl <;> rfl

theorem atSend10 (k : Fin 6) (b : Address) (s : RAMMachine) :
    observe (address b (putBegin k + 10)) (putBegin k + 10) s =
      ⟨address b (putBegin k + 10),fetchWidth (address b (putBegin k + 10)) (putBegin k + 10),[]⟩ := by
  rcases fin6 k with rfl|rfl|rfl|rfl|rfl|rfl <;> rfl

theorem sendSite10 (k : Fin 6) :
    (putBegin k + 10) ∈ rvSites ∧ instructionWidth (putBegin k + 10) = 2 := by
  rcases fin6 k with rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel

theorem sendEnc10 (k : Fin 6) :
    Quic.HeapFree.RISCV64.expand (expand (instructionAt (putBegin k + 10))) = .ITYPE (120,r 2,r 11,.ADDI) := by
  rcases fin6 k with rfl|rfl|rfl|rfl|rfl|rfl <;> rfl

theorem atSend12 (k : Fin 6) (b : Address) (s : RAMMachine) :
    observe (address b (putBegin k + 12)) (putBegin k + 12) s =
      ⟨address b (putBegin k + 12),fetchWidth (address b (putBegin k + 12)) (putBegin k + 12),[]⟩ := by
  rcases fin6 k with rfl|rfl|rfl|rfl|rfl|rfl <;> rfl

theorem sendSite12 (k : Fin 6) :
    (putBegin k + 12) ∈ rvSites ∧ instructionWidth (putBegin k + 12) = 2 := by
  rcases fin6 k with rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel

theorem sendEnc12 (k : Fin 6) :
    Quic.HeapFree.RISCV64.expand (expand (instructionAt (putBegin k + 12))) = .ITYPE (128,r 2,r 12,.ADDI) := by
  rcases fin6 k with rfl|rfl|rfl|rfl|rfl|rfl <;> rfl

theorem atSend14 (k : Fin 6) (b : Address) (s : RAMMachine) :
    observe (address b (putBegin k + 14)) (putBegin k + 14) s =
      ⟨address b (putBegin k + 14),fetchWidth (address b (putBegin k + 14)) (putBegin k + 14),[]⟩ := by
  rcases fin6 k with rfl|rfl|rfl|rfl|rfl|rfl <;> rfl

theorem moveMem (a : Invocation) (s : RAMMachine) (base : Address) (off reg : Nat) (value : Address) :
    bytes a (regStep base off s reg value) = bytes a s := rfl

theorem callMem (a : Invocation) (s : RAMMachine) (base : Address) (off : Nat) (dest : Address) :
    bytes a (callStep base off dest s) = bytes a s := rfl

theorem stack_data {b : Buffers} {m n m0 m1 m2 m3 : Bytes}
    (g : Geometry .linuxRV b)
    (first : m0 = written m (b.work .linuxRV) (number v))
    (same : m1 = m0)
    (second : m2 = written m1 (b.cap .linuxRV) 8)
    (third : m3 = written m2 (b.cursor .linuxRV) dst)
    (last : n = m3) : Deposited .linuxRV b m n v dst := by
  rw [last,third,second,same,first]
  exact g.deposited _ _ _

set_option maxHeartbeats 1000000 in
theorem send (e : Loaded l a) (z : Environment a) (p : At (a := a) l s (putBegin k))
    (sp : HasWord s 2 (a.b.fp .linuxRV)) (val : HasWord s 11 (number v)) (dest : HasWord s 10 dst) :
    ∃ t, Runs a (sendLog .linuxRV a.b k) s t ∧ Sent a k v dst s t := by
  have g := e.geometry
  have cap : a.b.fp .linuxRV + 120 = a.b.cap .linuxRV := by
    change _ = a.b.fp .linuxRV + 112 + 8
    rw [BitVec.add_assoc];rfl
  have out : a.b.fp .linuxRV + 128 = a.b.out .linuxRV := by
    change _ = a.b.fp .linuxRV + 112 + 16
    rw [BitVec.add_assoc];rfl
  have cur : a.b.fp .linuxRV + 144 = a.b.cursor .linuxRV := by
    change _ = a.b.fp .linuxRV + 112 + 32
    rw [BitVec.add_assoc];rfl
  let u1 := storeStep l.actualEntry (putBegin k) s (a.physical (a.b.work .linuxRV)) 8 ((number v : Address).setWidth (8*8))
  obtain ⟨r0,p1⟩ := one_store8 e p (base := 2) (src := 11) (sendSite0 k).1 (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide)))
    _ (number v) (a.b.work .linuxRV) sp (val) 112 (sendEnc0 k) rfl
    ⟨by decide,g.valueCell.aligned,.inr (.inr g.valueCell.write)⟩ g.valueCell.aligned
  have m0 : bytes a u1 = written (bytes a s) (a.b.work .linuxRV) (number v) :=
    slot_store (off := (putBegin k)) (w := number v) (s := s) e g.valueCell
  rw [(sendSite0 k).2] at p1
  change At (a := a) l u1 (putBegin k + 2) at p1
  have sp1 : HasWord u1 2 (a.b.fp .linuxRV) := sp.storeKeep
  let u2 := regStep l.actualEntry (putBegin k + 2) u1 12 ((0 : Address) + sign_extend (m := 64) (8 : BitVec 12))
  obtain ⟨r1,p2⟩ := one_addi e p1 (src := 0) (dst := 12) (sendSite2 k).1
    (.inl rfl) (validReg _ (by decide)) (by simp [xreg,duringCall,volatileReg,ScratchRegister]) (0) rfl 8 (sendEnc2 k)
  rw [(sendSite2 k).2] at p2
  change At (a := a) l u2 (putBegin k + 4) at p2
  have sp2 : HasWord u2 2 (a.b.fp .linuxRV) := sp1.regKeep (by decide)
  have twelve : HasWord u2 12 8 := by
    have h : HasWord u2 12 ((0 : Address) + sign_extend (m := 64) (8 : BitVec 12)) :=
      word_set (validReg _ (by decide)) _
    exact h
  let u3 := storeStep l.actualEntry (putBegin k + 4) u2 (a.physical (a.b.cap .linuxRV)) 8 ((8 : Address).setWidth (8*8))
  obtain ⟨r2,p3⟩ := one_store8 e p2 (base := 2) (src := 12) (sendSite4 k).1 (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide)))
    _ (8) (a.b.cap .linuxRV) sp2 (twelve) 120 (sendEnc4 k) cap
    ⟨by decide,g.capCell.aligned,.inr (.inr g.capCell.write)⟩ g.capCell.aligned
  have m2 : bytes a u3 = written (bytes a u2) (a.b.cap .linuxRV) (8) :=
    slot_store (off := (putBegin k + 4)) (w := 8) (s := u2) e g.capCell
  rw [(sendSite4 k).2] at p3
  change At (a := a) l u3 (putBegin k + 6) at p3
  have sp3 : HasWord u3 2 (a.b.fp .linuxRV) := sp2.storeKeep
  let u4 := storeStep l.actualEntry (putBegin k + 6) u3 (a.physical (a.b.cursor .linuxRV)) 8 ((dst : Address).setWidth (8*8))
  obtain ⟨r3,p4⟩ := one_store8 e p3 (base := 2) (src := 10) (sendSite6 k).1 (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide)))
    _ (dst) (a.b.cursor .linuxRV) sp3 ((((dest).storeKeep).regKeep (by decide)).storeKeep) 144 (sendEnc6 k) cur
    ⟨by decide,g.cursorCell.aligned,.inr (.inr g.cursorCell.write)⟩ g.cursorCell.aligned
  have m3 : bytes a u4 = written (bytes a u3) (a.b.cursor .linuxRV) (dst) :=
    slot_store (off := (putBegin k + 6)) (w := dst) (s := u3) e g.cursorCell
  rw [(sendSite6 k).2] at p4
  change At (a := a) l u4 (putBegin k + 8) at p4
  have sp4 : HasWord u4 2 (a.b.fp .linuxRV) := sp3.storeKeep
  let u5 := regStep l.actualEntry (putBegin k + 8) u4 10 ((a.b.fp .linuxRV : Address) + sign_extend (m := 64) (112 : BitVec 12))
  obtain ⟨r4,p5⟩ := one_addi e p4 (src := 2) (dst := 10) (sendSite8 k).1
    (.inr (validReg _ (by decide))) (validReg _ (by decide)) (by simp [xreg,duringCall,volatileReg,ScratchRegister]) (a.b.fp .linuxRV) sp4 112 (sendEnc8 k)
  rw [(sendSite8 k).2] at p5
  change At (a := a) l u5 (putBegin k + 10) at p5
  have sp5 : HasWord u5 2 (a.b.fp .linuxRV) := sp4.regKeep (by decide)
  have arg10 : HasWord u5 10 (a.b.work .linuxRV) := by
    change HasWord u5 10 (a.b.fp .linuxRV + 112)
    exact word_set (validReg _ (by decide)) _
  let u6 := regStep l.actualEntry (putBegin k + 10) u5 11 ((a.b.fp .linuxRV : Address) + sign_extend (m := 64) (120 : BitVec 12))
  obtain ⟨r5,p6⟩ := one_addi e p5 (src := 2) (dst := 11) (sendSite10 k).1
    (.inr (validReg _ (by decide))) (validReg _ (by decide)) (by simp [xreg,duringCall,volatileReg,ScratchRegister]) (a.b.fp .linuxRV) sp5 120 (sendEnc10 k)
  rw [(sendSite10 k).2] at p6
  change At (a := a) l u6 (putBegin k + 12) at p6
  have sp6 : HasWord u6 2 (a.b.fp .linuxRV) := sp5.regKeep (by decide)
  have arg11 : HasWord u6 11 (a.b.cap .linuxRV) := by
    rw [← cap]
    exact word_set (validReg _ (by decide)) _
  let u7 := regStep l.actualEntry (putBegin k + 12) u6 12 ((a.b.fp .linuxRV : Address) + sign_extend (m := 64) (128 : BitVec 12))
  obtain ⟨r6,p7⟩ := one_addi e p6 (src := 2) (dst := 12) (sendSite12 k).1
    (.inr (validReg _ (by decide))) (validReg _ (by decide)) (by simp [xreg,duringCall,volatileReg,ScratchRegister]) (a.b.fp .linuxRV) sp6 128 (sendEnc12 k)
  rw [(sendSite12 k).2] at p7
  change At (a := a) l u7 (putBegin k + 14) at p7
  have sp7 : HasWord u7 2 (a.b.fp .linuxRV) := sp6.regKeep (by decide)
  have arg12 : HasWord u7 12 (a.b.out .linuxRV) := by
    rw [← out]
    exact word_set (validReg _ (by decide)) _

  let t := callStep l.actualEntry (putBegin k + 14) (a.b.child .put) u7
  obtain ⟨r7,pc,frame,link⟩ := putJump e z p7
  have data : Deposited .linuxRV a.b (bytes a s) (bytes a t) v dst := by
    have m1 : bytes a u2 = bytes a u1 := moveMem a u1 _ _ _ _
    have m5 : bytes a u5 = bytes a u4 := moveMem a u4 _ _ _ _
    have m6 : bytes a u6 = bytes a u5 := moveMem a u5 _ _ _ _
    have m7 : bytes a u7 = bytes a u6 := moveMem a u6 _ _ _ _
    have m8 : bytes a t = bytes a u7 := callMem a u7 _ _ _
    have m4 := m8.trans (m7.trans (m6.trans m5))
    exact stack_data (m0 := bytes a u1) (m1 := bytes a u2) (m2 := bytes a u3) (m3 := bytes a u4) g m0 m1 m2 m3 m4
  have path := r0.append (r1.append (r2.append (r3.append (r4.append (r5.append (r6.append (r7)))))))
  have callSP : HasWord t 2 (a.b.childSP .linuxRV) := by
    change HasWord t 2 (a.b.fp .linuxRV - 0#64)
    rw [BitVec.sub_zero]
    exact sp7.callKeep (by decide)
  have valueArg : HasWord t 10 (a.b.work .linuxRV) :=
    ((arg10.regKeep (by decide)).regKeep (by decide)).callKeep (by decide)
  have capArg : HasWord t 11 (a.b.cap .linuxRV) :=
    (arg11.regKeep (by decide)).callKeep (by decide)
  have outArg : HasWord t 12 (a.b.out .linuxRV) := arg12.callKeep (by decide)
  refine ⟨t,?_,⟨frame,data.staged,pc,callSP,valueArg,capArg,outArg,?_⟩,data,?_⟩
  · simp only [atSend0,atSend2,atSend4,atSend6,atSend8,atSend10,atSend12,atSend14,reg2 sp,reg2 sp2,reg2 sp3,
      cap,cur,List.cons_append,List.nil_append] at path
    unfold sendLog
    rw [e.located.entry]
    exact path
  · rw [fromPut e k]
    exact link
  · intro r pc nx ra a0 a1 a2
    change r ≠ xreg 10 at a0
    change r ≠ xreg 11 at a1
    change r ≠ xreg 12 at a2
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
    rw [next a2,next a1,next a0,write,write,next a2,write]

end Quic.AckFrame.RISCV64
