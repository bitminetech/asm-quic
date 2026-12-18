import Proofs.QuicCertExtsRISCV64Answer

noncomputable section
namespace Quic.CertExts.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes Heap Block Write readLE)
open Quic.HeapFree.Registered (Event inside returnPC)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.CertExts.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)

set_option maxRecDepth 25000
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

variable {a : Invocation} {load : Load .linuxRV} {s t : RAMMachine}

def writeLog (b : Buffers) : List Event :=
  [⟨b.entry + 568,4,[(.write,b.output,8)]⟩,
   ⟨b.entry + 572,4,[(.write,b.output+8,8)]⟩,
   ⟨b.entry + 576,4,[(.write,b.output+16,8)]⟩,
   ⟨b.entry + 580,4,[]⟩]

theorem writeResult {r : Result} (e : Loaded load a) (c : Answer a s r) :
    ∃ t, Runs a (writeLog a.b) s t ∧ Epilogue a (original a) t ∧
      t.regs.get? .PC = some (address a.b.entry 582) ∧ HasWord t 10 0 ∧
      bytes a t = delivered a.b (bytes a s) r := by
  have h := c.active
  obtain ⟨first,second,third,addr,addr16⟩ := e.geometry.outputCells
  obtain ⟨view,spill⟩ := deliveredSaved e.geometry h.bank r (fun i hi => (save_cell e i hi).read)
  have p0 : At (a := a) load s 568 := ⟨by rw [←e.link.current];exact h.pc,h.frame.1⟩
  have align0 : a.b.output.toNat % 8 = 0 := by have := e.geometry.outputAlign;omega
  have wr0 : canWrite a.b a.b.output 8 := ⟨.inr (.inr (.inr rfl)),align0,.inl first⟩
  have ptr0 : HasWord s 21 a.b.output := h.out
  have data0 : HasWord s 13 (flag r) := c.flagWord
  obtain ⟨r0,p1⟩ := one_store8 e p0 (by decide) (base := 21) (src := 13)
    (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide)))
    _ _ _ ptr0 data0 0 rfl (BitVec.add_zero _) wr0 align0
  let u := storeStep load.actualEntry 568 s (a.physical a.b.output) 8 ((flag r).setWidth 64)
  change At (a := a) load u 572 at p1
  obtain ⟨f1,m1⟩ := store_at e h.frame p1.frame wr0 (off := 568) (w := flag r) rfl
  have see0 : reg s .x21 = a.b.output := by
    have val : s.regs.get? .x21 = some a.b.output := ptr0
    simp [reg,val]
  have align1 : (a.b.output+8).toNat % 8 = 0 := by rw [addr];have := e.geometry.outputAlign;omega
  have wr1 : canWrite a.b (a.b.output+8) 8 := ⟨.inr (.inr (.inr rfl)),align1,.inl second⟩
  have ptr1 : HasWord u 21 a.b.output := h.out.storeKeep
  have data1 : HasWord u 14 (lo r) := c.loWord.storeKeep
  obtain ⟨r1,p2⟩ := one_store8 e p1 (by decide) (base := 21) (src := 14)
    (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide)))
    _ _ _ ptr1 data1 8 rfl rfl wr1 align1
  let v := storeStep load.actualEntry 572 u (a.physical (a.b.output+8)) 8 ((lo r).setWidth 64)
  change At (a := a) load v 576 at p2
  obtain ⟨f2,m2⟩ := store_at e f1 p2.frame wr1 (off := 572) (w := lo r) rfl
  have see1 : reg u .x21 = a.b.output := by
    have val : u.regs.get? .x21 = some a.b.output := ptr1
    simp [reg,val]
  have align2 : (a.b.output+16).toNat % 8 = 0 := by rw [addr16];have := e.geometry.outputAlign;omega
  have wr2 : canWrite a.b (a.b.output+16) 8 := ⟨.inr (.inr (.inr rfl)),align2,.inl third⟩
  have ptr2 : HasWord v 21 a.b.output := h.out.storeKeep.storeKeep
  have data2 : HasWord v 15 (hi r) := c.hiWord.storeKeep.storeKeep
  obtain ⟨r2,p3⟩ := one_store8 e p2 (by decide) (base := 21) (src := 15)
    (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide)))
    _ _ _ ptr2 data2 16 rfl rfl wr2 align2
  let w := storeStep load.actualEntry 576 v (a.physical (a.b.output+16)) 8 ((hi r).setWidth 64)
  change At (a := a) load w 580 at p3
  obtain ⟨f3,m3⟩ := store_at e f2 p3.frame wr2 (off := 576) (w := hi r) rfl
  have see2 : reg v .x21 = a.b.output := by
    have val : v.regs.get? .x21 = some a.b.output := ptr2
    simp [reg,val]
  obtain ⟨r3,p4⟩ := one_addi e p3 (by decide) (src := 0) (dst := 10) (.inl rfl)
    (validReg _ (by decide)) (by simp [xreg,duringCall,volatileReg,ScratchRegister]) 0 rfl 0 rfl
  let t := regStep load.actualEntry 580 w 10 0
  change At (a := a) load t 582 at p4
  have run := r0.append (r1.append (r2.append r3))
  simp only [observe,e.width,List.cons_append,List.nil_append,see0,see1,see2] at run
  have mem : bytes a t = delivered a.b (bytes a s) r := by
    change bytes a w = _
    rw [m3,m2,m1];rfl
  rw [←mem] at view spill
  refine ⟨t,?_,⟨f3.mem p4.frame rfl,view,spill,?_⟩,?_,word_set (validReg _ (by decide)) _,mem⟩
  · unfold writeLog
    rw [e.link.current];exact run
  · exact h.stack.storeKeep.storeKeep.storeKeep.regKeep (by decide)
  · rw [e.link.current];exact p4.pc

end Quic.CertExts.RISCV64
