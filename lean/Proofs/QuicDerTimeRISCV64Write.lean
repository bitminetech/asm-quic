import Proofs.QuicDerTimeRISCV64Answer

noncomputable section
namespace Quic.DerTime.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes Heap Block Write readLE)
open Quic.HeapFree.Registered (Event inside returnPC)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.DerTime.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)

set_option maxRecDepth 25000
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

variable {a : Invocation} {load : Load .linuxRV} {s t : RAMMachine}

def writeLog (b : Buffers) : List Event :=
  [⟨b.entry + 444,4,[(.write,b.output,8)]⟩,
   ⟨b.entry + 448,4,[(.write,b.output+8,8)]⟩,
   ⟨b.entry + 452,4,[]⟩]

theorem writeResult {r : Result} (e : Loaded load a) (c : Answer a s r) :
    ∃ t, Runs a (writeLog a.b) s t ∧ Epilogue a (original a) t ∧
      t.regs.get? .PC = some (address a.b.entry 454) ∧ HasWord t 10 0 ∧
      bytes a t = delivered a.b (bytes a s) r := by
  have h := c.active
  obtain ⟨first,second,addr⟩ := e.geometry.outputCells
  obtain ⟨view,spill⟩ := deliveredSaved e.geometry h.bank r (fun i hi => (save_cell e i hi).read)
  have p : At (a := a) load s 444 := ⟨by rw [←e.link.current];exact h.pc,h.frame.1⟩
  have wr1 : canWrite a.b a.b.output 8 := ⟨.inr (.inr rfl),e.geometry.outputAlign,.inl first⟩
  have align : (a.b.output+8).toNat % 8 = 0 := by rw [addr];have := e.geometry.outputAlign;omega
  have wr2 : canWrite a.b (a.b.output+8) 8 := ⟨.inr (.inr rfl),align,.inl second⟩
  obtain ⟨r0,p1⟩ := one_store8 e p (by decide) (base := 22) (src := 5)
    (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide)))
    _ _ _ h.out c.valid 0 rfl (BitVec.add_zero _) wr1 e.geometry.outputAlign
  let u := storeStep load.actualEntry 444 s (a.physical a.b.output) 8 (r.valid.setWidth 64)
  change At (a := a) load u 448 at p1
  obtain ⟨f1,m1⟩ := store_at e h.frame p1.frame wr1 (off := 444) (w := r.valid) rfl
  have ptr : HasWord u 22 a.b.output := h.out.storeKeep
  have data : HasWord u 10 r.seconds := c.seconds.storeKeep
  obtain ⟨r1,p2⟩ := one_store8 e p1 (by decide) (base := 22) (src := 10)
    (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide)))
    _ _ _ ptr data 8 rfl rfl wr2 align
  let v := storeStep load.actualEntry 448 u (a.physical (a.b.output+8)) 8 (r.seconds.setWidth 64)
  change At (a := a) load v 452 at p2
  obtain ⟨f2,m2⟩ := store_at e f1 p2.frame wr2 (off := 448) (w := r.seconds) rfl
  obtain ⟨r2,p3⟩ := one_addi e p2 (by decide) (src := 0) (dst := 10) (.inl rfl)
    (validReg _ (by decide)) (by simp [xreg,duringCall,volatileReg,ScratchRegister]) 0 rfl 0 rfl
  let t := regStep load.actualEntry 452 v 10 0
  change At (a := a) load t 454 at p3
  have see : reg s .x22 = a.b.output := by
    have val : s.regs.get? .x22 = some a.b.output := h.out
    simp [reg,val]
  have see' : reg u .x22 = a.b.output := by
    have val : u.regs.get? .x22 = some a.b.output := ptr
    simp [reg,val]
  have run := r0.append (r1.append r2)
  simp only [observe,e.width,List.cons_append,List.nil_append,see,see'] at run
  have mem : bytes a t = delivered a.b (bytes a s) r := by
    change bytes a v = _
    rw [m2,m1];rfl
  rw [←mem] at view spill
  refine ⟨t,?_,⟨f2.mem p3.frame rfl,view,spill,?_⟩,?_,word_set (validReg _ (by decide)) _,mem⟩
  · unfold writeLog
    rw [e.link.current];exact run
  · exact h.stack.storeKeep.storeKeep.regKeep (by decide)
  · rw [e.link.current];exact p3.pc

end Quic.DerTime.RISCV64
