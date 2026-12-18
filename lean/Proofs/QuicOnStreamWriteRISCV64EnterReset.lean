import Proofs.QuicOnStreamWriteRISCV64ResetReady

noncomputable section
namespace Quic.OnStreamWrite.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes Heap Block Write readLE)
open Quic.HeapFree.Registered (Event inside returnPC)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.OnStreamWrite.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)

set_option maxRecDepth 25000
set_option maxHeartbeats 750000
set_option linter.unusedSimpArgs false

variable {a : Invocation} {load : Load .linuxRV} {s t : RAMMachine}

theorem reg12 {v : Address} (h : HasWord s 12 v) : reg s .x12 = v := by
  change s.regs.get? .x12 = some v at h
  simp [reg,h]

def rejectLog (p : Buffers) : List Event :=
  [⟨p.entry + 202, 2, []⟩,
   ⟨p.entry + 204, 4, []⟩,
   ⟨p.entry + 206, 2, []⟩,
   ⟨p.entry + 208, 4, [(.write,p.error .linuxRV,8)]⟩,
   ⟨p.entry + 212, 4, []⟩]

theorem reject_scope (e : Loaded load a) :
    Scoped .linuxRV a.b (rejectLog a.b) := by
  have size : (a.b.code .linuxRV).size = 244 := by rfl
  refine Scoped.cons (e.geometry.observed (d := 202) (w := 2) (by rw [size];decide) (by decide) noAccess) ?_
  refine Scoped.cons (e.geometry.observed (d := 204) (w := 4) (by rw [size];decide) (by decide) noAccess) ?_
  refine Scoped.cons (e.geometry.observed (d := 206) (w := 2) (by rw [size];decide) (by decide) noAccess) ?_
  refine Scoped.cons (e.geometry.observed (d := 208) (w := 4) (by rw [size];decide) (by decide) (singleAccess (.inr e.geometry.error.1))) ?_
  refine Scoped.cons (e.geometry.observed (d := 212) (w := 4) (by rw [size];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem enter_reset (e : Loaded load a) (c : Control a (original a) s)
    (pc : s.regs.get? .PC = some (address (buffers a).entry 202)) (slot : wordAt (bytes a s) (a.b.locator .linuxRV) = a.x.offset) :
    ∃ t, Runs a (rejectLog a.b) s t ∧ ResetReady a t := by
  have cell := error_cell e
  have p67 := c.atPC e (off := 202) pc
  have r67 := one_add e p67 (by decide) (lhs := 0) (rhs := 9) (dst := 10)
    (.inl rfl) (.inr (validReg _ (by decide))) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) 0#64 _ rfl c.state rfl
  dsimp only at r67
  rw [BitVec.zero_add] at r67
  let u68 := regStep load.actualEntry 202 s 10 (a.b.state)
  have p68 : At (a := a) load u68 204 := r67.2
  have v68 : HasWord u68 10 (a.b.state) := word_set (validReg _ (by decide)) _
  have r68 := one_addi e p68 (by decide) (src := 2) (dst := 11)
    (.inr (validReg _ (by decide))) (validReg _ (by decide)) (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ (c.sp.regKeep (by decide)) 80 rfl
  let u69 := regStep load.actualEntry 204 u68 11 (frameBase a.b + 80)
  have p69 : At (a := a) load u69 206 := r68.2
  have v69 : HasWord u69 11 (frameBase a.b + 80) := word_set (validReg _ (by decide)) _
  have r69 := one_addi e p69 (by decide) (src := 2) (dst := 12)
    (.inr (validReg _ (by decide))) (validReg _ (by decide)) (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ ((c.sp.regKeep (by decide)).regKeep (by decide)) 88 rfl
  let u70 := regStep load.actualEntry 206 u69 12 (frameBase a.b + 88)
  have p70 : At (a := a) load u70 208 := r69.2
  have v70 : HasWord u70 12 (frameBase a.b + 88) := word_set (validReg _ (by decide)) _
  have ptr : HasWord u70 12 (a.b.error .linuxRV) := by rw [error_addr];exact v70
  have ok : canWrite a.b (a.b.error .linuxRV) 8 :=
    ⟨.inr (.inr rfl),cell.aligned,.inr cell.write⟩
  have r70 := one_store8 e p70 (by decide) (base := 12) (src := 0)
    (.inr (validReg _ (by decide))) (.inl rfl) _ 0 _ ptr rfl 0 rfl
    (by change a.b.error .linuxRV + 0 = _;bv_omega) ok cell.aligned
  let u71 := storeStep load.actualEntry 208 u70 (a.physical (a.b.error .linuxRV)) 8
    ((0#64).setWidth 64)
  have p71 : At (a := a) load u71 212 := r70.2
  obtain ⟨f70,m70⟩ := store_at e (c.frame.mem p70.frame rfl) p71.frame ok (t := u71)
    (w := 0#64) (off := 208) rfl
  obtain ⟨view,spill,word,zero⟩ := error_store e c (t := u71) slot m70
  let out := callStep load.actualEntry 212 a.b.reset u71
  obtain ⟨r71,dest,frame,link⟩ := one_call e p71 (by decide) rfl
    236 rfl _ (reset_target e) (reset_aligned e)
  have offset : HasWord u69 11 (a.b.locator .linuxRV) := by rw [locator_addr];exact v69
  refine ⟨out,?_,⟨f70.mem frame rfl,view,spill,word,zero,dest,link,
    ((v68.regKeep (by decide)).regKeep (by decide)).storeKeep.callKeep (by decide),
    (offset.regKeep (by decide)).storeKeep.callKeep (by decide),
    ptr.storeKeep.callKeep (by decide),
    (((c.sp.regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).storeKeep.callKeep (by decide)⟩⟩
  have run := (((r67.1.append r68.1).append r69.1).append r70.1).append r71
  simp only [observe,e.width,List.cons_append,List.nil_append,reg12 ptr] at run
  rw [rejectLog,e.entry];exact run

end Quic.OnStreamWrite.RISCV64
