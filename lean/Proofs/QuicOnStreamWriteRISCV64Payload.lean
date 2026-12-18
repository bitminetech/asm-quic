import Proofs.QuicOnStreamWriteRISCV64Init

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

def payloadLog (p : Buffers) : List Event :=
  [⟨p.entry + 142, 4, []⟩,
   ⟨p.entry + 146, 4, []⟩,
   ⟨p.entry + 150, 2, [(.write,p.request .linuxRV,8)]⟩,
   ⟨p.entry + 152, 4, []⟩]

theorem payload_scope (e : Loaded load a) :
    Scoped .linuxRV a.b (payloadLog a.b) := by
  have size : (a.b.code .linuxRV).size = 244 := by rfl
  refine Scoped.cons (e.geometry.observed (d := 142) (w := 4) (by rw [size];decide) (by decide) noAccess) ?_
  refine Scoped.cons (e.geometry.observed (d := 146) (w := 4) (by rw [size];decide) (by decide) noAccess) ?_
  refine Scoped.cons (e.geometry.observed (d := 150) (w := 2) (by rw [size];decide) (by decide) (singleAccess (.inr e.geometry.request.1))) ?_
  refine Scoped.cons (e.geometry.observed (d := 152) (w := 4) (by rw [size];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem stage_payload (e : Loaded load a) (c : Control a (initArena a) s)
    (live : Active a s) (pc : s.regs.get? .PC = some (address (buffers a).entry 142))
    (chunk : HasWord s 19 (BitVec.ofNat 64 a.x.chunk)) (ptr : HasWord s 20 (chunkPtr a.b a.x)) :
    ∃ t, Runs a (payloadLog a.b) s t ∧ Control a (initArena a) t ∧ Active a t ∧
      HasWord t 19 (BitVec.ofNat 64 a.x.chunk) ∧ wordAt (bytes a t) (a.b.request .linuxRV) = BitVec.ofNat 64 (a.x.count) ∧
      t.regs.get? .PC = some (address (buffers a).entry 154) ∧
      HasWord t 10 (chunkPtr a.b a.x + 16) ∧ HasWord t 11 (a.b.event + 32) ∧ HasWord t 12 (a.b.request .linuxRV) := by
  have cell := request_cell e
  have p49 := c.atPC e (off := 142) pc
  have r49 := one_addi e p49 (by decide) (src := 20) (dst := 10)
    (.inr (validReg _ (by decide))) (validReg _ (by decide)) (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ ptr 16 rfl
  let u50 := regStep load.actualEntry 142 s 10 (chunkPtr a.b a.x + 16)
  have p50 : At (a := a) load u50 146 := r49.2
  have v50 : HasWord u50 10 (chunkPtr a.b a.x + 16) := word_set (validReg _ (by decide)) _
  have r50 := one_addi e p50 (by decide) (src := 21) (dst := 11)
    (.inr (validReg _ (by decide))) (validReg _ (by decide)) (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ (c.event.regKeep (by decide)) 32 rfl
  let u51 := regStep load.actualEntry 146 u50 11 (a.b.event + 32)
  have p51 : At (a := a) load u51 150 := r50.2
  have v51 : HasWord u51 11 (a.b.event + 32) := word_set (validReg _ (by decide)) _
  have sp : HasWord u51 2 (frameBase a.b) := ((c.sp.regKeep (by decide)).regKeep (by decide))
  have cnt : HasWord u51 22 (BitVec.ofNat 64 a.x.count) := ((live.count.regKeep (by decide)).regKeep (by decide))
  have ok : canWrite a.b (a.b.request .linuxRV) 8 :=
    ⟨.inr (.inr rfl),cell.aligned,.inr cell.write⟩
  have r51 := one_store8 e p51 (by decide) (base := 2) (src := 22)
    (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide))) _ _ _ sp cnt 96 rfl
    (request_addr a.b).symm ok cell.aligned
  let u52 := storeStep load.actualEntry 150 u51 (a.physical (a.b.request .linuxRV)) 8
    ((BitVec.ofNat 64 a.x.count).setWidth 64)
  have p52 : At (a := a) load u52 152 := r51.2
  obtain ⟨f51,m51⟩ := store_at e (c.frame.mem p51.frame rfl) p52.frame ok (t := u52)
    (w := BitVec.ofNat 64 a.x.count) (off := 150) rfl
  have r52 := one_addi e p52 (by decide) (src := 2) (dst := 12)
    (.inr (validReg _ (by decide))) (validReg _ (by decide)) (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ sp.storeKeep 96 rfl
  let u53 := regStep load.actualEntry 152 u52 12 (frameBase a.b + 96)
  have p53 : At (a := a) load u53 154 := r52.2
  have v53 : HasWord u53 12 (frameBase a.b + 96) := word_set (validReg _ (by decide)) _
  have localEq : a.b.request .linuxRV = localAt a.b 96 := request_addr a.b
  have write := m51
  rw [localEq] at write
  obtain ⟨view,spill⟩ := temp_store e c (t := u53) (d := 96)
    (by decide) (by decide) (by decide) write
  have stored : wordAt (bytes a u52) (a.b.request .linuxRV) = BitVec.ofNat 64 (a.x.count) := by rw [m51,wordWritten]
  refine ⟨u53,?_,⟨f51.mem p53.frame rfl,view,spill,sp.storeKeep.regKeep (by decide),
    ((c.state.regKeep (by decide)).regKeep (by decide)).storeKeep.regKeep (by decide),((c.event.regKeep (by decide)).regKeep (by decide)).storeKeep.regKeep (by decide)⟩,
    ⟨((live.ptr.regKeep (by decide)).regKeep (by decide)).storeKeep.regKeep (by decide),cnt.storeKeep.regKeep (by decide)⟩,
    ((chunk.regKeep (by decide)).regKeep (by decide)).storeKeep.regKeep (by decide),stored,by rw [e.entry];exact p53.pc,
    (v50.regKeep (by decide)).storeKeep.regKeep (by decide),v51.storeKeep.regKeep (by decide),?_⟩
  · have run := (((r49.1.append r50.1).append r51.1).append r52.1)
    simp only [observe,e.width,List.cons_append,List.nil_append,reg2 sp] at run
    rw [payloadLog,e.entry,request_addr]
    exact run
  · rw [request_addr];exact v53

end Quic.OnStreamWrite.RISCV64
