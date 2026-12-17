import Proofs.QuicOnOpenStreamRISCV64Decision

noncomputable section
namespace Quic.OnOpenStream.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes Heap Block Write readLE)
open Quic.HeapFree.Registered (Event inside returnPC)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.OnOpenStream.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)

set_option maxRecDepth 25000
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

variable {a : Invocation} {load : Load .linuxRV} {s t : RAMMachine}

def idsLog (p : Buffers) : List Event :=
  [⟨p.entry + 78, 2, []⟩,
   ⟨p.entry + 80, 4, [(.read,localAt p 80,8)]⟩,
   ⟨p.entry + 82, 2, [(.write,localAt p 112,8)]⟩,
   ⟨p.entry + 84, 4, []⟩]

theorem ids_scope (e : Loaded load a) : Scoped .linuxRV a.b (idsLog a.b) := by
  have size : (a.b.code .linuxRV).size = 160 := by rfl
  refine Scoped.cons (e.geometry.observed (d := 78) (w := 2) (by rw [size];decide) (by decide) noAccess) ?_
  refine Scoped.cons (e.geometry.observed (d := 80) (w := 4) (by rw [size];decide) (by decide) (singleAccess (.inr (.inr (request_cell e).read)))) ?_
  refine Scoped.cons (e.geometry.observed (d := 82) (w := 2) (by rw [size];decide) (by decide) (singleAccess (.inr e.geometry.locator.1))) ?_
  refine Scoped.cons (e.geometry.observed (d := 84) (w := 4) (by rw [size];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem stage_ids {m : Bytes} (e : Loaded load a) (c : Control a m s)
    (pc : s.regs.get? .PC = some (address (buffers a).entry 78))
    (result : wordAt (bytes a s) (a.b.request .linuxRV) = a.x.offset) :
    ∃ t, Runs a (idsLog a.b) s t ∧ Control a m t ∧
      wordAt (bytes a t) (a.b.locator .linuxRV) = a.x.offset ∧
      t.regs.get? .PC = some (address (buffers a).entry 86) ∧ HasWord t 10 (a.b.state) ∧
      HasWord t 11 (a.b.locator .linuxRV) := by
  have p32 := c.atPC e (off := 78) pc
  have r32 := one_add e p32 (by decide) (lhs := 0) (rhs := 18) (dst := 10)
    (.inl rfl) (.inr (validReg _ (by decide))) (validReg _ (by decide)) (by simp [xreg,duringCall,StreamNew.RISCV64.volatileReg,ScratchRegister]) 0#64 _ rfl c.state rfl
  dsimp only at r32
  rw [BitVec.zero_add] at r32
  let u33 := regStep load.actualEntry 78 s 10 a.b.state
  have p33 : At (a := a) load u33 80 := r32.2
  have state : HasWord u33 10 a.b.state := word_set (validReg _ (by decide)) _
  have sp : HasWord u33 2 (frameBase a.b) := c.sp.regKeep (by decide)
  have cell := request_cell e
  rw [request_addr a.b] at result
  have r33 := one_load8 e p33 (by decide) (src := 2) (dst := 11)
    (.inr (validReg _ (by decide))) (validReg _ (by decide)) _ sp 80 rfl (frameBase a.b + 80) rfl
    ⟨.inr rfl,cell.aligned,.inr (.inr (.inr cell.read))⟩ (.inl (by simp [xreg,duringCall,StreamNew.RISCV64.volatileReg,ScratchRegister]))
  dsimp only at r33
  rw [mappedWord (a := a) (s := u33) cell.fit (show bytes a u33 = bytes a s from rfl),result] at r33
  let u34 := regStep load.actualEntry 80 u33 11 a.x.offset
  have p34 : At (a := a) load u34 82 := r33.2
  have value : HasWord u34 11 a.x.offset := word_set (validReg _ (by decide)) _
  have sp2 : HasWord u34 2 (frameBase a.b) := sp.regKeep (by decide)
  have dst := (temp_position e (d := 112) (by decide) (by decide)).1
  have ok : canWrite a.b (localAt a.b 112) 8 := ⟨.inr rfl,dst.aligned,.inr (.inr dst.write)⟩
  have r34 := one_store8 e p34 (by decide) (base := 2) (src := 11)
    (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide))) _ _ _ sp2 value 112 rfl rfl ok dst.aligned
  let u35 := storeStep load.actualEntry 82 u34 (a.physical (localAt a.b 112)) 8 (a.x.offset.setWidth 64)
  have p35 : At (a := a) load u35 84 := r34.2
  obtain ⟨f,mem⟩ := store_at e (c.frame.mem p34.frame rfl) p35.frame ok (t := u35)
    (w := a.x.offset) (off := 82) rfl
  obtain ⟨view,spill⟩ := temp_store e c (t := u35) (d := 112) (w := a.x.offset)
    (by decide) (by decide) (by decide) mem
  have sp3 : HasWord u35 2 (frameBase a.b) := sp2.storeKeep
  have r35 := one_addi e p35 (by decide) (src := 2) (dst := 11)
    (.inr (validReg _ (by decide))) (validReg _ (by decide)) (by simp [xreg,duringCall,StreamNew.RISCV64.volatileReg,ScratchRegister]) _ sp3 112 rfl
  let u36 := regStep load.actualEntry 84 u35 11 (a.b.locator .linuxRV)
  have p36 : At (a := a) load u36 86 := r35.2
  refine ⟨u36,?_,⟨f.mem p36.frame rfl,view,spill,sp3.regKeep (by decide),
    ((c.state.regKeep (by decide)).regKeep (by decide)).storeKeep.regKeep (by decide),
    ((c.actions.regKeep (by decide)).regKeep (by decide)).storeKeep.regKeep (by decide),
    ((c.event.regKeep (by decide)).regKeep (by decide)).storeKeep.regKeep (by decide)⟩,?_,
    by rw [e.entry];exact p36.pc,(state.regKeep (by decide)).storeKeep.regKeep (by decide),
    word_set (validReg _ (by decide)) _⟩
  · have path := (((r32.1.append r33.1).append r34.1).append r35.1)
    simp only [observe,e.width,List.cons_append,List.nil_append,reg2 sp,reg2 sp2] at path
    rw [idsLog,e.located.entry]
    exact path
  · change wordAt (bytes a u35) (localAt a.b 112) = _
    rw [mem,wordWritten]

end Quic.OnOpenStream.RISCV64
