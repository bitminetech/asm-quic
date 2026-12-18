import Proofs.QuicOnStreamWriteRISCV64Publish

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

def extendLog (p : Buffers) (x : Input) : List Event :=
  [⟨p.entry + 166, 2, []⟩,
   ⟨p.entry + 168, 4, [(.write,tailPtr p x,8)]⟩,
   ⟨p.entry + 172, 4, []⟩]

theorem extend_scope (e : Loaded load a) (q : QueueFields a.b a.x) (more : a.x.tail ≠ 0) :
    Scoped .linuxRV a.b (extendLog a.b a.x) := by
  have hit := (q.last more).1.hit
  have size : (a.b.code .linuxRV).size = 244 := by rfl
  refine Scoped.cons (e.geometry.observed (d := 166) (w := 2) (by rw [size];decide) (by decide) noAccess) ?_
  refine Scoped.cons (e.geometry.observed (d := 168) (w := 4) (by rw [size];decide) (by decide) (singleAccess (.inl hit))) ?_
  refine Scoped.cons (e.geometry.observed (d := 172) (w := 4) (by rw [size];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem extend_tail (e : Loaded load a) (q : QueueFields a.b a.x)
    (c : Control a (copyArena a) s) (live : Active a s) (off : HasWord s 19 (BitVec.ofNat 64 a.x.chunk))
    (pc : s.regs.get? .PC = some (address (buffers a).entry 166)) (tail : HasWord s 5 (BitVec.ofNat 64 a.x.tail)) (more : a.x.tail ≠ 0) :
    ∃ t, Runs a (extendLog a.b a.x) s t ∧ Control a (linkedArena a) t ∧
      t.regs.get? .PC = some (address (buffers a).entry 186) ∧ Active a t ∧ HasWord t 19 (BitVec.ofNat 64 a.x.chunk) := by
  have cell := (q.last more).1
  have p56 := c.atPC e (off := 166) pc
  have r56 := one_add e p56 (by decide) (lhs := 5) (rhs := 9) (dst := 5)
    (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide))) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ _ tail c.state rfl
  let u57 := regStep load.actualEntry 166 s 5 (BitVec.ofNat 64 a.x.tail + a.b.state)
  have p57 : At (a := a) load u57 168 := r56.2
  have v57 : HasWord u57 5 (BitVec.ofNat 64 a.x.tail + a.b.state) := word_set (validReg _ (by decide)) _
  have ptr : HasWord u57 5 (tailPtr a.b a.x) := by
    rw [tailPtr,BitVec.add_comm]
    exact v57
  have val : HasWord u57 19 (BitVec.ofNat 64 a.x.chunk) := off.regKeep (by decide)
  have ok : canWrite a.b (tailPtr a.b a.x) 8 :=
    ⟨.inr (.inr rfl),cell.aligned,.inl cell.hit⟩
  have r57 := one_store8 e p57 (by decide) (base := 5) (src := 19)
    (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide))) _ _ _ ptr val 0 rfl
    (by change tailPtr a.b a.x + 0 = _;bv_omega) ok cell.aligned
  let u58 := storeStep load.actualEntry 168 u57 (a.physical (tailPtr a.b a.x)) 8
    ((BitVec.ofNat 64 a.x.chunk).setWidth 64)
  have p58 : At (a := a) load u58 172 := r57.2
  obtain ⟨f57,m57⟩ := store_at e (c.frame.mem p57.frame rfl) p58.frame ok (t := u58)
    (w := BitVec.ofNat 64 a.x.chunk) (off := 168) rfl
  have r58 := one_jal e p58 (dest := 186) (by decide) 14 rfl (pc_relative _ _ rfl) (by decide)
  let u59 := jumpStep load.actualEntry 172 u58 (address load.actualEntry 186)
  have p59 : At (a := a) load u59 186 := r58.2
  have frame : Framed a u59 := f57.mem p59.frame rfl
  obtain ⟨view,after⟩ := cell.store e.geometry (orig := original a)
    (r := a.x.copied) c.view q.small m57
  have spill := carry_stack e _ c (t := u59) after
  have linked : View a.b (bytes a u59) (linkedArena a) := by
    rw [linkedArena,Input.linked,if_neg more];exact view
  refine ⟨u59,?_,⟨frame,linked,spill,jump_keeps ((c.sp.regKeep (by decide)).storeKeep) (by decide) (by decide),
    jump_keeps ((c.state.regKeep (by decide)).storeKeep) (by decide) (by decide),jump_keeps ((c.event.regKeep (by decide)).storeKeep) (by decide) (by decide)⟩,
    by rw [e.entry];exact p59.pc,⟨jump_keeps ((live.ptr.regKeep (by decide)).storeKeep) (by decide) (by decide),jump_keeps ((live.count.regKeep (by decide)).storeKeep) (by decide) (by decide)⟩,
    jump_keeps val.storeKeep (by decide) (by decide)⟩
  have run := ((r56.1.append r57.1).append r58.1)
  simp only [observe,e.width,List.cons_append,List.nil_append,reg5 ptr] at run
  rw [extendLog,e.entry];exact run

end Quic.OnStreamWrite.RISCV64
