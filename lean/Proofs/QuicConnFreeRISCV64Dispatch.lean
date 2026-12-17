import Proofs.QuicConnFreeRISCV64Successor
import Expected.QuicConnFreeRISCV64Complete
import Proofs.QuicHeapFreeRISCV64
import Proofs.RISCV64Resident
import Proofs.QuicConnFreeRISCV64Fetch

noncomputable section
namespace Quic.ConnFree.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes Heap Block Write readLE)
open Quic.HeapFree.Registered (Event inside returnPC)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.ConnFree.Registered

set_option maxRecDepth 25000
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

variable {a : Invocation} {load : Load .linuxRV} {s t : RAMMachine}
variable {m : Bytes} {off i : Nat}
open Quic.StreamFree (shape)
open Quic.HeapAlloc (Heap)

variable {j : Nat}

theorem dispatch (e : Loaded load a) (h : ReadNext a m s i j)
    (valid : i < a.input.layout.streams) :
    ∃ t, Runs a ((streamCall (buffers a) a.input.layout i).drop 3) s t ∧
      ChildStart a m t ∧ HasWord t 18 (BitVec.ofNat 64 j) ∧
      LoopRegs a t ∧ readLE (bytes a t) (outputCell (buffers a)).toNat 8 = a.input.layout.base.slot i := by
  have c := h.control
  have decode {b : Bytes} (word : wordAt b (outputCell (buffers a)) =
      BitVec.ofNat 64 (a.input.layout.base.slot i)) :
      readLE b (outputCell (buffers a)).toNat 8 = a.input.layout.base.slot i := by
    have small : readLE b (outputCell (buffers a)).toNat 8 < 2^64 :=
      Quic.StreamDropRx.readLE_bound _ _ _
    have seen := congrArg BitVec.toNat word
    unfold wordAt at seen
    rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt small] at seen
    exact seen.trans ((a.input.arena e.geometry).slot_word valid)
  have p0 := c.atPC e (off := 206) h.pc
  have r0 := one_addi e p0 (by decide) (src := 2) (dst := 11)
    (.inr (validReg _ (by decide))) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ c.sp 120 rfl
  let u1 := regStep load.actualEntry 206 s 11 (outputCell (buffers a))
  have p1 : At (a := a) load u1 208 := r0.2
  have state : HasWord u1 25 (buffers a).state := c.state.regKeep (by decide)
  have r1 := one_add e p1 (by decide) (lhs := 0) (rhs := 25) (dst := 10)
    (.inl rfl) (.inr (validReg _ (by decide))) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) 0#64 _ (by rfl) state rfl
  dsimp only at r1
  rw [BitVec.zero_add] at r1
  let u2 := regStep load.actualEntry 208 u1 10 (buffers a).state
  have p2 : At (a := a) load u2 210 := r1.2
  have arg0 : HasWord u2 10 (buffers a).state := word_set (validReg _ (by decide)) _
  have arg1 : HasWord u1 11 (outputCell (buffers a)) := word_set (validReg _ (by decide)) _
  obtain ⟨r2,pc,frame,link⟩ := one_call e p2 (by decide) rfl 6366 rfl _ (stream_target e) e.streamAligned
  let t := callStep load.actualEntry 210 (buffers a).streamEntry u2
  have held : Held a m t := ⟨c.frame.mem frame rfl,c.view,c.spill,
    (state.regKeep (by decide)).callKeep (by decide),
    ((c.conn.regKeep (by decide)).regKeep (by decide)).callKeep (by decide)⟩
  have ring : HasWord s 20 (BitVec.ofNat 64 a.input.fields.ring) := h.kept.2
  have next : HasWord t 18 (BitVec.ofNat 64 j) :=
    ((h.link.regKeep (by decide)).regKeep (by decide)).callKeep (by decide)
  have saved : LoopRegs a t :=
    ⟨((h.kept.1.regKeep (by decide)).regKeep (by decide)).callKeep (by decide),
     ((ring.regKeep (by decide)).regKeep (by decide)).callKeep (by decide)⟩
  have sp : HasWord t 2 (frameBase (buffers a)) :=
    ((c.sp.regKeep (by decide)).regKeep (by decide)).callKeep (by decide)
  have ret : t.regs.get? .x1 = some (streamArgs (buffers a)).ret := by
    change t.regs.get? .x1 = some ((buffers a).entry + 214)
    exact link
  have x : HasWord t 10 (buffers a).state := arg0.callKeep (by decide)
  have y : HasWord t 11 (outputCell (buffers a)) :=
    (arg1.regKeep (by decide)).callKeep (by decide)
  refine ⟨t,?_,⟨held,pc,x,y,sp,ret,?_⟩,next,saved,decode h.offset⟩
  · have run := (r0.1.append r1.1).append r2
    simp only [observe,e.width,List.cons_append,List.nil_append] at run
    unfold streamCall; rw [e.entry]; exact run
  · intro r hr
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
    rcases hr with rfl|rfl|rfl
    · exact Option.isSome_of_eq_some next
    · exact Option.isSome_of_eq_some saved.1
    · exact Option.isSome_of_eq_some saved.2

end Quic.ConnFree.RISCV64
