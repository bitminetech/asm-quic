import Proofs.QuicStreamFreeRISCV64Pop
import Proofs.QuicStreamFreeClear
import Expected.QuicStreamFreeRISCV64
import Proofs.QuicHeapFreeRISCV64
import Proofs.RISCV64Resident
import Proofs.QuicStreamFreeRISCV64Fetch

noncomputable section
namespace Quic.StreamFree.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes Heap Block Write readLE)
open Quic.HeapFree.Registered (Event inside returnPC)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.StreamFree.Registered

set_option maxRecDepth 25000
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

variable {a : Invocation} {load : Load .linuxRV} {s : RAMMachine}
variable {m : Bytes}

theorem clear_used (e : Loaded load a) (c : Control a m s) (pc : s.regs.get? .PC = some (position (buffers a) .unlinked)) :
    ∃ t, Runs a ((epilogue (buffers a) a.input.layout).take 2) s t ∧
      Control a ((clear a.input.layout).apply m) t ∧ t.regs.get? .PC = some (address (buffers a).entry 208) ∧ HasWord t 10 0 := by
  have fit : a.input.layout.stream + 4 + 4 ≤ (buffers a).extent := by
    have := a.input.room.stream
    change a.input.layout.stream + 352 ≤ (buffers a).extent at this
    omega
  have ok := e.geometry.state fit (by decide)
  have bound : (ptr (buffers a) (a.input.layout.stream + 4)).toNat + 4 ≤ 2^64 :=
    subvalid e.geometry.stateValid ok
  have align : (ptr (buffers a) (a.input.layout.stream + 4)).toNat % 4 = 0 := by
    rw [e.geometry.address fit (by decide)]
    have := (Layout_align a.input.layout).1
    have := e.geometry.aligned.1
    omega
  let v := ptr (buffers a) (a.input.layout.stream + 4)
  have scope : canWrite (buffers a) v 4 := ⟨.inl rfl,align,.inl ok⟩
  have site : At (a := a) load s 202 := c.atPC e pc
  let u := storeStep load.actualEntry 202 s (a.physical v) 4 0
  have run := one_store4 e site (by decide) (base := 18) (src := 0)
    (.inr (validReg _ (by decide))) (.inl rfl) _ 0 v c.stream (by rfl) 4 rfl
    (ptr_add _ _ 4) scope align
  have next : At (a := a) load u 206 := run.2
  have store : bytes a u = cleared (bytes a s) v :=
    store_bytes (s := stage load.actualEntry 202 s) e bound scope 0
  have change := cleared_view e.geometry c.view fit store
  have f : Framed a u := ⟨next.frame,fun x h => (change.outside x h.1).trans (c.frame.2 x h)⟩
  have second := one_addi e next (by decide) (src := 0) (dst := 10)
    (.inl rfl) (validReg _ (by decide)) (by simp [xreg,duringCall,volatileReg,ScratchRegister])
    0 (by rfl) 0 rfl
  let t := regStep load.actualEntry 206 u 10 0
  have endPC : At (a := a) load t 208 := second.2
  have log : (epilogue (buffers a) a.input.layout).take 2 =
      [observe (address load.actualEntry 202) 202 s,observe (address load.actualEntry 206) 206 u] := by
    simp only [epilogue,observe,e.width,reg18 c.stream,e.entry]
    rfl
  rw [log]
  refine ⟨t,run.1.append second.1,⟨f.mem endPC.frame rfl,change.view,
    c.spill.keep (fun i hi => change.word e.geometry (spill_scope e i hi)),
    c.sp.storeKeep.regKeep (by decide),c.state.storeKeep.regKeep (by decide),
    c.stream.storeKeep.regKeep (by decide),c.conn.storeKeep.regKeep (by decide)⟩,
    ?_,word_set (validReg _ (by decide)) _⟩
  rw [e.entry]
  exact endPC.pc

end Quic.StreamFree.RISCV64
