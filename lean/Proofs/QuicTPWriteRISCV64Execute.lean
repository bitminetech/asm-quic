import Proofs.QuicTPWriteRISCV64Certificate
import Proofs.QuicTPWriteServed
import Proofs.QuicTPWriteCodec

noncomputable section
namespace Quic.TPWrite.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Baseline (Region)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load)
open Quic.TPWrite.Registered
open Quic.TPInt.RISCV64.RegisteredTarget (body width writer)
open EthLib.Networking.Quic (Varint)

set_option maxHeartbeats 3000000
set_option maxRecDepth 20000

variable {l : Load .linuxRV} {a : Invocation} {s t : RAMMachine}
    {k : Fin 6} {key v : Varint}

open Quic.TPInt.RISCV64
open Quic.TPInt.RISCV64.RegisteredTarget (Call model inputs total publicTrace)
variable {c : Call} {log : CallLog}

theorem Certificate.contents (d : Certificate a k s key v c) :
    let i := inputs c
    i.id.toNat = key.val ∧ i.value.toNat = v.val ∧ i.cap.toNat = 17 := by
  have := key.isLt
  have := v.isLt
  simp only [inputs,d.input,setupData,BitVec.toNat_ofNat]
  have cap : (17 : Address).toNat = 17 := rfl
  omega

theorem Certificate.route (d : Certificate a k s key v c) (h : Prepared a k key v s)
    (w : TPInt.Registered.Witness model c t log) :
    Route engine .linuxRV a.b (children a) [.nested .integer log] s t := by
  have run : Returned c.load.base c.plan c.s t := w.first
  rw [d.initial,d.base] at run
  have actual : runs a s t := ⟨c.plan,d.schedule,run⟩
  exact .call .integer h.pc actual
    ⟨k,c,d.initial,d.base,d.slide,d.site,d.target,d.phys,d.lease,w⟩
    (fun _ alt => actual.unique alt)

structure Reports (a : Invocation) (k : Fin 6) (key v : Varint) (log : CallLog) : Prop where
  witness : ∃ (c : Call) (s t : RAMMachine), Prepared a k key v s ∧ Certificate a k s key v c ∧
    TPInt.Registered.Witness model c t log

theorem Reports.limit (r : Reports a k key v log) : charge log ≤ 640 := by
  obtain ⟨_,_,_,_,_,w⟩ := r.witness
  exact w.bound

theorem Reports.unique {b : Invocation} {other : CallLog}
    (r : Reports a k key v log) (u : Reports b k key v other)
    (same : a.b = b.b) (resume : continuation (a.calls k) = continuation (b.calls k)) :
    log = other := by
  obtain ⟨c,s,t,_,d,w⟩ := r.witness
  obtain ⟨f,i,j,_,y,o⟩ := u.witness
  apply publicTrace c f _ t j log other w o
  change c.load.base = f.load.base ∧ PublicEquivalent c.plan f.plan
  refine ⟨by rw [d.base,y.base,same],?_⟩
  constructor
  · rw [d.stack,y.stack,same]
  · rw [c.target,f.target,d.target,y.target,resume]
  · rw [d.id,y.id,same]
  · rw [d.input,y.input,same]
  · rw [d.cap,y.cap,same]
  all_goals rw [d.input,y.input,same]

theorem Prepared.execute (h : Prepared a k key v s) (e : Loaded l a) (z : Environment a) :
    ∃ (t : RAMMachine) (log : CallLog) (c : Call),
      Certificate a k s key v c ∧ TPInt.Registered.Witness model c t log ∧
      Reports a k key v log ∧ Route engine .linuxRV a.b (children a) [.nested .integer log] s t := by
  obtain ⟨c,d⟩ := h.call e z
  obtain ⟨t,log,w⟩ := total c
  exact ⟨t,log,c,d,w,⟨c,s,t,h,d,w⟩,d.route h w⟩

end Quic.TPWrite.RISCV64
