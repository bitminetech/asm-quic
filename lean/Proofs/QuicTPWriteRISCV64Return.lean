import Proofs.QuicTPWriteRISCV64ReturnedBytes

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

open Quic.TPInt.RISCV64.RegisteredTarget (Call model)

structure Back (a : Invocation) (k : Fin 6) (key v : Varint) (s t : RAMMachine) : Prop where
  framed : CallFrame a t
  result : Served .linuxRV a.b (bytes a s) (bytes a t) key v
  pc : t.regs.get? .PC = some (continuation (a.calls k))
  sp : t.regs.get? .x2 = some (a.b.childSP .linuxRV)
  zero : t.regs.get? .x10 = some 0
  kept : Preserves s t

theorem Prepared.back (h : Prepared a k key v s) (e : Loaded l a) (z : Environment a)
    {c : Call} {log : CallLog} (d : Certificate a k s key v c)
    (w : TPInt.Registered.Witness model c t log) : Back a k key v s t := by
  obtain ⟨zero,result⟩ := d.served e w
  obtain ⟨pc,sp,keep⟩ := w.abi
  rw [c.target,d.target] at pc
  rw [d.stack] at sp
  rw [d.initial] at keep
  exact ⟨h.framed.back (d.platform e z w) keep,result,pc,sp,zero,keep⟩

theorem Prepared.invoke (h : Prepared a k key v s) (e : Loaded l a) (z : Environment a) :
    ∃ t log, Route engine .linuxRV a.b (children a) [.nested .integer log] s t ∧
      Reports a k key v log ∧ Back a k key v s t := by
  obtain ⟨u,log,c,d,w,r,route⟩ := h.execute e z
  exact ⟨u,log,route,r,h.back e z d w⟩

end Quic.TPWrite.RISCV64
