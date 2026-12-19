import Expected.QuicTPWriteRISCV64Environment
import Proofs.QuicTPWriteTicket
import Proofs.QuicTPWriteRISCV64Bytes
import Proofs.QuicTPWriteRISCV64Schedule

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

theorem Loaded.bound (e : Loaded l a) : Bound l a.calls a.b :=
  ⟨e.located.entry,e.incoming.1,e.link,e.located⟩

theorem Loaded.own (e : Loaded l a) : Bound a.caller a.calls a.b := e.caller.symm ▸ e.bound

structure Prepared (a : Invocation) (k : Fin 6) (key v : Varint) (s : RAMMachine) : Prop where
  framed : CallFrame a s
  pc : s.regs.get? .PC = some (a.b.child .integer)
  sp : s.regs.get? .x2 = some (a.b.childSP .linuxRV)
  arg : s.regs.get? .x10 = some (field .linuxRV a.b 0)
  value : s.regs.get? .x11 = some (field .linuxRV a.b 8)
  cap : s.regs.get? .x12 = some (field .linuxRV a.b 16)
  out : s.regs.get? .x13 = some (field .linuxRV a.b 32)
  idWord : arguments a s (field .linuxRV a.b 0) = BitVec.ofNat 64 key.val
  valueWord : arguments a s (field .linuxRV a.b 8) = BitVec.ofNat 64 v.val
  available : arguments a s (field .linuxRV a.b 16) = 17
  link : s.regs.get? .x1 = some (continuation (a.calls k))
  saved : ∀ i : Fin 13, (s.regs.get? (TPInt.RISCV64.restoreRegister i)).isSome

theorem Loaded.away (e : Loaded l a) (k : Fin 6) :
    TPInt.RISCV64.Away (a.b.child .integer) (continuation (a.calls k)) := by
  have link := e.link k
  have dest := e.located.child k
  rw [show (callSite .linuxRV k).kind = .integer by cases (callSite .linuxRV k).kind; rfl,
    (a.calls k).entryIdentity,link.1] at dest
  have fact : ∀ k : Fin 6, TPInt.RISCV64.Away (callSite .linuxRV k).entry
      ((callSite .linuxRV k).edge.site + BitVec.ofNat 64 4) := by
    unfold TPInt.RISCV64.Away TPInt.RISCV64.callTarget
    decide +kernel
  rw [dest,continuation,(a.calls k).callIdentity,link.2.1]
  have aux (x y z u : Address) : x + u + y - (z+u) = x + y - z := by
    rw [BitVec.add_assoc x u y,BitVec.add_comm u y,← BitVec.add_assoc,BitVec.add_comm z u,
      ← BitVec.sub_sub,BitVec.add_sub_cancel]
  have shifted (x y z u w : Address) : x + u + y - (z+u-w) = x + y - (z-w) := by
    have swap : z+u-w = z-w+u := by
      rw [BitVec.sub_eq_add_neg,BitVec.sub_eq_add_neg,BitVec.add_assoc,BitVec.add_comm u,
        BitVec.add_assoc]
    rw [swap,aux]
  unfold TPInt.RISCV64.Away TPInt.RISCV64.callTarget
  simp only [show ((1 : Fin 4) = 0) = False from by decide,if_true,if_false,aux,shifted]
  exact fact k


theorem Prepared.ticketFor (h : Prepared a k key v s) (e : Loaded l a) (z : Environment a) :
    ∃ c : TPInt.Registered.Load .linuxRV,
      Ticket a.caller a.calls a.b k body width writer (mappedRead a.physical s) (exec a) c := by
  obtain ⟨c,u⟩ := ticket e.geometry e.own z.slide k z.mapped
    (read := mappedRead a.physical a.initial) (fun _ _ => rfl) rfl
  refine ⟨c,u.base,u.slide,u.site,u.target,u.rights,?_⟩
  intro pair member
  obtain ⟨valid,text⟩ := u.text pair member
  refine ⟨valid,?_⟩
  intro i hi
  obtain ⟨encoded,ex⟩ := text i hi
  refine ⟨?_,ex⟩
  unfold mappedRead at encoded ⊢
  rw [← h.framed.ram _ (z.code _ ex).1]
  exact encoded

theorem CallFrame.backed (f : CallFrame a s) (z : Environment a) {v : Address} (hv : exec a v) :
    (s.mem[(a.physical v).toNat]?).isSome = true := by
  rw [← f.ram _ (z.code _ hv).1]
  exact (z.code _ hv).2

end Quic.TPWrite.RISCV64
