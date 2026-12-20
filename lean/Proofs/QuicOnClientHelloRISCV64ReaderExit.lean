import Proofs.QuicOnClientHelloRISCV64ReaderRuns

noncomputable section
namespace Quic.OnClientHello.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.OnClientHello.Registered
open Quic.StreamFree.Registered (wordAt written submem subvalid)
open Quic.HeapAlloc.Registered (offset_nat)

set_option maxRecDepth 50000
set_option maxHeartbeats 7000000

variable {l : Load .linuxRV} {a : Invocation} {s : RAMMachine}

open Quic.TPRead (Wire)
variable {r : ReaderPlan .linuxRV} {lo : Address} {xs : Wire} {t : RAMMachine}
  {log : ReaderLog} {n : Nat}

structure ReaderBack (l : Load .linuxRV) (a : Invocation) (s : RAMMachine) (off : Nat) (origin : RAMMachine) : Prop where
  pc : At (origin := origin) (a := a) l s off
  sp : HasWord s 2 (a.b.fp .linuxRV)
  bank : Saved .linuxRV a.b (bytes a s) (saved a.initial)

theorem resumeReader {choice : Selection} (e : Loaded l a) (h : Calling a r s lo xs)
    (c : Carried a s choice) (done : ReadDone a r s lo xs log n t) :
    ReaderBack l a t 1396 t ∧ Carried a t choice ∧
      HasWord t 10 (BitVec.ofNat 64 n) := by
  have g := e.geometry
  have kept : ∀ v : Address, TPRead.Registered.untouched .linuxRV (r.buffers a.b lo (endOf lo xs)) v →
      bytes a t v.toNat = bytes a s v.toNat := done.kept
  have bank : Saved .linuxRV a.b (bytes a t) (saved a.initial) := by
    apply h.bank.reader _ g kept
    intro i v mem
    simp only [saved,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at mem
    rcases mem with ⟨rfl,_⟩|⟨rfl,_⟩|⟨rfl,_⟩|⟨rfl,_⟩|⟨rfl,_⟩|⟨rfl,_⟩|⟨rfl,_⟩|⟨rfl,_⟩|⟨rfl,_⟩|⟨rfl,_⟩|⟨rfl,_⟩|⟨rfl,_⟩|⟨rfl,_⟩ <;>
      decide
  obtain ⟨pc,regs,ram,retains⟩ := done.restored
  have back : At (origin := t) (a := a) l t 1396 := by
    refine ⟨?_,fun j hj => (h.frame.regs j hj).trans (regs j (fun hit => hj (.inl hit))),
      fun i hi => (h.frame.ram i hi).trans (ram i hi),
      fun i hi => retains i (h.frame.retains i hi),.refl t⟩
    rw [← e.located.entry]
    exact pc
  have sp : HasWord t 2 (a.b.fp .linuxRV) := by
    change t.regs.get? .x2 = some (a.b.fp .linuxRV)
    rw [← regs .x2 (by simp [TPRead.RISCV64.volatileReg,ScratchRegister])]
    have start := h.admitted.loaded.stack
    change s.regs.get? .x2 = some (a.b.fp .linuxRV - 0) at start
    rw [show a.b.fp .linuxRV - (0 : Address) = a.b.fp .linuxRV by simp] at start
    exact start
  refine ⟨⟨back,sp,bank⟩,⟨?_,?_,?_,?_⟩,done.returned⟩
  · change t.regs.get? .x18 = _
    rw [← regs .x18 (by simp [TPRead.RISCV64.volatileReg,ScratchRegister])]
    exact c.tls
  · change t.regs.get? .x22 = _
    rw [← regs .x22 (by simp [TPRead.RISCV64.volatileReg,ScratchRegister])]
    exact c.key
  · change t.regs.get? .x24 = _
    rw [← regs .x24 (by simp [TPRead.RISCV64.volatileReg,ScratchRegister])]
    exact c.group
  · change t.regs.get? .x23 = _
    rw [← regs .x23 (by simp [TPRead.RISCV64.volatileReg,ScratchRegister])]
    exact c.length

end Quic.OnClientHello.RISCV64
