import Proofs.QuicOnEERISCV64ReaderRuns

noncomputable section
namespace Quic.OnEE.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.OnEE.Registered
open Quic.StreamFree.Registered (wordAt written submem subvalid)
open Quic.HeapAlloc.Registered (offset_nat)

set_option maxRecDepth 50000
set_option maxHeartbeats 7000000

variable {l : Load .linuxRV} {a : Invocation} {s : RAMMachine}

open Quic.TPRead (Wire)
variable {r : ReaderPlan .linuxRV} {lo : Address} {xs : Wire} {t : RAMMachine}
  {log : ReaderLog} {n : Nat}

def resumeLog (b : Buffers) : List Event :=
  [⟨b.entry+338,fetchWidth (address b.entry 338) 338,[]⟩]

theorem resumeScope (e : Loaded l a) : Scoped .linuxRV a.b (resumeLog a.b) := by
  have fw : 0 < fetchWidth (address a.b.entry 338) 338 ∧ fetchWidth (address a.b.entry 338) 338 ≤ 4 := by
    unfold fetchWidth
    split <;> decide
  exact Scoped.cons (e.geometry.observed (d := 338)
    (by change 338 + _ ≤ 388;omega) fw.1 noAccess) .empty

theorem resumeReader (e : Loaded l a) (h : Calling a r s lo xs) (done : ReadDone a r s lo xs log n t) :
    ∃ u, Route engine .linuxRV a.b (children a r) ((resumeLog a.b).map Observation.step) t u ∧
      Ready (origin := t) l a u ∧ HasWord u 10 (BitVec.ofNat 64 n) ∧
      bytes a u = bytes a t := by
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
  have back : At (origin := t) (a := a) l t 338 := by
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
  have status : HasWord t 10 (BitVec.ofNat 64 n) := done.returned
  obtain ⟨jump,finish⟩ := one_jal e back (dest := 356) (by decide +kernel)
    (inst338 t (e.controls _ back.frame).2.1) 18 rfl
    (by unfold address;rw [BitVec.add_assoc];rfl) (by decide)
  have path := jump.path
  rw [show [observe (address l.actualEntry 338) 338 t] = resumeLog a.b by
    rw [← e.located.entry];rfl] at path
  exact ⟨_,.block path (resumeScope e),⟨finish,sp.jump,bank⟩,status.jump,rfl⟩

end Quic.OnEE.RISCV64
