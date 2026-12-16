import Proofs.QuicRefAckedRISCV64Complete
import Proofs.QuicRefAckedGeometry

noncomputable section
namespace Quic.RefAcked.RISCV64


open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant)
open Quic.Put24.Contract (Load)
open Quic.RefAcked.Registered

open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.HeapFree.RISCV64 (patch)
set_option maxRecDepth 30000
set_option maxHeartbeats 750000
set_option linter.unusedSimpArgs false

variable {a : Invocation} {l : Load .linuxRV} {s t : RAMMachine} {p : Buffers}



open Quic.StreamAcked.Registered (Path Forced)
variable {z : Deployment l a} {u : RAMMachine}

theorem certified : Accounted registered := by
  intro l a z t e run
  obtain ⟨log,done⟩ := arbitrary e run
  have ready : Ready l a z := e
  exact ⟨ready.loaded.geometry,log,done.path,done.limit⟩

theorem protected_mem : Protected registered := by
  intro l a z t e run v away
  obtain ⟨log,done⟩ := arbitrary e run
  have no : ¬ mutable .linuxRV (buffers a) v := fun w => w.elim away.1 away.2
  exact done.abi.writes v no

theorem request_preserved : Preserved registered := by
  intro l a z t e run i fit
  have h : Ready l a z := e
  let p := buffers a
  have g := h.loaded.geometry
  let v := p.request + BitVec.ofNat 64 i
  have eq : v.toNat = p.request.toNat + i :=
    offset_nat g.inputValid (show i+1 ≤ 8 from fit) (by decide : 0 < 1)
  have atInput : p.input.Contains v := by
    change p.request.toNat ≤ v.toNat ∧ v.toNat < p.request.toNat + 8
    omega
  have no := g.protect_input atInput
  have same := protected_mem l a z t e run v
    ⟨fun hit => no (.inl hit),fun hit => no (.inr hit)⟩
  rw [eq] at same
  exact same

private theorem matchingTrace {k k' : Public} {i j : History}
    (x : TraceEvidence k i) (y : TraceEvidence k' j) (e : k = k') : i = j := by
  cases e
  exact x.visible.unique y.visible

theorem observe_same {α : Type} (cost : History → α) :
    Observation registered cost := by
  intro l a z t l' b z' u e x e' y same
  obtain ⟨i,left⟩ := arbitrary e x
  obtain ⟨j,right⟩ := arbitrary e' y
  exact ⟨i,j,left.path,right.path,congrArg cost (matchingTrace left.trace right.trace same)⟩

theorem implements : Equal (Registered.requirements registered) := by
  let m := registered
  have ref : Results m := by
    intro l a z t e run
    obtain ⟨_,done⟩ := arbitrary e run
    exact done.result
  have status : Every m (fun _ _ _ t => m.status t = some RefAcked.status) := by
    intro l a z t e run
    obtain ⟨_,done⟩ := arbitrary e run
    exact done.abi.zero
  have rollback : Rollback m := fun l a z t e run fail => False.elim (fail (status l a z t e run))
  have progress : Progress m := by
    intro l a z e
    have e : Ready l a z := e
    obtain ⟨_,t,done⟩ := total e
    exact ⟨t,done.path.raw e.loaded done.abi,fun _ => done.path.unique e.loaded done.abi⟩
  have abi : Every m (fun _ a _ t => m.abi a t) := by
    intro l a z t e run
    obtain ⟨_,done⟩ := arbitrary e run
    have ret := done.abi
    exact ⟨ret.pc,ret.regs,ret.footprint,ret.retains⟩
  have calls : m.callees := ⟨RefStream.RISCV64.linux_equal,StreamResetAcked.RISCV64.linux_equal,
    StreamAcked.RISCV64.implements⟩
  have acc := certified
  have protect := protected_mem
  have trace := observe_same id
  have timing := @observe_same Nat
  have footprint := And.intro protect acc
  have execution := And.intro progress acc
  have disclosure := And.intro ref (And.intro protect trace)
  exact ⟨status,ref,ref,⟨request_preserved,ref⟩,rollback,ref,footprint,⟨ref,protect⟩,
    ⟨execution,acc⟩,acc,acc,ref,acc,⟨calls,acc⟩,⟨Quic.Put24.Contract.direct_target_after_slide _,abi⟩,
    ⟨footprint,acc⟩,acc,execution,⟨execution,acc⟩,disclosure,trace,trace,timing,disclosure,timing,
    acc,⟨rollback,acc⟩,acc,acc⟩

theorem linux_equal : LinuxExpected := implements

end Quic.RefAcked.RISCV64
