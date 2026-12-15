import Proofs.QuicLookupRISCV64First
import Proofs.QuicLookupChild

noncomputable section
namespace Quic.Lookup.RVBody
open LeanRV64D LeanRV64D.Functions Quic.RISCV64.LinuxRAM
open Quic.Slot (TableKind)
open Quic.Slot.Registered (Obs Agrees Entered)
set_option maxRecDepth 16000
set_option maxHeartbeats 1500000

variable {k : TableKind} {c : Call k} {s t : RAMMachine}

structure Admitted (c : Call k) (s : RAMMachine) : Prop where
  ready : Slot.RISCV64.Ready c.g.d.ch k (invocation c.g s)
  ptr : Slot.RISCV64.ptrs (invocation c.g s) = c.g.d.b.ptrs .linuxRV k
  agrees : Agrees c.g.d.v (Slot.RISCV64.values (invocation c.g s))

structure Ran (c : Call k) (s t : RAMMachine) (es : List Obs) : Prop where
  path : Route c s es t
  nested : Nested Slot.RISCV64.registered c.g.d es
  small : es.length ≤ 19
  effects : Slot.RISCV64.ReturnEffects (invocation c.g s) t
  bytes : Slot.RISCV64.ByteEffects (invocation c.g s) t

theorem invoke (h : Admitted c s) : ∃ t es, Ran c s t es := by
  have entry : Entered Slot.RISCV64.registered c.g.d.ch k c.g.d.b.size (invocation c.g s) :=
    enter (d := c.g.d) Slot.RISCV64.registered (s := (invocation c.g s)) h.ready h.ptr h.agrees
  have checked := Slot.RISCV64.equal
  have term : Slot.Registered.Terminates Slot.RISCV64.registered := checked.terminationAndBounds
  obtain ⟨es,t,r⟩ := term.1 _ _ _ _ entry
  obtain ⟨size,fit⟩ := childBounds (d := c.g.d) Slot.RISCV64.registered checked entry r
  have ret : Slot.Registered.PureReturn Slot.RISCV64.registered := checked.callingConvention.2.1
  obtain ⟨post,bytes⟩ := ret _ _ _ _ _ _ entry r
  have run : Route c s es t := .slot entry h.agrees r post fit
  refine ⟨t,es,run,⟨(invocation c.g s),t,entry,h.ptr,h.agrees,r⟩,size,post,bytes⟩

end Quic.Lookup.RVBody
