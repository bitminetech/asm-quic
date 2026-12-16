import Proofs.QuicStreamLostRISCV64Extra
noncomputable section
namespace Quic.StreamLoss.RVBody
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Registered
open Quic.Baseline (Region)
open Quic.SetLossTimer.RFC9002 (Prefix First)

set_option maxHeartbeats 5000000
set_option maxRecDepth 35000

variable {c : Call} {s t u : RAMMachine}

open Quic.HeapFree.RISCV64 (mappedRead mappedBytesView reg)
open Quic.HeapAlloc.Registered (inside)
open Quic.HeapAlloc (Heap Bytes readLE)

open Quic.CrxTouches.Registered (Obs)

theorem childEqual : Quic.Baseline.Equal (RangesAdd.Registered.requirements (RangesAdd.RISCV64.registered)) := RangesAdd.RISCV64.linux_equal

theorem Launched.returned {es : List Obs} (h : Launched c s)
    (r : ChildResult c.g.d (RangesAdd.RISCV64.registered) (child c s) es t) : Reached c t es := by
  have view : View c c.g.d.output 13 t :=
    r.restore (childEqual) h.layout h.args h.ready.view
  have pc : t.regs.get? .PC = some (RangesAdd.RISCV64.continuation c.g.d.childLoad) := r.abi.1
  rw [RangesAdd.RISCV64.continuation,c.g.d.childPC] at pc
  have resume : c.g.d.b.callPC .linuxRV + 4 = Offset c.g.d.b.entry 104 := (destination c).2
  rw [resume] at pc
  have mem : ResidentFrame (protectedBytes c.g) s t := r.abi.2
  have sp := (mem.1 .x2 (by simp [ScratchRegister])).symm.trans h.ready.sp
  exact ⟨⟨⟨view,h.still mem,h.ready.frame.extend mem,sp⟩,pc⟩,rawZero (s := s) r,r.nested,r.bound⟩

theorem insertBlock : InsertBlock := by
  intro c u hu clipped yes
  obtain ⟨s,h,path⟩ := launch hu clipped
  obtain ⟨es,t,r⟩ := c.g.d.invoke (f := (RangesAdd.RISCV64.registered)) (a := (child c s))
    (childEqual) childLength h.layout h.admitted
    (h.ready.view.prepared h.args yes) h.ready.view.bytes
  have seen := r.fetches h.layout childLength (kinds (s := s) (t := t)
    (l := c.g.d.childLoad) r.run)
  obtain ⟨v,run,done,abi,_⟩ := RangesAdd.RISCV64.registered_tracked _ _ r.entered
  have eq := (RangesAdd.Registered.complete_unique
    (step := RangesAdd.RISCV64.registered.step c.g.d.childLoad (child c s))
    (done := RangesAdd.RISCV64.registered.complete c.g.d.childLoad (child c s))
    RangesAdd.RISCV64.transition_deterministic (fun _ h _ _ => RangesAdd.RISCV64.transition_terminal h)
    run done r.run r.done).2
  subst v
  exact ⟨t,es,h.returned r,path.append
    ⟨.add (a := (child c s)) r.entered h.layout r.run seen r.done,abi.2.2⟩⟩

theorem total : Total model := bodyTotal (compose (insertBlock))

theorem present_after {es} (w : Witness model c t es) :
    HeapFree.RISCV64.PresentAfter c.g.s t := by
  obtain ⟨u,_,kept,valid⟩ := bodyTracked (compose insertBlock) c
  have eq : u = t := First.unique valid.first w.first
  exact eq ▸ kept

theorem linux_equal : LinuxExpected :=
  Total.equal (total) (childEqual)

end Quic.StreamLoss.RVBody
