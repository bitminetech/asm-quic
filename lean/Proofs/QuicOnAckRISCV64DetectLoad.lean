import Proofs.QuicOnAckRISCV64DetectCode

noncomputable section
namespace Quic.OnAck.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load Profile)
open Quic.OnAck.Registered
open Quic.StreamFree.Registered (wordAt written submem subvalid)
open Quic.HeapAlloc.Registered (offset_nat)

set_option maxRecDepth 50000
set_option maxHeartbeats 7000000

variable {l : Load .linuxRV} {a : Invocation} {s : RAMMachine}

open Quic.RISCV64.WordRAM
open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_in)
open Quic.StreamFree.Registered (subvalid subinside submem)
variable {m : Bytes}

variable {slots : List (Nat × Address)} {v : Address}
open Quic.StreamFree.Registered (readsImage)

theorem DetectContext.extend {b : DetectLoss.Machine.RISCV64.Invocation} {t : RAMMachine} (ctx : DetectContext a s b)
    (h : AtDetect a m slots v s) (fr : DetectLoss.Machine.RISCV64.CallFrame b t) : PlatformFrame a t := by
  refine ⟨fun r out => (h.frame.platform.regs r out).trans ?_,
    (fun j mem => (h.frame.ram j mem).trans ?_),h.frame.retains.trans ?_⟩
  · rw [← ctx.initial]
    apply fr.regs
    intro bad
    apply out
    simp only [DetectLoss.Machine.RISCV64.volatileReg,List.mem_cons,List.not_mem_nil,or_false] at bad
    rcases bad with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [platformReg,volatileReg,ScratchRegister]
  · rw [← ctx.initial]
    exact fr.ram _ (by rw [ctx.footprint];exact mem)
  · rw [← ctx.initial]; exact fr.retains

theorem DetectContext.write {b : DetectLoss.Machine.RISCV64.Invocation} (ctx : DetectContext a s b)
    (e : Loaded l a) {v : Address} {n : Nat}
    (ok : DetectLoss.Machine.RISCV64.canWrite (DetectLoss.Machine.RISCV64.buffers b) v n) : canWrite a.b v n := by
  rw [ctx.storage] at ok
  exact ⟨ok.1.imp_right Or.inr,ok.2.1,detectWrite e.geometry ok.2.2⟩

theorem AtDetect.loaded (h : AtDetect a m slots v s) (e : Loaded l a)
    (code : DetectImage a)
    {b : DetectLoss.Machine.RISCV64.Invocation} (ctx : DetectContext a s b) :
    DetectLoss.Machine.RISCV64.Loaded (a.calls (Call.detect.index .linuxRV)) b := by
  have g := e.geometry
  have geo := detectGeometry g code.installed
  have dest := Call.detect.target e.located
  have ret : resume a.b .detect = DetectLoss.Registered.continuation (a.calls (Call.detect.index .linuxRV)) := resume_eq e .detect
  have align := g.nested_aligned
  refine ⟨ctx.caller,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · rw [ctx.initial,← dest];exact h.pc
  · rw [ctx.initial,← ret];exact h.link
  · rw [ctx.initial]
    intro r hr
    simp only [List.mem_cons] at hr
    rcases hr with rfl|rfl|rfl|rfl|rfl|hr
    · rw [show s.regs.get? .x2 = some (childSP .linuxRV a.b) from h.sp];rfl
    · exact h.frame.present _ (by decide) (e.registers _ (by decide))
    · exact h.frame.present _ (by decide) (e.registers _ (by decide))
    · rw [show s.regs.get? .x10 = some a.b.arena from h.stateArg];rfl
    · rw [show s.regs.get? .x11 = some (detectArg .linuxRV a.b) from h.arg];rfl
    · simp only [List.not_mem_nil,or_false] at hr
      rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
        exact h.frame.present _ (by decide) (e.registers _ (by decide))
  · rw [ctx.storage,ctx.physical,ctx.initial];exact h.incoming e
  · rw [ctx.storage];exact geo
  · rw [ctx.storage];exact align
  · rw [← dest];exact code.aligned
  · change Sail.BitVec.access (DetectLoss.Registered.continuation (a.calls (Call.detect.index .linuxRV))) 0 = 0#1
    rw [← ret,resume,e.located.entry]
    exact address_aligned e _ (by decide)
  · rw [ctx.initial,ctx.physical];exact h.image e code
  · rw [ctx.storage,ctx.footprint,ctx.physical];exact code.protectedCode
  · exact fun u f => (e.live _ (ctx.extend h f)).2.2.2
  · exact fun u f => e.translation _ (ctx.extend h f).regs
  · intro u f
    unfold DetectLoss.Machine.RISCV64.mapping
    rw [ctx.physical]
    exact code.fetch u (ctx.extend h f)
  · rw [ctx.physical]
    exact fun v q n ok => e.writeInjective v q n (ctx.write e ok)
  · rw [ctx.physical]
    exact fun v n ok => e.writeLinear v n (ctx.write e ok)
  · rw [ctx.physical,ctx.footprint]
    exact fun v n ok => e.writesApart v n (ctx.write e ok)
  · intro u f v n ok
    unfold DetectLoss.Machine.RISCV64.mapping
    rw [ctx.physical]
    rw [ctx.storage] at ok
    have access := e.reads u (ctx.extend h f) v n ⟨ok.1,ok.2.1,detectRead g ok.2.2⟩
    rcases ok.1 with rfl|rfl|rfl|rfl <;> exact access
  · rw [ctx.physical]
    exact fun u f v n ok => e.stores u (ctx.extend h f) v n (ctx.write e ok)

end Quic.OnAck.RISCV64
