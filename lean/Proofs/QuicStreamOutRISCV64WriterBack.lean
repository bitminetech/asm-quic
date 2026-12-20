import Proofs.QuicStreamOutStage
import Proofs.QuicStreamOutRISCV64Prefix
import Proofs.QuicStreamOutRISCV64WriterLaunch

noncomputable section
namespace Quic.StreamOut.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load Profile)
open Quic.StreamOut.Registered
open Quic.StreamFree.Registered (wordAt written submem subvalid)
open Quic.HeapAlloc.Registered (offset_nat)

set_option maxRecDepth 50000
set_option maxHeartbeats 7000000

variable {l : Load .linuxRV} {a : Invocation} {s : RAMMachine}

open Quic.RISCV64.WordRAM
open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_in)
open Quic.StreamFree.Registered (subvalid subinside submem)
variable {ring : Load .linuxRV}

variable {q : Quic.StreamOut.State} {c : Control}


open Quic.StreamFree.Registered (wordAt)
variable {m : Bytes} {job : Transfer} {sel : Selector}


variable {layout : WriterMap .linuxRV} {tag : Address} {t : RAMMachine}

/-- On return the report and the packet have already been updated.
    The scheduler still has the old cursor until it consumes the report. -/
structure Dispatched (l : Load .linuxRV) (a : Invocation) (q : Quic.StreamOut.State) (job : Transfer)
    (sel : Selector) (tag : Address) (r : StreamFrame.Result) (t : RAMMachine) : Prop where
  active : Active l a t 928 q.wire.length
  data : DataView .linuxRV a.b (bytes a a.initial) (bytes a t) (afterFrame a.b q job r)
  saved : Installed .linuxRV a.b (bytes a t) (bytes a t)
    (requestWords .linuxRV a.b q job ++ stagedSlots a tag)
  report : r.status = 0 →
    wordAt (bytes a t) (localPtr .linuxRV a.b 64) = BitVec.ofNat 64 r.report.1 ∧
    wordAt (bytes a t) (localPtr .linuxRV a.b 72) = BitVec.ofNat 64 r.report.2
  status : HasWord t 10 (BitVec.ofNat 64 r.status)
  selector : HasWord t 22 sel.word

theorem BeforeWriter.back (e : Loaded l a) (pre : BeforeWriter l a m q job sel tag s)
    (data : DataView .linuxRV a.b (bytes a a.initial) m q) :
    let u := callStep l.actualEntry (callOffset .data) (a.b.child .frame) s
    AtWriter a m q job (stagedSlots a tag) u →
    WriterReturn a layout q job u t →
    Dispatched l a q job sel tag (frameResult a.b (bytes a a.initial) q job) t := by
  intro u h post
  have act := pre.active
  have g := e.geometry
  have f := post.framed h.frame g data.within.room
  obtain ⟨data',bank⟩ := h.bank.writerPost g (stagedSafe a tag) data post.effect
  have pc : t.regs.get? .PC = some (resume a.b .data) :=
    post.abi.1.trans (congrArg some (resume_eq e .data).symm)
  have restore {j : Nat} {v : Address} (val : HasWord s j v) (nonzero : j ≠ 0)
      (one : xreg j ≠ .x1) (safe : ¬ StreamFrame.RISCV64.volatileReg (xreg j)) :
      HasWord t j v := by
    have saved : HasWord u j v := val.callKeep one
    unfold HasWord at saved ⊢
    rw [if_neg nonzero,← post.abi.2.1 (xreg j) safe]
    rw [if_neg nonzero] at saved
    exact saved
  refine ⟨?_,data',bank,g.reportAfter post.effect,post.status,?_⟩
  · rw [resume,e.located.entry] at pc
    exact ⟨⟨pc,f⟩,
      restore act.sp (by decide) (by decide) (by simp [xreg,StreamFrame.RISCV64.volatileReg,ScratchRegister]),
      restore act.arena (by decide) (by decide) (by simp [xreg,StreamFrame.RISCV64.volatileReg,ScratchRegister]),
      restore act.packet (by decide) (by decide) (by simp [xreg,StreamFrame.RISCV64.volatileReg,ScratchRegister]),
      restore act.stream (by decide) (by decide) (by simp [xreg,StreamFrame.RISCV64.volatileReg,ScratchRegister]),
      restore act.connection (by decide) (by decide) (by simp [xreg,StreamFrame.RISCV64.volatileReg,ScratchRegister]),
      restore act.cursor (by decide) (by decide) (by simp [xreg,StreamFrame.RISCV64.volatileReg,ScratchRegister]),
      restore act.limit (by decide) (by decide) (by simp [xreg,StreamFrame.RISCV64.volatileReg,ScratchRegister]),
      restore act.slot (by decide) (by decide) (by simp [xreg,StreamFrame.RISCV64.volatileReg,ScratchRegister]),
      restore act.report (by decide) (by decide) (by simp [xreg,StreamFrame.RISCV64.volatileReg,ScratchRegister]),
      restore act.space (by decide) (by decide) (by simp [xreg,StreamFrame.RISCV64.volatileReg,ScratchRegister]),
      restore act.start (by decide) (by decide) (by simp [xreg,StreamFrame.RISCV64.volatileReg,ScratchRegister])⟩
  · exact restore pre.tagValue (by decide) (by decide) (by simp [xreg,StreamFrame.RISCV64.volatileReg,ScratchRegister])

end Quic.StreamOut.RISCV64
