import Proofs.QuicSendVNRISCV64Offer
noncomputable section
namespace Quic.SendVN.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.TlsHash.RISCV64
open Quic.HeapFree.Registered (Event)
open Quic.HeapFree.RISCV64 (reg StoreGrant patch)
open Quic.SendVN.Registered

set_option maxRecDepth 40000
set_option maxHeartbeats 3500000
set_option linter.unusedSimpArgs false

variable {p : Placement} {base a b : Address} {s t u : RAMMachine} {perm : Native.Rights}


open Quic.Action.Registered (Completed InstructionEvent)
open Quic.Action.RISCV64 (CallFrame)

structure Returned (p : Placement) (base : Address) (s t : RAMMachine) : Prop where
  pos : At p base s t 68
  sp : HasWord t 2 (stack s)
  header : HasWord t 18 (pointers s).header
  event : HasWord t 21 (pointers s).event
  node : HasWord t 25 (pointers s).node
  scratch : HasWord t 26 (pointers s).scratch
  init : Native.Initialized t
  slots : Slots p s t
  size : HasWord t 19 (BitVec.ofNat 64 (packetSize (data p s).d (data p s).s))
  status : HasWord t 10 (Quic.Action.status ((keyAt p base s).commit 1))

theorem callKept (f : ResidentFrame (protectedByte p base s) t u)
    (ctx : CallFrame t u) : Kept t u := by
  refine ⟨?_,congrArg (·.tags) ctx.1,congrArg (·.sailOutput) ctx.1,
    congrArg (·.cycleCount) ctx.1,congrArg (·.choiceState) ctx.1,f.retains⟩
  intro r hr
  apply Eq.symm
  apply f.regs
  intro scratch
  rcases scratch with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> contradiction

theorem callInit (h : Native.Initialized t) (ctx : CallFrame t u) : Native.Initialized u := by
  intro r hr hn hs
  exact Option.isSome_iff_exists.mp (ctx.2 r (Option.isSome_iff_exists.mpr (h r hr hn hs)))

theorem actionFrame (e : Entry p base s perm) (h : Prepared p base s t)
    (f : ResidentFrame (protectedByte p base s) t u) (ctx : CallFrame t u) :
    Frame s u (writes p s) := by
  apply frame_trans h.full
  refine ⟨callKept f ctx,?_⟩
  intro i hi
  apply Eq.symm
  apply f.ram
  rintro a ha ⟨j,hj,rfl⟩
  exact hi (writeScoped p (actionWrite e ha) hj)

theorem actionSlots (e : Entry p base s perm) (h : Prepared p base s t)
    (f : ResidentFrame (protectedByte p base s) t u) : Slots p s u := by
  intro i hi
  refine Eq.trans ?_ (h.slots i hi)
  apply mapped_agrees
  intro j hj
  exact congrArg (fun z : Option (BitVec 8) => z.getD 0)
    (f.ram _ (slotProtection e (i:=i) (by omega) hj)).symm

def actionTrace (p : Placement) (base : Address) (s : RAMMachine) :=
  Quic.Action.RISCV64.traceAt (keyAt p base s)

theorem invoke (e : Entry p base s perm) (h : Prepared p base s t) :
    ∃ u, Quic.Action.RISCV64.Executes (base+68) (actionTrace p base s) t u ∧
      Returned p base s u ∧ Completed (keyAt p base s) 1 (view p t).byteAt (view p u).byteAt := by
  obtain ⟨l,call,pc,id⟩ := e.linkSite
  have start := grant e h pc call id
  have key := atKey e h pc call
  have kind : Quic.Action.RISCV64.kind (launch p base s t) = 1 := by
    change rd p t (reg t .x11) = _
    rw [reg11 h.src];exact h.kind
  obtain ⟨u,run,status,done,ret,f,ctx⟩ := Quic.Action.RISCV64.reachedWithRegisters start
  rw [key,kind] at status done
  rw [targetPC call,key] at run
  have fr : ResidentFrame (protectedByte p base s) t u := f
  refine ⟨u,run,⟨⟨ret.trans (congrArg some (targetPC call)),actionFrame e h fr ctx⟩,
    ?_,?_,?_,?_,?_,callInit h.init ctx,actionSlots e h fr,?_,status⟩,done⟩
  · exact (fr.regs .x2 (by simp [ScratchRegister])).symm.trans h.sp
  · exact (fr.regs .x18 (by simp [ScratchRegister])).symm.trans h.header
  · exact (fr.regs .x21 (by simp [ScratchRegister])).symm.trans h.event
  · exact (fr.regs .x25 (by simp [ScratchRegister])).symm.trans h.node
  · exact (fr.regs .x26 (by simp [ScratchRegister])).symm.trans h.scratch
  · exact (fr.regs .x19 (by simp [ScratchRegister])).symm.trans h.size

#print axioms invoke
end Quic.SendVN.RISCV64
