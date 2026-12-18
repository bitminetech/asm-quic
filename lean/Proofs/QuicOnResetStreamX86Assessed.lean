import Proofs.QuicOnResetStreamX86LimitFrame


namespace Quic.OnResetStream.X86_64

open X86
open Quic.Baseline Quic.OnResetStream.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)
open Quic.StreamAdvance.X86_64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 5000000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : Cpu}

structure Assessed (a : Invocation os) (s : Cpu) (off : Nat) : Prop where
  base : Epilogue a (bytes s.mem) s
  pc : s.rip = (buffers a).entry + BitVec.ofNat 64 off
  status : s.regs.rax = 0
  state : s.regs.rbx = a.b.state
  output : s.regs.rbp = a.b.output
  inputAddr : s.regs.r12 = a.b.request
  ptr : s.regs.rdi = pointer a.input

theorem assessed {m : Bytes} (e : Loaded load a) (k : Limiting a m s)
    (nz : (resolved a.input).offset ≠ 0)
    (same : PeerStream.Registered.Agree a.b.extent (view m a.b.state) (resolved a.input).arena)
    (slot : wordAt m (a.b.output+8) = selected a.input)
    (d : Limited a s t) :
    Assessed a t 60 ∧ CheckedLimits a.input (bytes t.mem) := by
  obtain ⟨frame,spill,checked⟩ := d.effects e k nz same slot
  have keep := d.keep.1
  have rest := d.keep.2.2.2
  have ambient : Quic.HeapFree.X86_64.ambient t = Quic.HeapFree.X86_64.ambient s := by
    unfold Quic.HeapFree.X86_64.ambient
    rw [d.keep.2.1]
    have eq := congrArg (fun u : Cpu => (u.fsBase,u.gsBase,u.xmm,u.mxcsr,u.mmx)) rest
    exact congrArg (Prod.mk s.flags.df) eq
  have pc : t.rip = a.b.entry + BitVec.ofNat 64 60 := by rw [d.pc]; cases os <;> rfl
  have sp : t.regs.rsp = frameBase (buffers a) := by
    rw [d.stack,k.sp,← child_stack a,BitVec.sub_add_cancel]
  exact ⟨⟨⟨frame,fun _ _ => rfl,spill,d.live,ambient.trans k.ambient,
    (keep .r13 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans k.r13,
    (keep .r14 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans k.r14,
    (keep .r15 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans k.r15,sp⟩,pc,d.status,
    (keep .rbx (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans k.state,
    (keep .rbp (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans k.output,
    (keep .r12 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans k.inputAddr,
    (keep .rdi (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans k.slot⟩,checked⟩

end Quic.OnResetStream.X86_64
