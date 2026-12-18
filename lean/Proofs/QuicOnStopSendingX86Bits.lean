import Proofs.QuicOnStopSendingX86Test
import Proofs.QuicOnStopSendingFields


namespace Quic.OnStopSending.X86_64

open X86
open Quic.Baseline Quic.OnStopSending.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)
open Quic.StreamAdvance.X86_64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 5000000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : Cpu}

theorem test_ne (x mask : Address) (u : Bool) (f : Flags)
    (small : mask &&& 4294967295 = mask) :
    Cc.ne.eval (Flags.logic .d (Value.trunc .d x &&& mask) u f) = !(x &&& mask == 0) := by
  have h : (4294967295 : Address) &&& mask = mask := (BitVec.and_comm _ _).trans small
  simp only [Cc.eval,Flags.logic,Flags.fromResult,Value.isZero,Value.trunc,Size.mask]
  change (!(((x &&& 4294967295 &&& mask) &&& 4294967295) == 0)) = _
  rw [BitVec.and_assoc x 4294967295,h,BitVec.and_assoc,small]

theorem flags_pc (e : Loaded load a) : canonical (a.b.entry + 70) = true := by
  exact (e.executable _ ⟨a.b.code os.profile,
    by simp [Buffers.images],e.geometry.site (d := 70) (by change 70 < (fetchImage os.profile).length; cases os <;> decide)⟩).2

structure Guarded (a : Invocation os) (s : Cpu) (off : Nat) : Prop where
  base : Epilogue a (bytes s.mem) s
  pc : s.rip = (buffers a).entry + BitVec.ofNat 64 off
  status : s.regs.rax = 0
  state : s.regs.rbx = a.b.state
  output : s.regs.rbp = a.b.output
  errorCode : s.regs.r12 = BitVec.ofNat 64 a.input.errorCode.val
  ptr : s.regs.rcx = pointer a.input
  mask : s.regs.rdx = flags a.input

def afterGuard (a : Invocation os) :=
  if already a.input then 86 else 43

end Quic.OnStopSending.X86_64
