import Proofs.QuicStreamNewX86Retained
import Proofs.QuicStreamNewX86Exit

namespace Quic.StreamNew.X86_64

open X86
open Quic.Baseline Quic.StreamNew.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)
open Quic.StreamAdvance.X86_64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 3500000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : Cpu}

set_option maxHeartbeats 4500000
set_option maxRecDepth 48000
set_option linter.unusedSimpArgs false

structure Allocated (a : Invocation os) (s : Cpu) : Prop where
  control : Control a (afterAlloc a.input.layout (original a)) s
  pc : s.rip = (buffers a).entry + BitVec.ofNat 64 64
  status : s.regs.rax = StreamNew.status a.input.layout (original a)
  req : s.regs.rbp = (buffers a).offset
  base : s.regs.r13 = ptr (buffers a) a.input.layout.base.table
  conn : s.regs.rbx = BitVec.ofNat 64 a.input.layout.base.conn
  output : ∀ d, selected a.input.layout (original a) = some d →
    wordAt (bytes s.mem) (outputCell (buffers a)) = BitVec.ofNat 64 d

def allocEvents (a : Invocation os) :=
  allocationLog os (buffers a) a.input.layout (selected a.input.layout (original a))

theorem execute_allocator (e : Loaded load a) (k : AllocCall a s) :
    ∃ t, Runs a (allocEvents a) s t ∧ Allocated a t ∧
      Scoped os.profile (buffers a) (allocEvents a) ∧
      (allocEvents a).length ≤ 7 * a.input.layout.count + 1600 := by
  have entry := alloc_entry e k
  have same := k.key_eq e
  obtain ⟨t,steps,back,status,stack,_,pres⟩ := Quic.AllocSlot.X86_64.callExists _ _ entry
  have ret : t.rip = Quic.AllocSlot.Registered.returnPC a.calls.alloc := by
    rw [same] at back
    rw [alloc_continuation e]
    exact back
  have cert := certificate (a := a) entry steps ret
  rw [same] at cert steps status
  obtain ⟨view,spill,output,outside,scope⟩ := allocation_result e k cert
  have run : Runs a (allocEvents a) s t :=
    alloc_steps e steps (fun _ _ _ _ _ => entry) (alloc_away (allocKey a))
  have bound : (allocEvents a).length ≤ 7 * a.input.layout.count + 1600 := by
    unfold allocEvents allocationLog
    rw [List.length_map]
    exact cert.limit
  refine ⟨t,run,?_,scope,bound⟩
  have pc : t.rip = (buffers a).entry + BitVec.ofNat 64 64 := by
    rw [alloc_continuation e] at ret
    cases os <;> exact ret

  have frame : Framed a t := by
    intro v no
    have eq := outside v ⟨fun h => no (.inl h),fun h => no (.inr h)⟩
    have byte : UInt8.ofBitVec (t.mem.read v) = UInt8.ofBitVec (a.initial.mem.read v) :=
      (Quic.StreamAdvance.X86_64.bytes_address _ v).symm.trans
        (eq.trans (Quic.StreamAdvance.X86_64.bytes_address _ v))
    exact congrArg UInt8.toBitVec byte
  have sp : t.regs.rsp = frameBase (buffers a) := by
    rw [stack,k.sp]
    unfold frameBase Buffers.stackBase
    rw [(sizes os (buffers a)).stack]
    bv_omega
  have sys := allocation_ambient steps
  obtain ⟨live,regs⟩ := pres
  exact ⟨⟨frame,view,spill,live.trans k.live,sys.trans k.ambient,sp,
    (regs .r15 (by simp [Quic.AllocSlot.X86_64.preserved])).trans k.state⟩,pc,status,
    (regs .rbp (by simp [Quic.AllocSlot.X86_64.preserved])).trans k.req,
    (regs .r13 (by simp [Quic.AllocSlot.X86_64.preserved])).trans k.base,
    (regs .rbx (by simp [Quic.AllocSlot.X86_64.preserved])).trans k.conn,output⟩

end Quic.StreamNew.X86_64
