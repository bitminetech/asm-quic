import Proofs.QuicFrameAckX86ByteRound

namespace Quic.FrameAck.X86_64
open X86
open Quic.Baseline Quic.FrameAck.Registered
open Quic.Put24.Contract (Load Profile)
open Quic.HeapFree.Registered (Event)
open Quic.HeapAlloc (Bytes)

set_option maxRecDepth 50000
set_option maxHeartbeats 5000000

variable {os : OS} {l : Load os.profile} {a : Invocation os}

open Quic.HeapFree.Registered (inside)
open Quic.StreamFree.Registered (wordAt subvalid)
open Quic.TPWrite.X86_64 (read_word)
variable {s : Cpu}

open Quic.Vget (relativeAddress)
open Quic.TPWrite.X86_64 (byteRead)

variable {m : Bytes} {xs ys : Slots} {cur last : Address} {wire : Wire}

theorem copyBytes (k : ReadKind) (e : Loaded l a) {q : Input} (c : Children Cpu)
    (seg : Segment a.b m cur last wire) (nonempty : 0 < (window k wire).length)
    (act : Active a q s (byteOffset k))
    (bank : Working os.profile a.b m (bytes s.mem) xs ys)
    (away : ∀ j ∈ xs.map Prod.fst, sharedOffset os.profile + capacity k ≤ j ∨ j+8 ≤ sharedOffset os.profile)
    (src : s.regs.rdi = cur)
    (len : s.regs.r8 = BitVec.ofNat 64 (window k wire).length)
    (index : s.regs.r9 = 0) :
    ∃ t, Route engine os.profile a.b c
      ((copyLog (byteLog k os.profile a.b cur) 0 (window k wire).length).map Observation.step) s t ∧
      Active a q t (byteOffset k+17) ∧
      Working os.profile a.b m (bytes t.mem) xs ys ∧
      TPRead.Stores (byte (bytes t.mem)) (a.b.slot os.profile) (window k wire) ∧
      t.regs.rbp = s.regs.rbp ∧
      t.regs.r12 = s.regs.r12 := by
  have start : ByteAt a k m xs ys s s cur wire 0 := by
    refine ⟨act.frame,act.live,?_,act.sp,src,len,index,fun _ _ _ => rfl,rfl,bank,away,?_⟩
    · rw [bytePC,if_pos nonempty]
      exact act.pc
    · intro j hj lt; omega
  obtain ⟨t,path,done⟩ := rounds_run (byteLog k os.profile a.b cur)
    (fun j u => ByteAt a k m xs ys s u cur wire j) (window k wire).length
    (fun _ hi _ h => byteRound e c seg hi h) start
  have pc := done.pc
  rw [bytePC,if_neg (Nat.lt_irrefl _)] at pc
  refine ⟨t,path,⟨done.frame,pc,done.sp,?_,?_,?_,?_,done.live,?_,done.ambient.trans act.ambient⟩,
    done.filled.bank,done.filled.complete,?_,?_⟩
  · exact (done.kept .r15 (by decide) (by decide)).trans act.arena
  · exact (done.kept .r14 (by decide) (by decide)).trans act.work
  · exact (done.kept .r13 (by decide) (by decide)).trans act.space
  · exact (done.kept .rbx (by decide) (by decide)).trans act.connection
  · exact (congrArg Prod.fst done.ambient).trans act.direction
  · exact done.kept .rbp (by decide) (by decide)
  · exact done.kept .r12 (by decide) (by decide)

end Quic.FrameAck.X86_64
