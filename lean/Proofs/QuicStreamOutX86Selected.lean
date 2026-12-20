import Proofs.QuicCloseTimerX86_64Prefix
import Proofs.QuicElicitX86_64
import Proofs.QuicStreamOutStage
import Proofs.QuicStreamOutX86Prefix
import Proofs.QuicStreamOutX86WriterSites

namespace Quic.StreamOut.X86_64
open X86
open Quic.Baseline Quic.StreamOut.Registered
open Quic.Put24.Contract (Load Profile)
open Quic.HeapFree.Registered (Event)
open Quic.HeapAlloc (Bytes)

set_option maxRecDepth 50000
set_option maxHeartbeats 6000000

variable {os : OS} {l : Load os.profile} {a : Invocation os}

variable {s : Cpu}
open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_in)
open Quic.StreamFree.Registered (subvalid subinside submem)
variable {ring : Load os.profile}

variable {q : Quic.StreamOut.State} {c : Control}


open Quic.StreamFree.Registered (wordAt)
variable {m : Bytes} {job : Transfer} {sel : Selector}

def dataSlots (a : Invocation os) := (controlSlots a).tail

def stagedSlots (a : Invocation os) (tag : Address) :=
  (80,tag)::dataSlots a

theorem stagedSafe (a : Invocation os) (tag : Address) :
    SavedAcrossWriter os.profile (stagedSlots a tag) := by
  intro d w mem
  simp [stagedSlots,dataSlots,controlSlots,saved] at mem
  have : bodyStart os.profile = 0 := by cases os <;> rfl
  rw [this]
  omega

structure Selected (a : Invocation os) (m : Bytes) (q : Quic.StreamOut.State)
    (job : Transfer) (sel : Selector) (s : Cpu) : Prop where
  active : Active a s 1163 q.wire.length
  bank : Installed os.profile a.b m (bytes s.mem) (dataSlots a)
  offset : s.regs.rdi = (BitVec.ofNat 64 job.offset)
  fin : s.regs.rsi = (finWord job.fin)
  count : s.regs.rdx = (BitVec.ofNat 64 job.count)
  tag : s.regs.rax = sel.word

structure BeforeWriter (a : Invocation os) (m : Bytes) (q : Quic.StreamOut.State)
    (job : Transfer) (sel : Selector) (tag : Address) (s : Cpu) : Prop where
  active : Active a s (callOffset .data) q.wire.length
  bank : Installed os.profile a.b m (bytes s.mem) (requestWords os.profile a.b q job ++ stagedSlots a tag)
  arena : s.regs.rdi = (a.b.arena)
  stream : s.regs.rsi = (a.b.stream)
  request : s.regs.rdx = (localPtr os.profile a.b 0)
  packet : s.regs.rcx = (a.b.packet)
  output : s.regs.r8 = (alignedOutput a.b q.wire.length)
  report : s.regs.r9 = (localPtr os.profile a.b 64)
  tagValue : tag.setWidth 32 = sel.word.setWidth 32

theorem dwordLow (mem : Mem) (v : Address) :
    (mem.readSize .q v).setWidth 32 = (mem.readSize .d v).setWidth 32 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_setWidth,hi,decide_true,Bool.true_and]
  change (mem.readN v 8).getLsbD i = (mem.readN v 4).getLsbD i
  have step (n : Nat) (ok : 4 ≤ n) := Quic.CloseTimer.X86_64.readN_bit mem v n
    (i/8) (i%8) (by omega) (by omega) (by omega)
  have low := (step 8 (by decide)).trans (step 4 (by decide)).symm
  rwa [Nat.div_add_mod] at low

theorem selectorStore (mem : Mem) (v : Address) (sel : Selector) :
    ((mem.writeSize .d v (sel.word &&& 4294967295)).readSize .q v).setWidth 32 =
      sel.word.setWidth 32 := by
  have low : sel.word &&& 4294967295 = sel.word := by cases sel <;> rfl
  rw [low,dwordLow]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_setWidth,hi,decide_true,Bool.true_and]
  exact (Quic.Elicit.X86_64.roundtrip_readN_bytes _ 4 v sel.word
    (fun j hj => Quic.Elicit.X86_64.roundtrip_writeN_in mem 4 v sel.word j hj (by decide))
    i).trans (by simp [show i < 8*4 from hi])

end Quic.StreamOut.X86_64
