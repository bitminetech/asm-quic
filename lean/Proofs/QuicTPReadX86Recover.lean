import Proofs.QuicTPReadX86RecoverLog

namespace Quic.TPRead.X86_64
open X86
open Quic.Baseline Quic.TPRead.Registered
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
variable {t : Cpu}
variable {m : Bytes} {cur last : Address} {wire : Wire} {i : Nat}

open EthLib.Networking.Quic (Varint)
variable {q : Pending} {src : Address} {data tail : Wire} {v : Varint}

theorem recover (k : ReadKind) (e : Loaded l a) (c : Children Cpu)
    (h : LoopAt a s (readOffset k + 78) cur wire q)
    (status : s.regs.rax = decodedStatus data)
    (reply : Reply os.profile a.b m (bytes s.mem) src last data)
    (ok : (Varint.decodeList data).toOption = some (v,tail)) :
    ∃ t, Route engine os.profile a.b c ((recoverLog k os.profile a.b).map Observation.step) s t ∧
      LoopAt a t (readOffset k + 112) cur wire q ∧
      t.regs.rax = src + BitVec.ofNat 64 (Quic.TPRead.width data) ∧
      t.regs.rdx = BitVec.ofNat 64 v.val ∧ t.mem = s.mem := by
  have g := e.geometry
  obtain ⟨wid,val⟩ := reply.result v tail ok
  have source := reply.args.src
  have zero : decodedStatus data = 0 := by rw [decodedStatus,ok]
  rw [zero] at status
  have slot : a.b.fp os.profile + 32 = a.b.slot os.profile := by cases os <;> rfl
  have cell16 : cell os.profile a.b 48 = arg os.profile a.b 16 := by
    rw [arg,← slot]
    change _ = a.b.fp os.profile + 32 + 16
    rw [BitVec.add_assoc];rfl
  rw [← cell16] at wid
  have cell24 : cell os.profile a.b 56 = arg os.profile a.b 24 := by
    rw [arg,← slot]
    change _ = a.b.fp os.profile + 32 + 24
    rw [BitVec.add_assoc];rfl
  rw [← cell24] at val
  have cell32 : cell os.profile a.b 64 = arg os.profile a.b 32 := by
    rw [arg,← slot]
    change _ = a.b.fp os.profile + 32 + 32
    rw [BitVec.add_assoc];rfl
  rw [← cell32] at source
  have p0 := h.pc
  have sp0 := h.sp
  have r0 := recoverPath0 (s := s) k e (h.frame.sameMem rfl) h.live p0
  let u1 := recover0 s
  have p1 : u1.rip = a.b.entry + BitVec.ofNat 64 (readOffset k + 83) := by
    change s.rip + 5 = _
    rw [p0];simp only [BitVec.add_assoc];cases k <;> rfl
  have r1 := recoverPath1 (s := u1) k e (h.frame.sameMem rfl) h.live p1
  let u2 := recover1 u1
  have p2 : u2.rip = a.b.entry + BitVec.ofNat 64 (readOffset k + 88) := by
    change u1.rip + 5 = _
    rw [p1];simp only [BitVec.add_assoc];cases k <;> rfl
  have sp1 : u1.regs.rsp = a.b.fp os.profile := sp0
  have r2 := recoverPath2 (s := u2) k e (h.frame.sameMem rfl) h.live p2
  let u3 := recover2 u2
  have p3 : u3.rip = a.b.entry + BitVec.ofNat 64 (readOffset k + 91) := by
    change u2.rip + 3 = _
    rw [p2];simp only [BitVec.add_assoc];cases k <;> rfl
  have skip : Cc.ne.eval u3.flags = false := by
    change Cc.ne.eval (Flags.logic .q s.regs.rax u2.undefBit.1 u2.flags) = _
    rw [status];rfl
  have r3 := recoverPath3 (s := u3) k e (h.frame.sameMem rfl) h.live p3 skip
  let u4 := recover3 u3
  have p4 : u4.rip = a.b.entry + BitVec.ofNat 64 (readOffset k + 93) := by
    change u3.rip + 2 = _
    rw [p3];simp only [BitVec.add_assoc];cases k <;> rfl
  have r4 := recoverPath4 (s := u4) k e (h.frame.sameMem rfl) h.live p4
  let u5 := recover4 u4
  have p5 : u5.rip = a.b.entry + BitVec.ofNat 64 (readOffset k + 98) := by
    change u4.rip + 5 = _
    rw [p4];simp only [BitVec.add_assoc];cases k <;> rfl
  have sp4 : u4.regs.rsp = a.b.fp os.profile := sp0
  have r5 := recoverPath5 (s := u5) k e (h.frame.sameMem rfl) h.live p5
  let u6 := recover5 u5
  have p6 : u6.rip = a.b.entry + BitVec.ofNat 64 (readOffset k + 101) := by
    change u5.rip + 3 = _
    rw [p5];simp only [BitVec.add_assoc];cases k <;> rfl
  have r6 := recoverPath6 (s := u6) k e (h.frame.sameMem rfl) h.live p6
  let u7 := recover6 u6
  have p7 : u7.rip = a.b.entry + BitVec.ofNat 64 (readOffset k + 106) := by
    change u6.rip + 5 = _
    rw [p6];simp only [BitVec.add_assoc];cases k <;> rfl
  have sp6 : u6.regs.rsp = a.b.fp os.profile := sp0
  have r7 := recoverPath7 (s := u7) k e (h.frame.sameMem rfl) h.live p7
  let u8 := recover7 u7
  have p8 : u8.rip = a.b.entry + BitVec.ofNat 64 (readOffset k + 112) := by
    change u7.rip + 2 + 4 = _
    rw [p7];simp only [BitVec.add_assoc];cases k <;> rfl
  have sourceRead : s.mem.readSize .q (s.regs.rsp+64) = src := by
    rw [sp0]
    change s.mem.readSize .q (cell os.profile a.b 64) = _
    rw [read_word _ _ (g.frameFit (d := 64) (by cases os <;> decide)),source]
  have widRead : s.mem.readSize .q (s.regs.rsp+48) = BitVec.ofNat 64 (Quic.TPRead.width data) := by
    rw [sp0]
    change s.mem.readSize .q (cell os.profile a.b 48) = _
    rw [read_word _ _ (g.frameFit (d := 48) (by cases os <;> decide)),wid]
  have valRead : s.mem.readSize .q (s.regs.rsp+56) = BitVec.ofNat 64 v.val := by
    rw [sp0]
    change s.mem.readSize .q (cell os.profile a.b 56) = _
    rw [read_word _ _ (g.frameFit (d := 56) (by cases os <;> decide)),val]
  have path : Path engine os.profile a.b (recoverLog k os.profile a.b) s u8 := by
    have steps := r0.append (r1.append (r2.append (r3.append (r4.append (r5.append (r6.append (r7)))))))
    simpa [observe,Ea.addr,Ea.offset,Regs.get,Size.bytes,p0,p1,p2,p3,p4,p5,p6,p7,
      sp0,sp1,sp4,sp6,recoverLog,cell] using steps
  refine ⟨_,.block path (recoverScope k e),⟨h.frame.sameMem rfl,h.live,p8,h.sp,h.conn,
    h.cursor,h.stop,h.stage,h.df,h.ambient,h.mem⟩,?_,valRead,rfl⟩
  · rw [BitVec.add_comm]
    rw [← widRead,← sourceRead];rfl

end Quic.TPRead.X86_64
