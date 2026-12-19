import Proofs.QuicTPReadX86Payload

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

variable {q : Pending} {rest : Wire}

theorem resumeLoop (e : Loaded l a) (c : Children Cpu)
    (h : LoopAt a s 1308 cur wire q)
    (next : wordAt (bytes s.mem) (cell os.profile a.b 24) = last)
    (remaining : Remaining a.b (bytes a.initial.mem) last rest) :
    ∃ t, Route engine os.profile a.b c ((resumeLoopLog os.profile a.b).map Observation.step) s t ∧
      LoopAt a t 108 last rest q := by
  let u := payloadOp6 s
  have key : s.mem.readSize .q (s.regs.rsp+24) = last := by
    rw [h.sp]
    change s.mem.readSize .q (cell os.profile a.b 24) = _
    rw [read_word _ _ (e.geometry.frameFit (d := 24) (by cases os <;> decide)),next]
  have pc : u.rip = a.b.entry + 1313 := by
    change s.rip + 5 = _
    rw [h.pc,BitVec.add_assoc];rfl
  have jump : u.rip + 5 + (-1210) = a.b.entry + 108 := by
    rw [pc];simp only [BitVec.add_assoc];rfl
  have canon : canonical (a.b.entry+108) = true :=
    (e.executable _ (e.geometry.site (d := 108) (by rw [size os];decide))).2
  have steps := (payloadOpStep6 e h.frame h.live h.pc).append
    (payloadOpStep7 (s := u) e (h.frame.sameMem rfl) h.live pc)
  have path : Path engine os.profile a.b (resumeLoopLog os.profile a.b) s (payloadOp7 u) := by
    simpa [observe,Ea.addr,Ea.offset,Regs.get,Size.bytes,h.pc,pc,h.sp,cell,resumeLoopLog] using steps
  rw [payloadOp7,jump,Cpu.setRipChecked,if_pos canon] at path
  exact ⟨_,.block path (resumeLoopScope e),h.frame.sameMem rfl,h.live,rfl,h.sp,h.conn,
    key,h.stop,h.stage,h.df,h.ambient,h.mem.move remaining⟩

end Quic.TPRead.X86_64
