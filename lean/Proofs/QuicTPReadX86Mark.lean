import Proofs.QuicTPReadX86Duplicate
import Proofs.QuicTPReadMark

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
variable {q : Pending} {id n : Varint}

/-- The recognized ID has been marked. Its value has yet to be validated.
    The staged words and token still represent the previous pending state. -/
structure MarkedAt (a : Invocation os) (s : Cpu) (off : Nat) (cur : Address)
    (wire : Wire) (q : Pending) (key : Nat) : Prop where
  frame : Framed a s
  live : s.ms = none
  pc : s.rip = a.b.entry + BitVec.ofNat 64 off
  sp : s.regs.rsp = a.b.fp os.profile
  conn : s.regs.rbx = a.b.connection
  cursor : s.regs.r12 = cur
  stop : s.regs.r13 = a.b.stop
  stage : s.regs.rbp = a.b.stage os.profile
  df : s.flags.df = false
  ambient : Quic.HeapFree.X86_64.ambient s = Quic.HeapFree.X86_64.ambient a.initial
  mem : LoopMemory os.profile a.b (bytes a.initial.mem) (bytes s.mem) cur wire q
    ((0,mask (key :: q.seen)) :: saved a.initial)

def markLog (p : Profile) (b : Buffers) : List Event :=
  [⟨b.entry+441,4,[(.read,b.fp p,8),(.write,b.fp p,8)]⟩]

theorem markScope (e : Loaded l a) : Scoped os.profile a.b (markLog os.profile a.b) := by
  have rd : reads os.profile a.b (a.b.fp os.profile) 8 := by
    have ok := e.geometry.frameRead (w := 8) (d := 0) (by cases os <;> decide) (by decide)
    exact .inr (.inr (by simpa [cell] using ok))
  have wr : writes os.profile a.b (a.b.fp os.profile) 8 := by
    have ok := e.geometry.frameWord (w := 8) (off := 0) (by cases os <;> decide) (by decide)
    exact .inr (by simpa [cell] using ok)
  refine .cons (e.geometry.observed (d := 441) (by rw [size os];decide) (by decide) ?_) .empty
  intro op mem
  rcases List.mem_cons.mp mem with rfl|mem
  · exact rd
  exact singleAccess (x := (.write,a.b.fp os.profile,8)) wr _ mem

theorem markID (e : Loaded l a) (c : Children Cpu)
    (h : LoopAt a s 441 cur wire q) (args : Payload a s cur id n)
    (flag : s.regs.rax = bit id.val) :
    ∃ t, Route engine os.profile a.b c ((markLog os.profile a.b).map Observation.step) s t ∧
      MarkedAt a t 445 cur wire q id.val ∧ Payload a t cur id n := by
  let t := duplicateOp4 s
  have pc : t.rip = a.b.entry + 445 := by
    change s.rip + 4 = _
    rw [h.pc,BitVec.add_assoc];rfl
  have dst : s.regs.rsp = cell os.profile a.b 0 := by simp [cell,h.sp]
  have value : s.mem.readSize .q s.regs.rsp ||| s.regs.rax = mask (id.val :: q.seen) := by
    rw [h.seenWord e,flag,set_mask]
  have ok : writes os.profile a.b (cell os.profile a.b 0) 8 :=
    .inr (e.geometry.frameWord (by cases os <;> decide) (by decide))
  obtain ⟨frame,store⟩ := store_at e h.frame (t := t) (w := mask (id.val :: q.seen))
    ok (by rw [← dst,← value];rfl)
  obtain ⟨mem,keep⟩ := h.mem.mark e.geometry (by intro d hd;simp [saved] at hd;omega) store
  have path : Path engine os.profile a.b (markLog os.profile a.b) s t := by
    have step := duplicateOpStep4 e h.frame h.live h.pc
    simpa [observe,Ea.addr,Ea.offset,Regs.get,Size.bytes,h.pc,h.sp,markLog] using step
  exact ⟨t,.block path (markScope e),
    ⟨frame,h.live,pc,h.sp,h.conn,h.cursor,h.stop,h.stage,h.df,h.ambient,mem⟩,
    args.key,(keep 8 (by decide) (by cases os <;> decide)).trans args.stored,
    (keep 16 (by decide) (by cases os <;> decide)).trans args.len,
    (keep 24 (by decide) (by cases os <;> decide)).trans args.finish⟩

end Quic.TPRead.X86_64
