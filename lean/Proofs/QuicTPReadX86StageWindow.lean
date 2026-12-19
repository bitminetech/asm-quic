import Proofs.QuicTPReadX86Setup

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

def Retained (s t : Cpu) : Prop :=
  ∀ j ∈ [GPR.rbx,.rbp,.r12,.r13,.r14,.r15], t.regs.get j = s.regs.get j

structure WindowAt (a : Invocation os) (k : ReadKind) (s t : Cpu)
    (cur last : Address) (wire : Wire) : Prop where
  frame : Framed a t
  live : t.ms = none
  pc : t.rip = a.b.entry + BitVec.ofNat 64 (readOffset k + 58)
  sp : t.regs.rsp = a.b.fp os.profile
  ambient : Quic.HeapFree.X86_64.ambient t = Quic.HeapFree.X86_64.ambient s
  kept : Retained s t
  args : Arguments os.profile a.b (bytes s.mem) (bytes t.mem) cur last wire
  data : Stores t.mem.read (a.b.slot os.profile) (window wire)

def stageLog (k : ReadKind) (p : Profile) (b : Buffers) (cur : Address) (wire : Wire) :=
  testLog k b ++ capLog k p b ++
    copyLog (byteLog k p b cur) 0 (window wire).length

theorem stageLog_public (k : ReadKind) (p : Profile) (b : Buffers) (cur : Address) (x y : Wire)
    (eq : x.length = y.length) : stageLog k p b cur x = stageLog k p b cur y := by
  simp only [stageLog,copy_size,eq]

theorem stageWindow (k : ReadKind) (e : Loaded l a) (c : Children Cpu)
    (seg : Segment a.b (bytes s.mem) cur last wire) (ne : wire ≠ [])
    (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + BitVec.ofNat 64 (readOffset k))
    (sp : s.regs.rsp = a.b.fp os.profile) (src : s.regs.rdi = cur) (bound : s.regs.rsi = last) :
    ∃ t, Route engine os.profile a.b c ((stageLog k os.profile a.b cur wire).map Observation.step) s t ∧
      WindowAt a k s t cur last wire := by
  have positive : wire.length ≠ 0 := by simpa using ne
  have check := testRange k e c seg f live pc src bound
  simp only [positive,if_false] at check
  let u := {read0 s with rip := a.b.entry + BitVec.ofNat 64 (readOffset k + 5)}
  obtain ⟨v,lead,h⟩ := setup (s := u) k e c seg (f.sameMem rfl) live rfl sp src bound
  obtain ⟨t,path,done,pos,data⟩ := copyWindow (k := k) e c
    (seg.transfer e.geometry h.args.change) ne h.frame h.live h.pc h.sp h.src h.len h.index
  have kept : Retained s t := by
    intro j hj
    simp at hj
    rcases hj with rfl|rfl|rfl|rfl|rfl|rfl <;>
      rw [done.kept _ (by decide) (by decide),h.kept _ (by simp)] <;> rfl
  rw [show byteOffset k + 17 = readOffset k + 58 by cases k <;> rfl] at pos
  have args := h.args.copied e.geometry done.filled
  rw [stageLog,List.map_append,List.map_append]
  exact ⟨t,(check.append lead).append path,done.frame,done.live,pos,done.sp,done.ambient.trans h.ambient,kept,args,data⟩

end Quic.TPRead.X86_64
