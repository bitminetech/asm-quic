import Proofs.QuicStreamOutX86IndexRun

namespace Quic.StreamOut.X86_64
open X86
open Quic.Baseline Quic.StreamOut.Registered
open Quic.Put24.Contract (Load Profile)
open Quic.HeapFree.Registered (Event)
open Quic.HeapAlloc (Bytes)

set_option maxRecDepth 50000
set_option maxHeartbeats 6000000

variable {os : OS} {l : Load os.profile} {a : Invocation os}

open Quic.StreamFree.Registered (written)
variable {s t : Cpu}

def returnedSlots (a : Invocation os) : List (Nat × Address) :=
  (40,a.b.q.slot.toBitVec.setWidth 64)::indexSlots a

structure AfterIndex (a : Invocation os) (t : Cpu) : Prop where
  frame : Framed a t
  pc : t.rip = a.b.entry + 99
  bank : Installed os.profile a.b (bytes a.initial.mem) (bytes t.mem) (returnedSlots a)
  sp : t.regs.rsp = a.b.fp os.profile
  arena : t.regs.r15 = a.b.arena
  packet : t.regs.r14 = a.b.packet
  stream : t.regs.rbp = a.b.stream
  connection : t.regs.rbx = a.b.connection
  cursor : t.regs.r12 = a.b.cursor
  limit : t.regs.r13 = a.b.cursor + BitVec.ofNat 64 a.b.q.room
  live : t.ms = none
  direction : t.flags.df = false
  ambient : Quic.HeapFree.X86_64.ambient t = Quic.HeapFree.X86_64.ambient a.initial

theorem afterIndex (e : Loaded l a) (h : LiveIndex a s) (done : IndexResult a s t) :
    AfterIndex a t := by
  have g := e.geometry
  have addr : indexOutput os.profile a.b = cell os.profile a.b 40 := by
    cases os <;> rfl
  have wr := g.indexWrite
  obtain ⟨frame,mem⟩ := store_at e h.frame (t := t) (w := a.b.q.slot.toBitVec.setWidth 64)
    wr done.memory
  have pc : t.rip = a.b.entry + 99 := done.pc
  rw [addr] at mem
  have bank : Installed os.profile a.b (bytes a.initial.mem) (bytes t.mem) (returnedSlots a) :=
    h.bank.push (i := 40) (w := a.b.q.slot.toBitVec.setWidth 64) g
      (by cases os <;> decide) (by decide) (by simp [indexSlots,saved]) mem
  have top : t.regs.rsp = a.b.fp os.profile := by
    rw [done.sp,h.sp,childSP,show os.profile.stack = 8 by cases os <;> rfl]
    simp
    exact BitVec.sub_add_cancel _ _
  have kept := done.kept
  have env := done.ambient
  simp only [StreamIndex.X86_64.nonvolatile,Prod.mk.injEq] at kept
  simp only [StreamIndex.X86_64.ambient,Prod.mk.injEq] at env
  obtain ⟨bx,bp,cursor,limit,packet,arena⟩ := kept
  obtain ⟨fs,gs,xmm,mxcsr,mmx,df⟩ := env
  refine ⟨frame,pc,bank,top,arena.trans h.arena,packet.trans h.packet,bp.trans h.stream,
    bx.trans h.connection,cursor.trans h.cursor,limit.trans h.limit,done.live,df.trans h.direction,?_⟩
  rw [← h.ambient]
  unfold Quic.HeapFree.X86_64.ambient
  rw [df,fs,gs,xmm,mxcsr,mmx]

def indexedLog (a : Invocation os) (rest : Children Cpu) :
    List (Observation (indexChild a rest).Log) :=
  (indexEntryLog os.profile a).map Observation.step ++ [.nested .index (.inl (lookupTrace a.b))]

theorem indexed (e : Loaded l a) (img : IndexImage a) (rest : Children Cpu) :
    ∃ t, Route engine os.profile a.b (indexChild a rest) (indexedLog a rest) a.initial t ∧
      AfterIndex a t ∧ StreamIndex.Registered.Footprint os.profile (lookupKey a.b) := by
  obtain ⟨u,head,h⟩ := launchIndex e (indexChild a rest) img.canonical
  obtain ⟨t,tail,done,safe⟩ := runIndex e img rest h
  exact ⟨t,.append head tail,afterIndex e h done,safe⟩

end Quic.StreamOut.X86_64
