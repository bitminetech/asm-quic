import Proofs.QuicStreamOutIndexReplay
import Proofs.QuicStreamOutX86IndexSetup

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

structure LiveIndex (a : Invocation os) (t : Cpu) : Prop where
  frame : Framed a t
  pc : t.rip = a.b.child .index
  returning : t.mem.readSize .q t.regs.rsp = resume a.b .lookup
  bank : Installed os.profile a.b (bytes a.initial.mem) (bytes t.mem) (indexSlots a)
  sp : t.regs.rsp = childSP os.profile a.b
  arena : t.regs.r15 = a.b.arena
  packet : t.regs.r14 = a.b.packet
  stream : t.regs.rbp = a.b.stream
  connection : t.regs.rbx = a.b.connection
  cursor : t.regs.r12 = a.b.cursor
  limit : t.regs.r13 = a.b.cursor + BitVec.ofNat 64 a.b.q.room
  table : t.regs.rdi = tablePtr a.b
  input : t.regs.rsi = indexInput os.profile a.b
  output : t.regs.rdx = indexOutput os.profile a.b
  live : t.ms = none
  direction : t.flags.df = false
  ambient : Quic.HeapFree.X86_64.ambient t = Quic.HeapFree.X86_64.ambient a.initial

theorem enterIndex (e : Loaded l a) (h : BeforeIndex a s)
    (dest : canonical (a.b.child .index) = true) :
    ∃ t, Path engine os.profile a.b [callEvent os.profile a.b .lookup] s t ∧ LiveIndex a t := by
  have path := invokePath .lookup e h.frame h.pc h.live h.sp dest
  have top : childSP os.profile a.b = a.b.fp os.profile-8 := by
    rw [childSP,show os.profile.stack = 8 by cases os <;> rfl]
    rfl
  let t := invoke a.b .lookup s
  have sp : t.regs.rsp = childSP os.profile a.b := by
    change s.regs.rsp-8 = _
    rw [h.sp,top]
  have g := e.geometry
  have low : (childSP os.profile a.b).toNat + 8 ≤ (a.b.fp os.profile).toNat := by
    have bound := g.below
    have fs := g.fp_nat
    have st : os.profile.stack = 8 := by cases os <;> rfl
    rw [childSP,g.nested_sp,st]
    unfold writable depth at bound
    rw [st] at bound
    omega
  have wr : writes os.profile a.b (childSP os.profile a.b) 8 := by rw [top];exact returnWord e
  obtain ⟨frame,mem⟩ := store_at e h.frame (t := t) (w := resume a.b .lookup) wr (by rw [← sp];rfl)
  have hit : Quic.HeapFree.Registered.inside (a.b.scratch os.profile) (childSP os.profile a.b) 8 := by
    have st : os.profile.stack = 8 := by cases os <;> rfl
    simp only [Quic.HeapFree.Registered.inside,childSP,Buffers.scratch,g.nested_sp,g.stack_nat]
    have := g.below
    have := g.fp_nat
    unfold writable depth at *
    rw [st] at *
    omega
  have ret : t.mem.readSize .q t.regs.rsp = resume a.b .lookup := by
    rw [sp,Quic.TPWrite.X86_64.read_word _ _ (Quic.StreamFree.Registered.subvalid g.scratch hit)]
    change Quic.StreamFree.Registered.wordAt (bytes t.mem) (childSP os.profile a.b) = _
    rw [mem,Quic.StreamFree.Registered.wordWritten]
  exact ⟨t,path,frame,rfl,ret,h.bank.below hit low mem,sp,h.arena,h.packet,h.stream,h.connection,
    h.cursor,h.limit,h.table,h.input,h.output,h.live,h.direction,h.ambient⟩

def indexEntryLog (p : Profile) (a : Invocation os) : List Event :=
  firstEvent a.b :: (indexPrefix p a.b ++ [callEvent p a.b .lookup])

theorem launchIndex (e : Loaded l a) (c : Children Cpu)
    (dest : canonical (a.b.child .index) = true) :
    ∃ t, Route engine os.profile a.b c ((indexEntryLog os.profile a).map Observation.step) a.initial t ∧
      LiveIndex a t := by
  obtain ⟨u,head,h⟩ := indexSetup e c
  obtain ⟨t,call,live⟩ := enterIndex e h dest
  refine ⟨t,?_,live⟩
  rw [indexEntryLog,List.map_cons,List.map_append]
  exact .append head (.block call (callScope e .lookup))

end Quic.StreamOut.X86_64
