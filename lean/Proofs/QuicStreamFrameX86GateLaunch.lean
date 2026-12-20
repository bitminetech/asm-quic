import Proofs.QuicStreamFrameGateInput
import Proofs.QuicStreamFrameX86Invoke

namespace Quic.StreamFrame.X86_64
open X86
open Quic.Baseline Quic.StreamFrame.Registered
open Quic.Put24.Contract (Load Profile)
open Quic.HeapFree.Registered (Event)
open Quic.HeapAlloc (Bytes)

set_option maxRecDepth 50000
set_option maxHeartbeats 6000000

variable {os : OS} {l : Load os.profile} {a : Invocation os}

variable {s : Cpu}

structure LiveGate (a : Invocation os) (t : Cpu) : Prop where
  frame : Framed a t
  pc : t.rip = a.b.child .admission
  returning : t.mem.readSize .q t.regs.rsp = resume a.b .gate
  bank : Installed os.profile a.b (bytes a.initial.mem) (bytes t.mem)
    ((112,1)::saved a.initial)
  sp : t.regs.rsp = childSP os.profile a.b
  arena : t.regs.r15 = a.b.arena
  stream : t.regs.rbp = a.b.stream
  request : t.regs.r13 = a.b.request
  packet : t.regs.rbx = a.b.packet
  output : t.regs.r12 = a.b.output
  report : t.regs.r14 = a.b.report
  arg0 : t.regs.rdi = a.b.connection
  arg1 : t.regs.rsi = a.b.packet + 40
  arg2 : t.regs.rdx = a.b.request + 40
  arg3 : t.regs.rcx = localPtr os.profile a.b 112
  arg4 : t.regs.r8 = localPtr os.profile a.b 120
  live : t.ms = none
  direction : t.flags.df = false
  ambient : Quic.HeapFree.X86_64.ambient t = Quic.HeapFree.X86_64.ambient a.initial

theorem localCell (d : Nat) : cell os.profile a.b d = localPtr os.profile a.b d := by
  rw [cell,localPtr,show bodyStart os.profile = 0 by cases os <;> rfl,Nat.zero_add]

theorem enterGate (e : Loaded l a) (h : BeforeGate a s)
    (dest : canonical (a.b.child .admission) = true) :
    ∃ t, Path engine os.profile a.b [callEvent os.profile a.b .gate] s t ∧ LiveGate a t := by
  have path := invokePath .gate e h.frame h.pc h.live h.sp dest
  have top : childSP os.profile a.b = a.b.fp os.profile-8 := by
    rw [childSP,show os.profile.stack = 8 by cases os <;> rfl]
    rfl
  have needs := h.arg3.trans (localCell 112)
  have out := h.arg4.trans (localCell 120)
  let t := invoke a.b .gate s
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
    omega
  have wr : writes os.profile a.b (childSP os.profile a.b) 8 := by rw [top];exact returnWord e
  obtain ⟨frame,mem⟩ := store_at e h.frame (t := t) (w := resume a.b .gate) wr (by rw [← sp];rfl)
  have hit : Quic.HeapFree.Registered.inside (a.b.scratch os.profile) (childSP os.profile a.b) 8 := by
    have st : os.profile.stack = 8 := by cases os <;> rfl
    simp only [Quic.HeapFree.Registered.inside,childSP,Buffers.scratch,g.nested_sp,g.stack_nat]
    have := g.below
    have := g.fp_nat
    unfold writable depth at *
    omega
  have ret : t.mem.readSize .q t.regs.rsp = resume a.b .gate := by
    rw [sp,Quic.TPWrite.X86_64.read_word _ _ (Quic.StreamFree.Registered.subvalid g.scratch hit)]
    change Quic.StreamFree.Registered.wordAt (bytes t.mem) (childSP os.profile a.b) = _
    rw [mem,Quic.StreamFree.Registered.wordWritten]
  exact ⟨t,path,frame,rfl,ret,h.bank.below hit low mem,sp,h.arena,h.stream,h.request,h.packet,
    h.output,h.report,h.arg0,h.arg1,h.arg2,needs,out,h.live,h.direction,h.ambient⟩

def entering (p : Profile) (a : Invocation os) : List Event :=
  firstEvent a.b :: (gatePrefix p a.b ++ [callEvent p a.b .gate])

theorem launchGate (e : Loaded l a) (c : Children Cpu)
    (dest : canonical (a.b.child .admission) = true) :
    ∃ t, Route engine os.profile a.b c ((entering os.profile a).map Observation.step) a.initial t ∧
      LiveGate a t := by
  obtain ⟨u,head,h⟩ := gateSetup e c
  obtain ⟨t,call,live⟩ := enterGate e h dest
  refine ⟨t,?_,live⟩
  rw [entering,List.map_cons,List.map_append]
  exact .append head (.block call (callScope e .gate))

end Quic.StreamFrame.X86_64
