import Proofs.QuicStreamFrameLocal
import Proofs.QuicStreamFrameGateProtect
import Expected.QuicStreamFrameARM64GateImage
import Proofs.QuicStreamFrameARM64GateStores

namespace Quic.StreamFrame.ARM64
open Quic.Baseline Quic.StreamFrame.Registered
open Quic.Put24.Contract (Load Profile)
open Quic.HeapFree.Registered (Event)
open Quic.HeapAlloc (Bytes)

set_option maxRecDepth 50000
set_option maxHeartbeats 5000000

variable {os : OS} {l : Load os.profile} {a : Invocation os}

variable {s : Arm64.State}
open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_in)
open Quic.StreamFree.Registered (subvalid subinside submem)
variable {t : Arm64.State}

open Quic.StreamFree.Registered (wordAt)

structure AfterGate (a : Invocation os) (t : Arm64.State) : Prop where
  frame : Framed a t
  pc : t.pc = a.b.entry + 100
  bank : Installed os.profile a.b (bytes a.initial.mem) (bytes t.mem)
    (saved a.initial)
  result : wordAt (bytes t.mem) (localPtr os.profile a.b 120) = decision a.b
  sp : t.sp = a.b.fp os.profile
  arena : reg t 27 = a.b.arena
  stream : reg t 20 = a.b.stream
  request : reg t 22 = a.b.request
  packet : reg t 23 = a.b.packet
  output : reg t 21 = a.b.output
  report : reg t 25 = a.b.report
  connection : reg t 19 = a.b.connection
  space : reg t 26 = a.b.request + 40
  live : t.status = .Running
  vectors : t.vregs = a.initial.vregs
  platform : reg t 18 = reg a.initial 18

theorem gateExit (e : Loaded l a) (h : LiveGate a s) (done : GatePost a s t) :
    AfterGate a t := by
  have g := e.geometry
  obtain ⟨frame,bank⟩ := gateStores e h
  have fresh : ∀ d ∈ (saved a.initial).map Prod.fst,
      bodyStart os.profile + 128 ≤ d ∨ d+8 ≤ bodyStart os.profile + 120 := by
    cases os <;> simp [saved,bodyStart,Quic.HeapAlloc.ARM64.OS.profile]
  let u := {s with mem := MayElicit.ARM64Frame.afterRing s}
  have store : t.mem = u.mem.write64 (localPtr os.profile a.b 120) (decision a.b) := by
    rw [← h.arg4];exact done.memory
  obtain ⟨f,mem⟩ := store_at e (s := u) (t := t) frame g.outWrite store
  obtain ⟨kept,output⟩ := bank.tail.lastWord g fresh mem
  obtain ⟨live,sp,_,_,pc,abi⟩ := done.returned
  have top : t.sp = a.b.fp os.profile := by
    rw [sp,h.sp,childSP,show os.profile.stack = 0 by cases os <;> rfl];simp
  have vec : t.vregs = s.vregs := congrArg (fun st => st.vregs) (congrArg Prod.snd abi)
  have regs := congrArg Prod.fst abi
  simp only [MayElicit.ARM64Frame.abi,List.cons.injEq,and_true] at regs
  obtain ⟨r18,r19,r20,r21,r22,r23,_,r25,r26,r27,_⟩ := regs
  exact ⟨f,pc.trans h.returning,kept,output,top,r27.trans h.arena,r20.trans h.stream,
    r22.trans h.request,r23.trans h.packet,r21.trans h.output,r25.trans h.report,
    r19.trans h.connection,r26.trans h.space,live,vec.trans h.vectors,r18.trans h.platform⟩

end Quic.StreamFrame.ARM64
