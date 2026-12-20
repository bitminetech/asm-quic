import Proofs.QuicAppFramesLocal
import Proofs.QuicAppFramesGateProtect
import Expected.QuicAppFramesX86GateImage
import Proofs.QuicAppFramesX86GateStores

namespace Quic.AppFrames.X86_64
variable {ctx : Registered.GateContext}
open X86
open Quic.Baseline Quic.AppFrames.Registered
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
variable {t : Cpu}

open Quic.StreamFree.Registered (wordAt)

structure AfterGate (a : Invocation os) (t : Cpu) (ctx : GateContext) : Prop where
  active : Active a t (callOffset (gateCall ctx.c) + 5) ctx.n
  bank : Installed os.profile a.b ctx.before (bytes t.mem) (gateSlots a ctx.c)
  result : wordAt (bytes t.mem) (localPtr os.profile a.b 56) = decision ctx.gate ctx.c

theorem gateExit (e : Loaded l a) (h : LiveGate a s ctx) (done : GatePost a s t ctx) :
    AfterGate a t ctx := by
  have g := e.geometry
  obtain ⟨frame,bank⟩ := gateStores e h
  have fresh : ∀ d ∈ (gateSlots a ctx.c).map Prod.fst,
      bodyStart os.profile + 64 ≤ d ∨ d+8 ≤ bodyStart os.profile + 56 := by
    cases ctx.c <;> cases os <;> simp [gateSlots,controlSlots,dataSlots,saved,bodyStart,Quic.HeapAlloc.X86_64.OS.profile]
  let u := {s with mem := MayElicit.X86Frame.afterRing s}
  have store : t.mem = u.mem.writeSize .q (localPtr os.profile a.b 56) (decision ctx.gate ctx.c) := by
    rw [← h.arg4];exact done.memory
  obtain ⟨f,mem⟩ := store_at e (s := u) (t := t) frame g.outWrite store
  obtain ⟨kept,output⟩ := bank.tail.lastWord g fresh mem
  obtain ⟨live,sp,pc,abi⟩ := done.returned
  have top : t.regs.rsp = a.b.fp os.profile := by
    rw [sp,h.sp,childSP,show os.profile.stack = 8 by cases os <;> rfl]
    bv_omega
  simp only [MayElicit.X86Frame.abi,Quic.RingFree.X86_64.nonvolatile,
    Quic.RingFree.X86_64.ambient,Prod.mk.injEq] at abi
  obtain ⟨⟨bx,bp,r12,r13,r14,r15⟩,fs,gs,xmm,mx,mm,df⟩ := abi
  refine ⟨⟨f,pc.trans h.returning,top,r15.trans h.arena,r14.trans h.packet,
    bx.trans h.connection,r12.trans h.cursor,r13.trans h.limit,live,df.trans h.direction,?_⟩,
    kept,output⟩
  rw [← h.ambient]
  simp only [Quic.HeapFree.X86_64.ambient,df,fs,gs,xmm,mx,mm]

end Quic.AppFrames.X86_64
