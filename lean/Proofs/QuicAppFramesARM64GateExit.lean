import Proofs.QuicAppFramesLocal
import Proofs.QuicAppFramesGateProtect
import Expected.QuicAppFramesARM64GateImage
import Proofs.QuicAppFramesARM64GateStores

namespace Quic.AppFrames.ARM64
variable {ctx : Registered.GateContext}
open Quic.Baseline Quic.AppFrames.Registered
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

structure AfterGate (a : Invocation os) (t : Arm64.State) (ctx : GateContext) : Prop where
  active : Active a t (callOffset (gateCall ctx.c) + 4) ctx.n
  bank : Installed os.profile a.b ctx.before (bytes t.mem) (controlSlots a)
  result : wordAt (bytes t.mem) (localPtr os.profile a.b 56) = decision ctx.gate ctx.c
  sequence : ctx.c = .retire → reg t 24 = a.b.q.sequence.toBitVec

theorem gateExit (e : Loaded l a) (h : LiveGate a s ctx) (done : GatePost a s t ctx) :
    AfterGate a t ctx := by
  have g := e.geometry
  obtain ⟨frame,bank⟩ := gateStores e h
  have fresh : ∀ d ∈ (controlSlots a).map Prod.fst,
      bodyStart os.profile + 64 ≤ d ∨ d+8 ≤ bodyStart os.profile + 56 := by
    cases os <;> simp [controlSlots,dataSlots,saved,bodyStart,Quic.HeapAlloc.ARM64.OS.profile]
  let u := {s with mem := MayElicit.ARM64Frame.afterRing s}
  have store : t.mem = u.mem.write64 (localPtr os.profile a.b 56) (decision ctx.gate ctx.c) := by
    rw [← h.arg4];exact done.memory
  obtain ⟨f,mem⟩ := store_at e (s := u) (t := t) frame g.outWrite store
  obtain ⟨kept,output⟩ := bank.tail.lastWord g fresh mem
  obtain ⟨live,sp,_,_,pc,abi⟩ := done.returned
  have top : t.sp = a.b.fp os.profile := by
    rw [sp,h.sp,childSP,show os.profile.stack = 0 by cases os <;> rfl];simp
  have vec : t.vregs = s.vregs := congrArg (fun st => st.vregs) (congrArg Prod.snd abi)
  have regs := congrArg Prod.fst abi
  simp only [MayElicit.ARM64Frame.abi,List.cons.injEq,and_true] at regs
  obtain ⟨r18,r19,r20,r21,r22,r23,r24,r25,r26,r27,r28⟩ := regs
  exact ⟨⟨f,pc.trans h.returning,top,r27.trans h.arena,r23.trans h.packet,
    r19.trans h.connection,r21.trans h.cursor,r22.trans h.limit,r25.trans h.start,r28.trans h.report,
    r26.trans h.space,live,vec.trans h.vectors,r18.trans h.platform⟩,kept,output,fun eq => r24.trans (h.sequence eq)⟩

end Quic.AppFrames.ARM64
